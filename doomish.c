/*
 * doomish.c - a tiny Doom-like shooter that runs in your terminal.
 *
 * Pure C, no graphics or windowing libraries. The "display" is your terminal:
 * each frame is rendered (supersampled) into a pixel buffer, downsampled, and
 * encoded as text: every character cell shows 2 colours arranged by a Unicode
 * block glyph (half blocks = 1x2 pixels per cell, quadrants 2x2, sextants 2x3,
 * octants 2x4). The result is pushed out with write(2) as ANSI escape codes.
 * Input is raw bytes read(2) from a tty in raw mode (termios); on macOS the
 * keyboard can also be read directly through IOKit (Input Monitoring), which
 * is the only way to know several keys are held at once.
 *
 * Build:  cc -O2 -o doomish doomish.c
 * Run:    ./doomish            (--level N, --mode half|quad|sext|oct, --ssaa 1..3)
 */
#define _DARWIN_C_SOURCE
#define _DEFAULT_SOURCE
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <unistd.h>
#include <termios.h>
#include <signal.h>
#include <time.h>
#include <fcntl.h>
#include <errno.h>
#include <sys/ioctl.h>
#include <sys/utsname.h>

/* ======================================================================
 * Utilities
 * ====================================================================== */

static double now_s(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec + (double)t.tv_nsec * 1e-9;
}

static uint32_t rng_state = 0x9E3779B9u;
static uint32_t rnd(void) {
    uint32_t x = rng_state;
    x ^= x << 13; x ^= x >> 17; x ^= x << 5;
    return rng_state = x;
}
static float frnd(void) { return (float)(rnd() >> 8) * (1.0f / 16777216.0f); }
static int irnd(int a, int b) { return a + (int)(rnd() % (uint32_t)(b - a + 1)); }
static float clampf(float v, float a, float b) { return v < a ? a : (v > b ? b : v); }
static int mini(int a, int b) { return a < b ? a : b; }
static int maxi(int a, int b) { return a > b ? a : b; }

static uint32_t hash3(int x, int y, int s) {
    uint32_t h = (uint32_t)x * 374761393u + (uint32_t)y * 668265263u + (uint32_t)s * 2246822519u;
    h = (h ^ (h >> 13)) * 1274126177u;
    return h ^ (h >> 16);
}
static float hnoise(int x, int y, int s) { return (float)(hash3(x, y, s) & 0xFFFF) / 65535.0f; }
/* smooth value noise that tiles with period p */
static float vnoise(float x, float y, int s, int p) {
    int xi = (int)floorf(x), yi = (int)floorf(y);
    float fx = x - (float)xi, fy = y - (float)yi;
    fx = fx * fx * (3 - 2 * fx); fy = fy * fy * (3 - 2 * fy);
    int x0 = ((xi % p) + p) % p, y0 = ((yi % p) + p) % p, x1 = (x0 + 1) % p, y1 = (y0 + 1) % p;
    float a = hnoise(x0, y0, s), b = hnoise(x1, y0, s), c = hnoise(x0, y1, s), d = hnoise(x1, y1, s);
    return a + (b - a) * fx + (c - a) * fy + (a - b - c + d) * fx * fy;
}

/* colours are 0x00RRGGBB; sprites use the top byte as a flag */
#define RGB(r, g, b) (((uint32_t)(r) << 16) | ((uint32_t)(g) << 8) | (uint32_t)(b))
#define A_SHADE  (1u << 24)   /* opaque, affected by light */
#define A_BRIGHT (2u << 24)   /* opaque, full-bright (eyes, fire, lamps) */

static uint32_t rgbf(float r, float g, float b) {
    int ri = (int)clampf(r, 0, 255), gi = (int)clampf(g, 0, 255), bi = (int)clampf(b, 0, 255);
    return RGB(ri, gi, bi);
}
static inline uint32_t cscale(uint32_t c, int f) { /* f: 256 = 1.0 */
    int r = (int)(((c >> 16) & 255) * (uint32_t)f) >> 8;
    int g = (int)(((c >> 8) & 255) * (uint32_t)f) >> 8;
    int b = (int)((c & 255) * (uint32_t)f) >> 8;
    if (r > 255) r = 255;
    if (g > 255) g = 255;
    if (b > 255) b = 255;
    return RGB(r, g, b);
}
static uint32_t cmix(uint32_t a, uint32_t b, float t) {
    float ra = (float)((a >> 16) & 255), ga = (float)((a >> 8) & 255), ba = (float)(a & 255);
    float rb = (float)((b >> 16) & 255), gb = (float)((b >> 8) & 255), bb = (float)(b & 255);
    return rgbf(ra + (rb - ra) * t, ga + (gb - ga) * t, ba + (bb - ba) * t);
}

/* ======================================================================
 * Terminal: raw mode, output buffer, signals
 * ====================================================================== */

static struct termios orig_tio;
static int tio_saved = 0, term_restored = 0;
static volatile sig_atomic_t got_winch = 1;

static void write_all(const char *p, size_t n) {
    while (n > 0) {
        ssize_t w = write(STDOUT_FILENO, p, n);
        if (w < 0) {
            if (errno == EINTR || errno == EAGAIN) continue;
            return;
        }
        p += w; n -= (size_t)w;
    }
}
static void write_str(const char *s) { write_all(s, strlen(s)); }

static void term_restore(void) {
    if (term_restored || !tio_saved) return;
    term_restored = 1;
    /* pop kitty keyboard flags, focus events off, reset colours, wrap on,
       cursor on, leave alternate screen */
    write_str("\x1b[<u\x1b[?1004l\x1b[0m\x1b[?7h\x1b[?25h\x1b[?1049l");
    tcsetattr(STDIN_FILENO, TCSAFLUSH, &orig_tio);
}
static void on_signal(int sig) {
    (void)sig;
    term_restore();
    _exit(1);
}
static void on_winch(int sig) { (void)sig; got_winch = 1; }

static int term_setup(int want_kitty) {
    if (!isatty(STDIN_FILENO) || !isatty(STDOUT_FILENO)) return -1;
    if (tcgetattr(STDIN_FILENO, &orig_tio) < 0) return -1;
    tio_saved = 1;
    struct termios t = orig_tio;
    t.c_iflag &= ~(tcflag_t)(BRKINT | ICRNL | INPCK | ISTRIP | IXON);
    t.c_oflag &= ~(tcflag_t)(OPOST);
    t.c_cflag |= CS8;
    t.c_lflag &= ~(tcflag_t)(ECHO | ICANON | IEXTEN | ISIG);
    t.c_cc[VMIN] = 0;   /* read() returns immediately */
    t.c_cc[VTIME] = 0;
    if (tcsetattr(STDIN_FILENO, TCSAFLUSH, &t) < 0) return -1;
    atexit(term_restore);
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_handler = on_signal;
    sigaction(SIGINT, &sa, NULL);
    sigaction(SIGTERM, &sa, NULL);
    sigaction(SIGHUP, &sa, NULL);
    sigaction(SIGQUIT, &sa, NULL);
    sa.sa_handler = on_winch;
    sigaction(SIGWINCH, &sa, NULL);
    /* alt screen, hide cursor, no autowrap, clear,
       focus in/out reports, push kitty keyboard flags
       (1 disambiguate | 2 report press/repeat/release | 8 all keys as escapes),
       then ask which flags actually took effect. */
    write_str("\x1b[?1049h\x1b[?25l\x1b[?7l\x1b[2J\x1b[?1004h");
    if (want_kitty) write_str("\x1b[>11u\x1b[?u");
    return 0;
}

/* growable output buffer */
static char *ob; static size_t ob_len, ob_cap;
static void ob_reserve(size_t n) {
    if (ob_len + n <= ob_cap) return;
    size_t nc = ob_cap ? ob_cap : 65536;
    while (nc < ob_len + n) nc *= 2;
    char *p = realloc(ob, nc);
    if (!p) { term_restore(); _exit(2); }
    ob = p; ob_cap = nc;
}
static void ob_put(const char *s, size_t n) { ob_reserve(n); memcpy(ob + ob_len, s, n); ob_len += n; }
static void ob_str(const char *s) { ob_put(s, strlen(s)); }
static void ob_int(int v) {
    char b[16]; int n = 0;
    if (v < 0) { ob_put("-", 1); v = -v; }
    do { b[n++] = (char)('0' + v % 10); v /= 10; } while (v);
    ob_reserve((size_t)n);
    while (n) ob[ob_len++] = b[--n];
}
static char dec3[256][4];
static uint8_t dec3n[256];
static void init_dec(void) {
    for (int i = 0; i < 256; i++) {
        char *p = dec3[i]; int n = 0;
        if (i >= 100) p[n++] = (char)('0' + i / 100);
        if (i >= 10) p[n++] = (char)('0' + (i / 10) % 10);
        p[n++] = (char)('0' + i % 10);
        dec3n[i] = (uint8_t)n;
    }
}
static inline void ob_dec(int v) { ob_put(dec3[v], dec3n[v]); }
static void ob_cup(int row, int col) { /* 1-based */
    ob_str("\x1b["); ob_int(row); ob_put(";", 1); ob_int(col); ob_put("H", 1);
}

/* xterm-256 quantisation LUT (5 bits per channel) */
static uint8_t lut256[32 * 32 * 32];
static void init_lut256(void) {
    static const int lv[6] = {0, 95, 135, 175, 215, 255};
    for (int r = 0; r < 32; r++)
        for (int g = 0; g < 32; g++)
            for (int b = 0; b < 32; b++) {
                int R = r * 255 / 31, G = g * 255 / 31, B = b * 255 / 31;
                int best = 0, bd = 1 << 30;
                for (int i = 0; i < 6; i++)
                    for (int j = 0; j < 6; j++)
                        for (int k = 0; k < 6; k++) {
                            int dr = R - lv[i], dg = G - lv[j], db = B - lv[k];
                            int d = dr * dr * 3 + dg * dg * 4 + db * db * 2;
                            if (d < bd) { bd = d; best = 16 + 36 * i + 6 * j + k; }
                        }
                for (int i = 0; i < 24; i++) {
                    int v = 8 + 10 * i, dr = R - v, dg = G - v, db = B - v;
                    int d = dr * dr * 3 + dg * dg * 4 + db * db * 2;
                    if (d < bd) { bd = d; best = 232 + i; }
                }
                lut256[(r << 10) | (g << 5) | b] = (uint8_t)best;
            }
}

/* ======================================================================
 * Input
 * ====================================================================== */

enum {
    K_UP, K_DOWN, K_LEFT, K_RIGHT, K_W, K_A, K_S, K_D, K_COMMA, K_DOT,
    K_FIRE, K_USE, K_MAP, K_QUIT, K_RESTART, K_COLOR, K_ENTER, K_RUN, K_VIDEO,
    K_W1, K_W2, K_W3, K_W4, K_W5, K_NEXTW, K_COUNT
};

static int kitty_keys = 0;              /* terminal gives us real releases */
static int k_down[K_COUNT];             /* kitty mode: currently held */
static double k_until[K_COUNT];         /* legacy mode: assume held until */
static double k_press_t[K_COUNT];
static int k_repeated[K_COUNT];
static int k_edge[K_COUNT];             /* pressed this frame */
static double rep_delay = 0.30, rep_interval = 0.05;  /* learned auto-repeat timing */
static int force_keys = 0;              /* selftest drives k_down directly */
static int hid_active = 0;              /* macOS: reading the keyboard directly via IOKit */
static int hid_status = 0;              /* 0 not tried, 1 on, 2 no permission, 3 unavailable */
static int term_focused = 1;
static char hid_why[160] = "not supported on this OS";
static int hid_access_before = -1, hid_access_after = -1;
__attribute__((unused)) static void why_set(const char *a, const char *b) {
    size_t n = 0;
    for (; *a && n < sizeof hid_why - 1; a++) hid_why[n++] = *a;
    for (; *b && n < sizeof hid_why - 1; b++) hid_why[n++] = *b;
    hid_why[n] = 0;
}

/* Legacy terminals (Terminal.app etc.) never report key releases and only
   auto-repeat the most recently pressed key. Strategy:
   - after the first byte, a key counts as held for a short "tap" window,
     stretched to cover the auto-repeat delay we've measured on this machine;
   - once repeats flow, it counts as held only slightly longer than one repeat
     interval, so letting go stops you almost immediately;
   - when you press a second key while holding a first one, the terminal stops
     repeating the first. We "latch" the first key to the second, so it stays
     held for as long as the second key does (e.g. run forward while turning). */
static int k_latch[K_COUNT];            /* legacy: held as long as this other key is */

static int legacy_raw(int k, double t) { return t < k_until[k]; }
static int held(int k, double t) {
    if (kitty_keys || force_keys || hid_active) return k_down[k];
    if (legacy_raw(k, t)) return 1;
    int l = k_latch[k];
    if (l >= 0 && legacy_raw(l, t)) return 1;
    k_latch[k] = -1;
    return 0;
}

static int is_motion_key(int k) { return k <= K_DOT; }

/* how hard a key is pressed, 0..1: in legacy mode an unconfirmed press (no
   auto-repeat seen yet) fades to a slow glide, so a quick tap is only a nudge */
static float hamt(int k, double t) {
    if (!held(k, t)) return 0;
    if (kitty_keys || force_keys || hid_active || k_repeated[k] || k_latch[k] >= 0) return 1;
    return (t - k_press_t[k]) < 0.10 ? 1.0f : 0.2f;
}
static float hmax(float a, float b) { return a > b ? a : b; }

static double k_hist[K_COUNT][2];        /* legacy: times of the two previous bytes */

static void learn_repeat_timing(int k, double t) {
    double e0 = k_hist[k][0], e1 = k_hist[k][1];
    double d1 = e1 - e0, d2 = t - e1;
    if (e0 <= 0) return;
    if (d2 > 0.005 && d2 < 0.2 && d1 > 1.6 * d2 && d1 < 0.9) {        /* press, delay, repeat */
        rep_delay = rep_delay * 0.4 + d1 * 0.6;
        rep_interval = rep_interval * 0.5 + d2 * 0.5;
    } else if (d1 > 0.005 && d1 < 0.2 && d2 > 0.005 && d2 < 0.2 && fabs(d1 - d2) < 0.4 * d2) {
        rep_interval = rep_interval * 0.7 + d2 * 0.3;                  /* steady repeats */
    }
}

static void key_event(int k, int ev, double t) { /* ev: 1 press, 2 repeat, 3 release */
    if (k < 0 || hid_active) return;        /* hid mode: tty bytes are ignored */
    if (kitty_keys) {
        if (ev == 3) k_down[k] = 0;
        else {
            if (!k_down[k]) k_edge[k] = 1;
            k_down[k] = 1;
        }
        return;
    }
    k_latch[k] = -1;
    learn_repeat_timing(k, t);
    double gap = t - k_hist[k][1];
    int repeat;
    if (k_repeated[k]) repeat = gap < rep_interval * 2.2 + 0.04;            /* still streaming */
    else repeat = k_hist[k][1] > 0 && gap < rep_delay * 1.25 + 0.06         /* the first repeat */
                  && gap > rep_interval * 0.5;
    k_hist[k][0] = k_hist[k][1];
    k_hist[k][1] = t;
    if (repeat) {
        k_repeated[k] = 1;
        k_until[k] = t + rep_interval * 1.35 + 0.025;
    } else {                                    /* a fresh press */
        if (is_motion_key(k))
            for (int j = 0; j < K_COUNT; j++)
                if (j != k && is_motion_key(j) && legacy_raw(j, t)) k_latch[j] = k;
        if (!legacy_raw(k, t)) k_edge[k] = 1;
        k_press_t[k] = t;
        k_repeated[k] = 0;
        k_until[k] = t + clampf((float)rep_delay, 0.08f, 0.6f) + 0.035;
    }
}

static void keys_release_all(void) {
    for (int i = 0; i < K_COUNT; i++) {
        k_down[i] = 0; k_until[i] = 0; k_latch[i] = -1;
        k_repeated[i] = 0; k_hist[i][0] = k_hist[i][1] = 0;
    }
}

static int map_codepoint(int c, int mods) {
    if (c >= 'A' && c <= 'Z') c += 32;
    if (c == 'c' && (mods & 4)) return K_QUIT;  /* ctrl-c */
    switch (c) {
    case 'w': return K_W;
    case 'a': return K_A;
    case 's': return K_S;
    case 'd': return K_D;
    case ',': case '<': return K_COMMA;
    case '.': case '>': return K_DOT;
    case ' ': case 'f': return K_FIRE;
    case 'e': return K_USE;
    case 'm': return K_MAP;
    case 'q': case 27: case 3: return K_QUIT;
    case 'r': return K_RESTART;
    case 'c': return K_COLOR;
    case 'v': return K_VIDEO;
    case '1': return K_W1;
    case '2': return K_W2;
    case '3': return K_W3;
    case '4': return K_W4;
    case '5': return K_W5;
    case 9: case 'n': return K_NEXTW;   /* tab */
    case 13: case 10: return K_ENTER;
    case 57441: case 57447: return K_RUN;   /* kitty: left/right shift */
    }
    return -1;
}

static void handle_csi(const char *p, int n, char fin, double t) {
    if (n > 0 && p[0] == '?') {                 /* kitty flags query reply */
        if (fin == 'u') {
            int f = 0;
            for (int i = 1; i < n && p[i] >= '0' && p[i] <= '9'; i++) f = f * 10 + (p[i] - '0');
            kitty_keys = (f & 2) ? 1 : 0;
            keys_release_all();
        }
        return;
    }
    if (fin == 'O' && n == 0) { term_focused = 0; keys_release_all(); return; }  /* focus lost */
    if (fin == 'I' && n == 0) { term_focused = 1; return; }                     /* focus gained */
    /* parse "key[:alt];mods[:event]" */
    int field = 0, sub = 0, key = 0, mods = 1, ev = 1, have_key = 0, cur = 0, have = 0;
    for (int i = 0; i <= n; i++) {
        char c = i < n ? p[i] : ';';
        if (c >= '0' && c <= '9') { cur = cur * 10 + (c - '0'); have = 1; continue; }
        if (c == ':' || c == ';') {
            if (have) {
                if (field == 0 && sub == 0) { key = cur; have_key = 1; }
                else if (field == 1 && sub == 0) mods = cur;
                else if (field == 1 && sub == 1) ev = cur;
            }
            cur = 0; have = 0;
            if (c == ':') sub++;
            else { field++; sub = 0; }
        }
    }
    if (!have_key) key = 1;
    int m = mods - 1, k = -1;
    switch (fin) {
    case 'A': k = K_UP; break;
    case 'B': k = K_DOWN; break;
    case 'C': k = K_RIGHT; break;
    case 'D': k = K_LEFT; break;
    case 'u': k = map_codepoint(key, m); break;
    default: return;
    }
    key_event(k, ev, t);
}

/* parse as much of buf as possible; returns bytes consumed */
static int parse_input(const char *b, int n, double t, int flush) {
    int i = 0;
    while (i < n) {
        unsigned char c = (unsigned char)b[i];
        if (c == 0x1b) {
            if (i + 1 >= n) {
                if (flush) { key_event(K_QUIT, 1, t); i++; continue; } /* lone Esc */
                return i;
            }
            if (b[i + 1] == '[') {
                int j = i + 2;
                while (j < n && !((unsigned char)b[j] >= 0x40 && (unsigned char)b[j] <= 0x7E)) j++;
                if (j >= n) { if (flush) return n; return i; }
                handle_csi(b + i + 2, j - (i + 2), b[j], t);
                i = j + 1;
                continue;
            }
            if (b[i + 1] == 'O') {
                if (i + 2 >= n) { if (flush) return n; return i; }
                char f = b[i + 2];
                if (f == 'A') key_event(K_UP, 1, t);
                else if (f == 'B') key_event(K_DOWN, 1, t);
                else if (f == 'C') key_event(K_RIGHT, 1, t);
                else if (f == 'D') key_event(K_LEFT, 1, t);
                i += 3;
                continue;
            }
            key_event(K_QUIT, 1, t);   /* Esc followed by something else */
            i++;
            continue;
        }
        if (c == 3) k_edge[K_QUIT] = 1;     /* ctrl-c, whatever the input mode */
        else key_event(map_codepoint(c, 0), 1, t);
        i++;
    }
    return i;
}

static char inbuf[4096];
static int inlen = 0, in_stale = 0;
static void poll_input(double t) {
    int got = 0;
    for (;;) {
        if (inlen >= (int)sizeof inbuf) inlen = 0;
        ssize_t r = read(STDIN_FILENO, inbuf + inlen, sizeof inbuf - (size_t)inlen);
        if (r <= 0) break;
        inlen += (int)r; got = 1;
    }
    if (!inlen) return;
    in_stale = got ? 0 : in_stale + 1;
    int used = parse_input(inbuf, inlen, t, in_stale >= 2);
    memmove(inbuf, inbuf + used, (size_t)(inlen - used));
    inlen -= used;
}


/* ----------------------------------------------------------------------
 * macOS direct keyboard access (optional, needs Input Monitoring)
 *
 * Terminals can't report several held keys at once. On macOS the only way to
 * read real key-down/key-up state is IOKit, the userspace side of the kernel's
 * HID drivers. We dlopen() it at runtime (no headers, no link flags), so the
 * build stays "cc doomish.c" and everything still works without permission.
 * No windows, no drawing: we only receive keyboard usage codes.
 * ---------------------------------------------------------------------- */
#if defined(__APPLE__) || defined(HID_COMPILE_TEST)
#include <dlfcn.h>
typedef void *CFRef;
static struct {
    CFRef (*RunLoopGetCurrent)(void);
    int32_t (*RunLoopRunInMode)(CFRef mode, double seconds, unsigned char return_after_source);
    CFRef (*NumberCreate)(CFRef alloc, long type, const void *value);
    CFRef (*StringCreateWithCString)(CFRef alloc, const char *s, uint32_t encoding);
    CFRef (*DictionaryCreate)(CFRef alloc, const void **keys, const void **values, long n, const void *kcb, const void *vcb);
    void (*Release)(CFRef obj);
    CFRef (*ManagerCreate)(CFRef alloc, uint32_t options);
    void (*ManagerSetDeviceMatching)(CFRef manager, CFRef dict);
    void (*ManagerRegisterInputValueCallback)(CFRef manager, void (*cb)(void *, int32_t, void *, CFRef), void *ctx);
    void (*ManagerScheduleWithRunLoop)(CFRef manager, CFRef runloop, CFRef mode);
    int32_t (*ManagerOpen)(CFRef manager, uint32_t options);
    CFRef (*ValueGetElement)(CFRef value);
    long (*ValueGetIntegerValue)(CFRef value);
    uint32_t (*ElementGetUsagePage)(CFRef element);
    uint32_t (*ElementGetUsage)(CFRef element);
    uint32_t (*CheckAccess)(uint32_t request_type);
    unsigned char (*RequestAccess)(uint32_t request_type);
    const void *DictKeyCallBacks, *DictValueCallBacks;
    CFRef DefaultMode;
} hid;

static uint8_t hid_down[256], hid_pressed[256];
static long hid_events = 0;

static int hid_usage_key(uint32_t u) {   /* USB HID keyboard usage page 0x07 */
    switch (u) {
    case 0x52: return K_UP;
    case 0x51: return K_DOWN;
    case 0x50: return K_LEFT;
    case 0x4F: return K_RIGHT;
    case 0x1A: return K_W;
    case 0x04: return K_A;
    case 0x16: return K_S;
    case 0x07: return K_D;
    case 0x36: return K_COMMA;
    case 0x37: return K_DOT;
    case 0x2C: case 0x09: return K_FIRE;      /* space, f */
    case 0x08: return K_USE;                  /* e */
    case 0x10: return K_MAP;                  /* m */
    case 0x14: case 0x29: return K_QUIT;      /* q, escape */
    case 0x15: return K_RESTART;              /* r */
    case 0x06: return K_COLOR;                /* c */
    case 0x19: return K_VIDEO;                /* v */
    case 0x1E: return K_W1;
    case 0x1F: return K_W2;
    case 0x20: return K_W3;
    case 0x21: return K_W4;
    case 0x22: return K_W5;
    case 0x2B: case 0x11: return K_NEXTW;     /* tab, n */
    case 0x28: case 0x58: return K_ENTER;     /* return, keypad enter */
    case 0xE1: case 0xE5: return K_RUN;       /* shifts */
    }
    return -1;
}

static void hid_callback(void *ctx, int32_t result, void *sender, CFRef value) {
    (void)ctx; (void)result; (void)sender;
    CFRef el = hid.ValueGetElement(value);
    if (!el || hid.ElementGetUsagePage(el) != 0x07) return;
    uint32_t u = hid.ElementGetUsage(el);
    if (u < 4 || u > 0xE7) return;
    int down = hid.ValueGetIntegerValue(value) != 0;
    hid_events++;
    if (down && !hid_down[u]) hid_pressed[u] = 1;
    hid_down[u] = (uint8_t)down;
}

#define HID_LOAD(lib, field, name) \
    do { void *sym_ = dlsym(lib, name); \
         if (!sym_) { why_set("missing symbol ", name); return 3; } \
         memcpy(&hid.field, &sym_, sizeof sym_); } while (0)

static int hid_init(void) {
    void *cf = dlopen("/System/Library/Frameworks/CoreFoundation.framework/CoreFoundation", RTLD_LAZY);
    void *io = dlopen("/System/Library/Frameworks/IOKit.framework/IOKit", RTLD_LAZY);
    if (!cf || !io) { why_set("dlopen failed: ", cf ? "IOKit" : "CoreFoundation"); return 3; }
    HID_LOAD(cf, RunLoopGetCurrent, "CFRunLoopGetCurrent");
    HID_LOAD(cf, RunLoopRunInMode, "CFRunLoopRunInMode");
    HID_LOAD(cf, NumberCreate, "CFNumberCreate");
    HID_LOAD(cf, StringCreateWithCString, "CFStringCreateWithCString");
    HID_LOAD(cf, DictionaryCreate, "CFDictionaryCreate");
    HID_LOAD(cf, Release, "CFRelease");
    HID_LOAD(io, ManagerCreate, "IOHIDManagerCreate");
    HID_LOAD(io, ManagerSetDeviceMatching, "IOHIDManagerSetDeviceMatching");
    HID_LOAD(io, ManagerRegisterInputValueCallback, "IOHIDManagerRegisterInputValueCallback");
    HID_LOAD(io, ManagerScheduleWithRunLoop, "IOHIDManagerScheduleWithRunLoop");
    HID_LOAD(io, ManagerOpen, "IOHIDManagerOpen");
    HID_LOAD(io, ValueGetElement, "IOHIDValueGetElement");
    HID_LOAD(io, ValueGetIntegerValue, "IOHIDValueGetIntegerValue");
    HID_LOAD(io, ElementGetUsagePage, "IOHIDElementGetUsagePage");
    HID_LOAD(io, ElementGetUsage, "IOHIDElementGetUsage");
    HID_LOAD(io, CheckAccess, "IOHIDCheckAccess");
    HID_LOAD(io, RequestAccess, "IOHIDRequestAccess");
    hid.DictKeyCallBacks = dlsym(cf, "kCFTypeDictionaryKeyCallBacks");
    hid.DictValueCallBacks = dlsym(cf, "kCFTypeDictionaryValueCallBacks");
    void *mode = dlsym(cf, "kCFRunLoopDefaultMode");
    if (!hid.DictKeyCallBacks || !hid.DictValueCallBacks || !mode) { why_set("missing CF constants", ""); return 3; }
    hid.DefaultMode = *(CFRef *)mode;

    /* kIOHIDRequestTypeListenEvent = 1; kIOHIDAccessTypeGranted = 0.
       Asking pops the "would like to receive keystrokes" dialog the first time. */
    uint32_t acc = hid.CheckAccess(1);
    hid_access_before = (int)acc;
    if (acc != 0) {
        hid.RequestAccess(1);
        acc = hid.CheckAccess(1);
        hid_access_after = (int)acc;
        if (acc != 0) {
            why_set(acc == 1 ? "Input Monitoring denied for this terminal app"
                             : "Input Monitoring not decided yet (answer the prompt, then reopen the terminal)", "");
            return 2;
        }
    }

    /* match keyboards: GenericDesktop (1) / Keyboard (6) */
    int32_t page = 1, usage = 6;
    const void *keys[2] = {
        hid.StringCreateWithCString(NULL, "DeviceUsagePage", 0x08000100u),
        hid.StringCreateWithCString(NULL, "DeviceUsage", 0x08000100u),
    };
    const void *vals[2] = {hid.NumberCreate(NULL, 3, &page), hid.NumberCreate(NULL, 3, &usage)};
    CFRef dict = hid.DictionaryCreate(NULL, keys, vals, 2, hid.DictKeyCallBacks, hid.DictValueCallBacks);
    CFRef mgr = hid.ManagerCreate(NULL, 0);
    if (!dict || !mgr) { why_set("could not create HID manager", ""); return 3; }
    hid.ManagerSetDeviceMatching(mgr, dict);
    hid.ManagerRegisterInputValueCallback(mgr, hid_callback, NULL);
    hid.ManagerScheduleWithRunLoop(mgr, hid.RunLoopGetCurrent(), hid.DefaultMode);
    int32_t rc = hid.ManagerOpen(mgr, 0);
    if (rc != 0) {
        char hex[16]; uint32_t v = (uint32_t)rc;
        for (int i = 0; i < 8; i++) hex[i] = "0123456789abcdef"[(v >> (28 - 4 * i)) & 15];
        hex[8] = 0;
        why_set("IOHIDManagerOpen failed, code 0x", hex);
        return 2;
    }
    return 1;
}

static void hid_poll(void) {
    if (!hid_active) return;
    for (int i = 0; i < 64; i++)   /* deliver queued key events (4 = handled a source) */
        if (hid.RunLoopRunInMode(hid.DefaultMode, 0, 1) != 4) break;
    int nd[K_COUNT] = {0}, np[K_COUNT] = {0};
    int ctrl = hid_down[0xE0] || hid_down[0xE4];
    for (int u = 4; u < 0xE8; u++) {
        int k = hid_usage_key((uint32_t)u);
        if (k >= 0) { nd[k] |= hid_down[u]; np[k] |= hid_pressed[u]; }
    }
    if (ctrl && hid_pressed[0x06]) k_edge[K_QUIT] = 1;   /* ctrl-c */
    memset(hid_pressed, 0, sizeof hid_pressed);
    for (int k = 0; k < K_COUNT; k++) {
        if (!term_focused) { k_down[k] = 0; continue; }   /* typing in another window */
        if (k == K_COLOR && ctrl) continue;
        if (np[k]) k_edge[k] = 1;
        k_down[k] = nd[k] || np[k];   /* a tap shorter than a frame still counts */
    }
}
#else
static long hid_events = 0;
static int hid_init(void) { return 3; }
static void hid_poll(void) {}
#endif

/* ======================================================================
 * World: textures and levels
 * ====================================================================== */

enum {
    T_NONE, T_BRICK, T_STONE, T_TECH, T_WOOD, T_DOOR, T_EXIT, T_FLOOR, T_CEIL,
    T_HELL, T_MARBLE, T_FLOOR2, T_CEIL2, T_DIRT, T_SLIME, T_LAVA, T_HELLFLOOR, T_HELLCEIL, T_COUNT
};
#define TS 64
#define TM (TS - 1)
static uint32_t tex[T_COUNT][TS * TS];

typedef struct {
    const char *name;
    int w, h;
    const char *const *rows;
    int floor_tex, ceil_tex;
    float fog;      /* fog density multiplier */
    int lava;       /* hazard floors are lava (red) instead of slime (green) */
    int sky;        /* 0 none, 1 dusk sky, 2 hell sky */
} LevelDef;

static const char *const LV1[] = {
    "################################",
    "#......#.........#=============#",
    "#..P...#....z....#=...........=#",
    "#......D.........D.....i......=#",
    "#..A...#....L....#=...........=#",
    "#......#.........#=.....L.....=#",
    "###D####.........#=...........=#",
    "#.....##....zs...#=====D=======#",
    "#.H...##.........#.............#",
    "#...C.###########%%....i.......#",
    "#.....#.........%%.............#",
    "#.....#..z......D...%%%%%%%....#",
    "#..L..#.........%%..%.....%..H.#",
    "#.....#.....A...%%..%..is.%....#",
    "#.....####D######%..%.....%....#",
    "#.....#..........%..%%%D%%%....#",
    "#..z..#..........%..C..........#",
    "#.....D....i.....%....i...&&&&&#",
    "#.....#..........%........&...X#",
    "#.H...#....L.....%..A.....D...X#",
    "#.....#......C...%........&...X#",
    "#.....#.....i....%........&&&&&#",
    "#.....#..........%......A......#",
    "################################",
};
static const char *const LV2[] = {
    "====================================",
    "=......=..........,,,,,,,,,=.......=",
    "=..P...=..z.......,,,,,,,,,=...A...=",
    "=......D..........,,,,i,,,,D.......=",
    "=..A...=..........,,,,,,,,,=...z...=",
    "=......=....L.....,,,,,,,,,=.......=",
    "===D====..........,,,,,,,,,===D=====",
    "=......=====D=========D=====.......=",
    "=..z...=,,,,,,,,=.........=........=",
    "=......=,,,,,,,,=..H......=...i.C..=",
    "=......=,,,b,,,,=.......s.D........=",
    "=..H...D,,,,,,,,D...CL....=....3...=",
    "=......=,,,,,,,,=.........=..A.....=",
    "=......=,,,,,,,,=.........=........=",
    "====D=====D===========D=======D=====",
    "=...........................=......=",
    "=..i.C.....z.s.......b......=......=",
    "=......==========....=====..D..H...=",
    "=......=,,,,,,,,=....=XXX=..=......=",
    "=..A...=,,,,i,,,=....=...=..=..z...=",
    "=......=,,,,,,,,=....=...=..=....s.=",
    "=.CL...=,,,,,,,,D....==D==..=......=",
    "=......=,,,,,,,,=...........=..A...=",
    "====================================",
};
static const char *const LV3[] = {
    "%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%",
    "%::::::::::::::::::::::::::::::::::::::%",
    "%:P:::::::::::R::::::::::::::::::::::H:%",
    "%:::##########::::::::::::#########::::%",
    "%:::#........#::::::z:::o:#....R..#::::%",
    "%:::#.....z..#::::::::::::#.....A.#::::%",
    "%:::#...A....D::::::::::::D...i...#::::%",
    "%:::#.4......#::::::::::::#....H..#::::%",
    "%:::#........#::::::::z:::#.......#C:::%",
    "%:::##########:::::L::::::####D####::::%",
    "%::::::::::::::::::::::::::::::::::::::%",
    "%:::::::::::::z::::::::::i:::::::::::::%",
    "%::::::::i::::::::;;;;::::::::::::::z::%",
    "%:::::::::::::::::;%%;:::::::::::::::::%",
    "%::::::::C::::L:::;%%;:::L:::::::i:::::%",
    "%:A::::::::k::::::;;;;::::::::o::::::::%",
    "%::::::::::::::::::::::::::::::::::::::%",
    "%::::::::::::::::::::::::s:::::::::::::%",
    "%::&&&&D&&&&&:::%:::L::::::===========:%",
    "%::&........&:::%::::::::::=.z.......=:%",
    "%:R&........&:::%::::::::::=..=====..X:%",
    "%::&..b.....&:::%::::::::::=..=......X:%",
    "%::&........D:::%:::i::::::D..D.H....X:%",
    "%::&........&::::::::::::::=..=......X:%",
    "%::&.A...H..&::::::::::::::=..=====..X:%",
    "%::&........&:::%:::::z::::=A......i.=:%",
    "%::&&&&&&&&&&:::%:::k::::::===========:%",
    "%::::::::::::A::%:::::::::::::::::::R::%",
    "%:::::::::::::::%::::::::::::::::::::::%",
    "%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%",
};
static const char *const LV4[] = {
    "MMMMMMMMMMMMMMMMMMMMMMMMMMMMMMM",
    "MPMA....M.........M.....M....zM",
    "M.MMM.M.M.MMM.MMM.M.MMM.M.MMMMM",
    "M.M...M...MbM...MCM...........M",
    "M.M.MMMMM.M.MMM.M.M.M.M.H...MkM",
    "M.M..........zM.M.MzM....b..M.M",
    "M.MMMMMMM.MMMMM.M.MMMMM.....M.M",
    "M.R.....M.M.....M.....M.....M.M",
    "MMMMMMM.M.M.MMM.MMMMM.MMMMM...M",
    "MbM.....M.M.........M.....MiM.M",
    "M.M.MMMMM.M.i.r...M.MMMMM.MMM.M",
    "M.M.MiM......,,,..M.M...M.M...M",
    "M.M...M.MMM..,L,..M.M.MRM.M.M.M",
    "M...M...M....,,,..M.MiM.....M.M",
    "M.MMMkMMM.M.....z.M.MMMMMMMMM.M",
    "M.M...M...........M.M....sMAM.M",
    "M.M.MMM.MMM.MMMMM.M...MMM.M.M.M",
    "M.MiM...M...M.....M....iM.M...M",
    "M.MMM.MMM.MsM..MMMMMMMMMM.M.MMM",
    "M.........M.M...M.......M..C..M",
    "MMM.z...M...MMM.M.MMM.M.M.MMM.M",
    "M....A....M.M...M.M...M.M.MzM.M",
    "M.M...i.MMM.M.MMM.MkMMM.M.M.M.M",
    "M.M.........M...M.M...M...M...M",
    "M.M.MMMMMRMMMMM.M.M.M.MMMMM.MMX",
    "M......HM.........MzM.........X",
    "MMMMMMMMMMMMMMMMMMMMMMMMMMMMMMM",
};
static const char *const LV5[] = {
    "$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$",
    "$::::::::::::::::::::::::::::::::::::::::$",
    "$::::::::::::::::::::::::::::::::::::::::$",
    "$::R:::::::::::::::::::::::::::::::::::::$",
    "$:::z::::::::::::::::::::::::::::::::z:::$",
    "$::::::::::::::::::::::::::::::::::::::::$",
    "$:::::::$$$$$$$$$$MMXXMM$$$$$$$$$$:::::::$",
    "$:::::::$........$M....M$........$:::::::$",
    "$:::::::$.5......$Mi..LM$...b..H.$:::::::$",
    "$:::::::$..i.Q..k$M....M$k.....r.$:::::::$",
    "$::::o::$........DMMDMMMD........$:::::::$",
    "$:::::::$.A...i..$......$.....i..$:::::::$",
    "$:::::::$........$......$........$:::::::$",
    "$:::::::$$$$D$$$$$......$$$$$D$$$$:::::::$",
    "$:::::::$.........,,,,,,.........$:::::::$",
    "$::H::::$.......b.,,$$,,..i......$::::A::$",
    "$:::::::$....z....,,$$,,....z....$:::::::$",
    "$:::::::$.........,,,,,,.........$:::::::$",
    "$:::::::$$$$$$$$..........$$$$$$$$:::::::$",
    "$:::::::$.H....$....k.....$.z....$:::::::$",
    "$:::::::$...R..$...i...z..$......$::o::::$",
    "$:::::::$..z...D..........D..b...$:::::::$",
    "$:::::::$......$A........H$...Q..$:::::::$",
    "$:::::::$.r.i..$...L..L...$....A.$:::::::$",
    "$:::::::$......$..........$C.....$:::::::$",
    "$:::::::$$$$$$$$$$$$DD$$$$$$$$$$$$:::::::$",
    "$::::::::::::::::::::::::::::::::::::::::$",
    "$:::i:::::::::;;;;;;::;;;;;;:::::::::i:::$",
    "$::::Q::::A:::;;;;;;::;;;;;;:::A::::::R::$",
    "$:::::::::::::;;;;;;::;;;;;;:::::::::::::$",
    "$::::::::::::::::s::P:::s::::::::::::::::$",
    "$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$",
};
static const char *const LV6[] = {
    "$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$",
    "$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$",
    "$$....................................$$",
    "$$.P.A.R..........................R.A.$$",
    "$$..........L..k...z..s.Q..L..z.......$$",
    "$$.H..................................$$",
    "$$....................................$$",
    "$$.R..................................$$",
    "$$......MMMMMMMMMMMDDMMMMMMMMMMM....R.$$",
    "$$......M......................M......$$",
    "$$..o...M.L........H...........M...i..$$",
    "$$......M..b................b..M......$$",
    "$$......M...........i..........M......$$",
    "$$......M....$$.....Y.....$$...M......$$",
    "$$......M....$$...........$$...M......$$",
    "$$......M.R........$$........C.M....k.$$",
    "$$......M.......z..$$..z.......M......$$",
    "$$......M........,,,,,,........M......$$",
    "$$......M........,,,,,,........M......$$",
    "$$......D.A..r...,,,,,,.$$...A.D......$$",
    "$$..i...D...i..$$,,,,,,.$$.i...D......$$",
    "$$......M......$$,,,,,,....r...M......$$",
    "$$......M........,,,,,,........M......$$",
    "$$......M.......z......z.......M......$$",
    "$$......M.C.........$$.......R.M......$$",
    "$$...Q..M...........$$.........M...o..$$",
    "$$......M....$$...........$$...M......$$",
    "$$......M....$$.....i.....$$...M......$$",
    "$$......M..b................b..M......$$",
    "$$......M..........H.........L.M......$$",
    "$$...s..M.....................QM...z..$$",
    "$$......MMMMMMMMMMMDMMMMMMMMMMMM......$$",
    "$$.R..................................$$",
    "$$.............MMMMDMMMMM.............$$",
    "$$.............M........M.............$$",
    "$$........i....M.b......M.....A.......$$",
    "$$..A..........MQ.....i.Mk........R.H.$$",
    "$$.............M........M.............$$",
    "$$$$$$$$$$$$$$$MMXXXXXXMM$$$$$$$$$$$$$$$",
    "$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$$",
};
static const LevelDef LEVELS[] = {
    {"HANGAR", 32, 24, LV1, T_FLOOR, T_CEIL, 1.0f, 0, 0},
    {"TOXIN REFINERY", 36, 24, LV2, T_FLOOR2, T_CEIL, 1.1f, 0, 0},
    {"COURTYARD", 40, 30, LV3, T_DIRT, T_CEIL, 0.75f, 0, 1},
    {"THE LABYRINTH", 31, 27, LV4, T_FLOOR2, T_CEIL2, 1.8f, 0, 0},
    {"BLOOD FORTRESS", 42, 32, LV5, T_HELLFLOOR, T_HELLCEIL, 1.0f, 1, 2},
    {"THE ARENA", 40, 40, LV6, T_HELLFLOOR, T_CEIL2, 0.9f, 1, 0},
};
#define NUM_LEVELS ((int)(sizeof LEVELS / sizeof LEVELS[0]))
/* --- textures --- */
static const uint8_t font_exit[4][5] = {
    {7, 4, 6, 4, 7},   /* E */
    {5, 5, 2, 5, 5},   /* X */
    {7, 2, 2, 2, 7},   /* I */
    {7, 2, 2, 2, 2},   /* T */
};

static void gen_textures(void) {
    for (int y = 0; y < TS; y++)
        for (int x = 0; x < TS; x++) {
            int i = y * TS + x;
            /* brick */
            {
                int row = y / 8, off = (row & 1) * 8, bx = ((x + off) % 64) / 16, ly = y % 8;
                int mortar = (ly == 7) || (((x + off) % 16) == 15);
                if (mortar) {
                    float m = 60 + 25 * hnoise(x, y, 11);
                    tex[T_BRICK][i] = rgbf(m, m * 0.95f, m * 0.9f);
                } else {
                    float v = 0.75f + 0.35f * hnoise(bx, row, 1);
                    float n = 0.82f + 0.25f * hnoise(x, y, 2) + 0.15f * (vnoise(x / 4.0f, y / 4.0f, 3, 16) - 0.5f);
                    if (ly == 0) n *= 1.18f;
                    if (ly == 6) n *= 0.72f;
                    tex[T_BRICK][i] = rgbf(150 * v * n, 62 * v * n, 42 * v * n);
                }
            }
            /* stone blocks */
            {
                int row = y / 16, off = (row & 1) * 16, lx = (x + off) % 32, ly = y % 16;
                int id = ((x + off) % 64) / 32 + row * 2;
                float base = 0.75f + 0.3f * hnoise(id, 0, 3);
                float n = 0.62f + 0.38f * vnoise(x / 6.0f, y / 6.0f, 4, 64 / 6 + 1) + 0.12f * hnoise(x, y, 5);
                if (lx == 0 || ly == 0) n *= 1.3f;
                if (lx == 31 || ly == 15) n *= 0.45f;
                float moss = vnoise(x / 10.0f, y / 10.0f, 9, 7);
                float r = 118 * base * n, g = 114 * base * n, b = 104 * base * n;
                if (moss > 0.7f) { r *= 0.8f; b *= 0.75f; }
                tex[T_STONE][i] = rgbf(r, g, b);
            }
            /* tech panels */
            {
                int px = x % 32;
                float n = 0.9f + 0.1f * hnoise(x, y, 6);
                float r = 58 * n, g = 66 * n, b = 82 * n;
                if (px == 0 || y == 0 || y == 20 || y == 44) { r *= 0.45f; g *= 0.45f; b *= 0.45f; }
                if (px == 1 || y == 1 || y == 21 || y == 45) { r *= 1.4f; g *= 1.4f; b *= 1.4f; }
                if (px == 16) { r *= 0.7f; g *= 0.7f; b *= 0.7f; }
                if ((px == 4 || px == 28) && (y % 20 == 5 || y % 20 == 15)) { r = 160; g = 165; b = 175; }
                if (y >= 27 && y <= 36) {
                    r = 18; g = 20; b = 26;
                    if (y >= 29 && y <= 34 && (x % 8) >= 2 && (x % 8) <= 5) {
                        int k = (x / 8) % 3;
                        if (k == 0) { r = 70; g = 230; b = 255; }
                        else if (k == 1) { r = 80; g = 255; b = 120; }
                        else { r = 255; g = 70; b = 60; }
                    }
                }
                tex[T_TECH][i] = rgbf(r, g, b);
            }
            /* wood planks */
            {
                int plank = x / 16;
                float grain = sinf((float)y * 0.35f + vnoise(x / 3.0f, y / 12.0f, 7 + plank, 22) * 7.0f + (float)plank * 2.0f);
                float v = 0.78f + 0.12f * grain + 0.1f * hnoise(plank, 0, 8);
                float r = 128 * v, g = 84 * v, b = 46 * v;
                if (x % 16 == 0) { r *= 0.35f; g *= 0.35f; b *= 0.35f; }
                if (x % 16 == 1) { r *= 1.2f; g *= 1.2f; b *= 1.2f; }
                if ((y % 32 == 4 || y % 32 == 5) && (x % 16 == 4 || x % 16 == 12)) { r = 170; g = 170; b = 175; }
                if (y >= 30 && y <= 33) { r = 60; g = 60; b = 66; }   /* metal band */
                tex[T_WOOD][i] = rgbf(r, g, b);
            }
            /* door */
            {
                float n = 0.82f + 0.18f * hnoise(x, y / 16, 12) + 0.05f * hnoise(x, y, 13);
                float r = 100 * n, g = 100 * n, b = 108 * n;
                if (x == 31 || x == 32) { r = 25; g = 25; b = 28; }
                if (x == 30 || x == 33) { r *= 1.3f; g *= 1.3f; b *= 1.3f; }
                if ((x == 5 || x == 58) && y % 8 == 4) { r = 175; g = 175; b = 180; }
                if (y < 7 || y > 56) {
                    if (((x + y) / 5) & 1) { r = 220; g = 175; b = 30; }
                    else { r = 30; g = 28; b = 25; }
                }
                if (x >= 36 && x <= 39 && y >= 29 && y <= 34) { r = 255; g = 50; b = 40; }
                tex[T_DOOR][i] = rgbf(r, g, b);
            }
            /* exit */
            {
                float n = 0.85f + 0.15f * hnoise(x, y, 14);
                float r = 48 * n, g = 48 * n, b = 52 * n;
                if (x >= 10 && x <= 53 && y >= 6 && y <= 22) { r = 14; g = 8; b = 8; }
                if (x >= 20 && x <= 43 && y >= 30 && y <= 54) {
                    r = 30; g = 110; b = 45;
                    if (x == 20 || x == 43 || y == 30 || y == 54) { r = 20; g = 50; b = 25; }
                    if (x >= 29 && x <= 34 && y >= 34 && y <= 50) { r = 210; g = 200; b = 60; }
                }
                tex[T_EXIT][i] = rgbf(r, g, b);
            }
            /* floor tiles */
            {
                int tid = (x / 32) + (y / 32) * 2;
                float v = 0.8f + 0.2f * hnoise(tid, 0, 15);
                float n = 0.86f + 0.14f * vnoise(x / 8.0f, y / 8.0f, 16, 8);
                float r = 92 * v * n, g = 82 * v * n, b = 70 * v * n;
                if (((x / 32) + (y / 32)) & 1) { r *= 0.88f; g *= 0.9f; b *= 0.95f; }
                if (x % 32 == 0 || y % 32 == 0) { r = 38; g = 35; b = 32; }
                tex[T_FLOOR][i] = rgbf(r, g, b);
            }
            /* ceiling with light panels */
            {
                float n = 0.9f + 0.1f * hnoise(x, y, 17);
                float r = 62 * n, g = 62 * n, b = 68 * n;
                if (x % 32 == 0 || y % 32 == 0) { r = 30; g = 30; b = 34; }
                if (x >= 22 && x <= 41 && y >= 22 && y <= 41) {
                    r = 250; g = 242; b = 215;
                    if (x == 22 || x == 41 || y == 22 || y == 41) { r = 120; g = 118; b = 110; }
                }
                tex[T_CEIL][i] = rgbf(r, g, b);
            }
        }
    /* EXIT letters (3x5 glyphs at 2x scale) */
    for (int l = 0; l < 4; l++)
        for (int gy = 0; gy < 5; gy++)
            for (int gx = 0; gx < 3; gx++)
                if (font_exit[l][gy] & (4 >> gx))
                    for (int sy = 0; sy < 2; sy++)
                        for (int sx = 0; sx < 2; sx++) {
                            int x = 16 + l * 9 + gx * 2 + sx, y = 9 + gy * 2 + sy;
                            tex[T_EXIT][y * TS + x] = RGB(255, 45, 35);
                        }
}

/* --- sprite canvases ---
 * Sprites are drawn in a 32x32 "logical" coordinate space but stored at SPK
 * times that resolution, so shapes stay smooth when a monster fills the view. */
#define SPK 2
#define SL 32
#define SS (SL * SPK)
enum {
    SP_IMP_W1, SP_IMP_W2, SP_IMP_ATK, SP_IMP_PAIN, SP_IMP_DIE, SP_IMP_DEAD,
    SP_ZOM_W1, SP_ZOM_W2, SP_ZOM_ATK, SP_ZOM_PAIN, SP_ZOM_DIE, SP_ZOM_DEAD,
    SP_BRU_W1, SP_BRU_W2, SP_BRU_ATK, SP_BRU_PAIN, SP_BRU_DIE, SP_BRU_DEAD,
    SP_SGT_W1, SP_SGT_W2, SP_SGT_ATK, SP_SGT_PAIN, SP_SGT_DIE, SP_SGT_DEAD,
    SP_CAC_W1, SP_CAC_W2, SP_CAC_ATK, SP_CAC_PAIN, SP_CAC_DIE, SP_CAC_DEAD,
    SP_SKL_W1, SP_SKL_W2, SP_SKL_ATK, SP_SKL_PAIN, SP_SKL_DIE, SP_SKL_DEAD,
    SP_REV_W1, SP_REV_W2, SP_REV_ATK, SP_REV_PAIN, SP_REV_DIE, SP_REV_DEAD,
    SP_CYB_W1, SP_CYB_W2, SP_CYB_ATK, SP_CYB_PAIN, SP_CYB_DIE, SP_CYB_DEAD,
    SP_HEALTH, SP_AMMO, SP_CLIP, SP_ROCKETBOX, SP_CELL, SP_W_CHAIN, SP_W_ROCKET, SP_W_PLASMA,
    SP_LAMP, SP_FIRE1, SP_FIRE2, SP_PUFF1, SP_PUFF2,
    SP_BLOOD1, SP_BLOOD2, SP_BURST1, SP_BURST2, SP_TORCH1, SP_TORCH2,
    SP_ROCKET1, SP_ROCKET2, SP_PLASMA1, SP_PLASMA2, SP_PLASPOP, SP_CBALL1, SP_CBALL2,
    SP_EXPLO1, SP_EXPLO2, SP_EXPLO3, SP_SMOKE, SP_SPARK, SP_COUNT
};
enum { F_W1, F_W2, F_ATK, F_PAIN, F_DIE, F_DEAD };   /* monster frame offsets */
static uint32_t spr[SP_COUNT][SS * SS];

/* first-person weapons: logical 64x56, stored at SPK x; frames idle / firing / alt */
enum { WP_PISTOL, WP_SHOTGUN, WP_CHAINGUN, WP_ROCKET, WP_PLASMA, WP_COUNT };
#define WPN_LW 64
#define WPN_LH 56
#define WPN_W (WPN_LW * SPK)
#define WPN_H (WPN_LH * SPK)
static uint32_t wpn[WP_COUNT][3][WPN_W * WPN_H];

typedef struct { uint32_t *px; int w, h, k; } Canvas;

static void px_put(Canvas *c, int X, int Y, uint32_t col) {   /* raw pixel */
    if (X >= 0 && Y >= 0 && X < c->w && Y < c->h) c->px[Y * c->w + X] = col;
}
static void cv_put(Canvas *c, int x, int y, uint32_t col) {    /* one logical pixel */
    for (int j = 0; j < c->k; j++)
        for (int i = 0; i < c->k; i++) px_put(c, x * c->k + i, y * c->k + j, col);
}
/* filled ellipse with fake 3D lighting from the upper left (logical coords) */
static void cv_ellipse(Canvas *c, float cx, float cy, float rx, float ry, uint32_t col, uint32_t flag, float shade) {
    float k = (float)c->k;
    for (int Y = (int)floorf((cy - ry) * k); Y <= (int)ceilf((cy + ry) * k); Y++)
        for (int X = (int)floorf((cx - rx) * k); X <= (int)ceilf((cx + rx) * k); X++) {
            float nx = (((float)X + 0.5f) / k - cx) / rx, ny = (((float)Y + 0.5f) / k - cy) / ry;
            float r2 = nx * nx + ny * ny;
            if (r2 > 1) continue;
            float l = 1;
            if (shade > 0) {
                float nz = sqrtf(1 - r2);
                float d = -0.45f * nx - 0.55f * ny + 0.7f * nz;
                l = 0.35f + 0.85f * (d > 0 ? d : 0);
                l = 1 + (l - 1) * shade;
            }
            px_put(c, X, Y, cscale(col, (int)(l * 256)) | flag);
        }
}
static void cv_rect(Canvas *c, int x0, int y0, int x1, int y1, uint32_t col, uint32_t flag) {
    for (int Y = y0 * c->k; Y < y1 * c->k; Y++)
        for (int X = x0 * c->k; X < x1 * c->k; X++) px_put(c, X, Y, col | flag);
}
static void cv_tri(Canvas *c, float x0, float y0, float x1, float y1, float x2, float y2, uint32_t col, uint32_t flag) {
    float k = (float)c->k;
    int minx = (int)floorf(fminf(x0, fminf(x1, x2)) * k), maxx = (int)ceilf(fmaxf(x0, fmaxf(x1, x2)) * k);
    int miny = (int)floorf(fminf(y0, fminf(y1, y2)) * k), maxy = (int)ceilf(fmaxf(y0, fmaxf(y1, y2)) * k);
    float area = (x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0);
    if (fabsf(area) < 1e-6f) return;
    for (int Y = miny; Y <= maxy; Y++)
        for (int X = minx; X <= maxx; X++) {
            float px = ((float)X + 0.5f) / k, py = ((float)Y + 0.5f) / k;
            float w0 = ((x1 - px) * (y2 - py) - (x2 - px) * (y1 - py)) / area;
            float w1 = ((x2 - px) * (y0 - py) - (x0 - px) * (y2 - py)) / area;
            float w2 = 1 - w0 - w1;
            if (w0 >= 0 && w1 >= 0 && w2 >= 0) px_put(c, X, Y, cscale(col, (int)(180 + 120 * w2)) | flag);
        }
}
/* thick line made of round dabs */
static void cv_line(Canvas *c, float x0, float y0, float x1, float y1, float r, uint32_t col, uint32_t flag, float shade) {
    float len = sqrtf((x1 - x0) * (x1 - x0) + (y1 - y0) * (y1 - y0));
    int n = (int)(len * 2) + 1;
    for (int i = 0; i <= n; i++) {
        float t = (float)i / (float)n;
        cv_ellipse(c, x0 + (x1 - x0) * t, y0 + (y1 - y0) * t, r, r, col, flag, shade);
    }
}
static void cv_tint(Canvas *c, uint32_t col, float t) {
    for (int i = 0; i < c->w * c->h; i++) {
        uint32_t p = c->px[i];
        if (p >> 24) c->px[i] = cmix(p & 0xFFFFFF, col, t) | (p & 0xFF000000u);
    }
}
static Canvas canvas_spr(int id) {
    Canvas c = {spr[id], SS, SS, SPK};
    memset(spr[id], 0, sizeof spr[id]);
    return c;
}
static Canvas canvas_wpn(int w, int f) {
    Canvas c = {wpn[w][f], WPN_W, WPN_H, SPK};
    memset(wpn[w][f], 0, sizeof wpn[w][f]);
    return c;
}
/* iterate the raw pixels (X, Y) of a canvas along with logical coordinates (lx, ly) */
#define CV_EACH(c, X, Y, lx, ly) \
    for (int Y = 0; Y < (c)->h; Y++) \
        for (int X = 0; X < (c)->w; X++) \
            for (float lx = ((float)X + 0.5f) / (float)(c)->k, ly = ((float)Y + 0.5f) / (float)(c)->k, once_ = 1; once_ > 0; once_ = 0)

static void draw_imp(Canvas *c, int pose) { /* 0,1 walk  2 attack */
    uint32_t skin = RGB(128, 70, 46), belly = RGB(150, 92, 60), spike = RGB(232, 222, 196), dark = RGB(56, 26, 16);
    float ll = pose == 1 ? 26.4f : 25.4f, rl = pose == 1 ? 25.4f : 26.4f;
    /* legs + clawed feet */
    cv_ellipse(c, 12.5f, ll, 2.5f, 5.2f, skin, A_SHADE, 1);
    cv_ellipse(c, 19.5f, rl, 2.5f, 5.2f, skin, A_SHADE, 1);
    cv_ellipse(c, 12, ll + 4.6f, 2.9f, 1.2f, dark, A_SHADE, 0.5f);
    cv_ellipse(c, 20, rl + 4.6f, 2.9f, 1.2f, dark, A_SHADE, 0.5f);
    /* torso: broad shoulders tapering to the hips */
    cv_ellipse(c, 16, 15.5f, 6.8f, 5.0f, skin, A_SHADE, 1);
    cv_ellipse(c, 16, 20.0f, 4.8f, 3.6f, skin, A_SHADE, 1);
    cv_ellipse(c, 16, 17.5f, 2.6f, 3.6f, belly, A_SHADE, 1);
    for (int k = 0; k < 3; k++) cv_rect(c, 14, 15 + k * 2, 18, 16 + k * 2, cscale(belly, 170), A_SHADE);
    /* bony spikes on shoulders and chest */
    cv_tri(c, 9.5f, 12.5f, 12, 11.5f, 8.5f, 8.2f, spike, A_SHADE);
    cv_tri(c, 22.5f, 12.5f, 20, 11.5f, 23.5f, 8.2f, spike, A_SHADE);
    cv_tri(c, 12.5f, 14.5f, 14, 14.5f, 12.5f, 12.0f, spike, A_SHADE);
    cv_tri(c, 19.5f, 14.5f, 18, 14.5f, 19.5f, 12.0f, spike, A_SHADE);
    if (pose == 2) {
        /* arms raised, conjuring a fireball in the right hand */
        cv_ellipse(c, 8.0f, 9.5f, 2.0f, 5.5f, skin, A_SHADE, 1);
        cv_ellipse(c, 24.0f, 9.5f, 2.0f, 5.5f, skin, A_SHADE, 1);
        cv_ellipse(c, 8.0f, 4.5f, 1.8f, 1.5f, dark, A_SHADE, 0.5f);
        cv_ellipse(c, 25.5f, 3.6f, 3.6f, 3.4f, RGB(255, 130, 30), A_BRIGHT, 0);
        cv_ellipse(c, 25.5f, 3.6f, 1.9f, 1.8f, RGB(255, 240, 160), A_BRIGHT, 0);
    } else {
        float sw = pose == 1 ? -0.9f : 0.9f;
        cv_ellipse(c, 8.0f, 17.0f + sw, 2.0f, 6.0f, skin, A_SHADE, 1);
        cv_ellipse(c, 24.0f, 17.0f - sw, 2.0f, 6.0f, skin, A_SHADE, 1);
        cv_tri(c, 6.3f, 22.5f + sw, 9.7f, 22.5f + sw, 8.0f, 25.8f + sw, spike, A_SHADE);
        cv_tri(c, 22.3f, 22.5f - sw, 25.7f, 22.5f - sw, 24.0f, 25.8f - sw, spike, A_SHADE);
    }
    /* head with horns, glowing eyes, toothy mouth */
    cv_ellipse(c, 16, 8.0f, 4.3f, 4.4f, skin, A_SHADE, 1);
    cv_tri(c, 12.2f, 6.0f, 14.0f, 5.0f, 10.4f, 0.5f, spike, A_SHADE);
    cv_tri(c, 19.8f, 6.0f, 18.0f, 5.0f, 21.6f, 0.5f, spike, A_SHADE);
    cv_rect(c, 12, 6, 20, 7, dark, A_SHADE);
    cv_ellipse(c, 14.2f, 7.8f, 1.2f, 0.8f, RGB(255, 215, 50), A_BRIGHT, 0);
    cv_ellipse(c, 17.8f, 7.8f, 1.2f, 0.8f, RGB(255, 215, 50), A_BRIGHT, 0);
    if (pose == 2) {
        cv_ellipse(c, 16, 10.6f, 2.2f, 1.4f, RGB(255, 110, 40), A_BRIGHT, 0);
    } else {
        cv_rect(c, 14, 10, 19, 11, RGB(80, 10, 8), A_SHADE);
        cv_put(c, 14, 10, spike | A_SHADE); cv_put(c, 16, 10, spike | A_SHADE); cv_put(c, 18, 10, spike | A_SHADE);
    }
}

static void gen_sprites(void) {
    Canvas c;
    c = canvas_spr(SP_IMP_W1); draw_imp(&c, 0);
    c = canvas_spr(SP_IMP_W2); draw_imp(&c, 1);
    c = canvas_spr(SP_IMP_ATK); draw_imp(&c, 2);
    c = canvas_spr(SP_IMP_PAIN); draw_imp(&c, 0); cv_tint(&c, RGB(255, 200, 190), 0.45f);

    uint32_t skin = RGB(146, 74, 44), horn = RGB(226, 214, 182), blood = RGB(120, 8, 8);
    c = canvas_spr(SP_IMP_DIE);
    cv_ellipse(&c, 16, 29.6f, 9, 2.2f, blood, A_SHADE, 0.3f);
    cv_ellipse(&c, 15, 23.5f, 8, 5.8f, RGB(170, 60, 40), A_SHADE, 1);
    cv_ellipse(&c, 6.5f, 19, 2.4f, 5, skin, A_SHADE, 1);
    cv_ellipse(&c, 23, 18.5f, 4.6f, 4.3f, skin, A_SHADE, 1);
    cv_tri(&c, 25, 15.5f, 27, 16.8f, 29.5f, 12, horn, A_SHADE);
    cv_rect(&c, 21, 18, 26, 19, RGB(60, 10, 8), A_SHADE);
    cv_ellipse(&c, 13, 21, 3, 2, RGB(200, 20, 20), A_SHADE, 0.5f);

    c = canvas_spr(SP_IMP_DEAD);
    cv_ellipse(&c, 16, 29.6f, 13.5f, 2.4f, blood, A_SHADE, 0.3f);
    cv_ellipse(&c, 14, 27.6f, 9.5f, 3.1f, RGB(120, 58, 36), A_SHADE, 1);
    cv_ellipse(&c, 25.5f, 26.8f, 3.8f, 3.0f, RGB(130, 64, 40), A_SHADE, 1);
    cv_tri(&c, 26.5f, 24.5f, 28.5f, 25.5f, 30.5f, 21.5f, horn, A_SHADE);
    cv_ellipse(&c, 11, 27, 2.5f, 1.6f, RGB(190, 25, 20), A_SHADE, 0.4f);
    for (int i = 0; i < 4; i++) cv_rect(&c, 9 + i * 3, 26, 10 + i * 3, 29, RGB(215, 200, 170), A_SHADE);

    c = canvas_spr(SP_HEALTH);
    cv_rect(&c, 4, 13, 28, 32, RGB(225, 225, 222), A_SHADE);
    cv_rect(&c, 4, 13, 28, 16, RGB(250, 250, 250), A_SHADE);
    cv_rect(&c, 4, 29, 28, 32, RGB(160, 160, 158), A_SHADE);
    cv_rect(&c, 13, 16, 19, 29, RGB(215, 20, 20), A_SHADE);
    cv_rect(&c, 8, 19, 24, 25, RGB(215, 20, 20), A_SHADE);

    c = canvas_spr(SP_AMMO);
    for (int i = 0; i < 5; i++) {
        cv_rect(&c, 6 + i * 4, 9, 9 + i * 4, 19, RGB(200, 40, 30), A_SHADE);
        cv_rect(&c, 6 + i * 4, 9, 7 + i * 4, 19, RGB(240, 90, 70), A_SHADE);
        cv_rect(&c, 6 + i * 4, 16, 9 + i * 4, 19, RGB(215, 180, 60), A_SHADE);
    }
    cv_rect(&c, 3, 18, 29, 32, RGB(96, 90, 40), A_SHADE);
    cv_rect(&c, 3, 18, 29, 20, RGB(140, 132, 64), A_SHADE);
    cv_rect(&c, 9, 23, 23, 27, RGB(220, 200, 90), A_SHADE);

    c = canvas_spr(SP_LAMP);
    cv_ellipse(&c, 16, 30, 6.5f, 2.0f, RGB(70, 70, 76), A_SHADE, 1);
    cv_rect(&c, 15, 8, 18, 30, RGB(130, 130, 136), A_SHADE);
    cv_rect(&c, 15, 8, 16, 30, RGB(180, 180, 186), A_SHADE);
    cv_ellipse(&c, 16.5f, 5, 4.8f, 4.6f, RGB(255, 225, 150), A_BRIGHT, 0);
    cv_ellipse(&c, 16.5f, 5, 2.6f, 2.5f, RGB(255, 255, 235), A_BRIGHT, 0);

    for (int f = 0; f < 2; f++) {   /* fireball */
        c = canvas_spr(SP_FIRE1 + f);
        CV_EACH(&c, X, Y, lx, ly) {
            float dx = lx - 16, dy = ly - 16;
            float d = sqrtf(dx * dx + dy * dy) / (11.0f + 2.0f * (float)f);
            d += (hnoise((int)lx / 2, (int)ly / 2, 20 + f) - 0.5f) * 0.35f;
            if (d < 1) {
                float t = d * d;
                px_put(&c, X, Y, rgbf(255, 250 - 170 * t, 190 - 190 * t * 1.5f) | A_BRIGHT);
            }
        }
    }
    for (int f = 0; f < 2; f++) {   /* bullet puff */
        c = canvas_spr(SP_PUFF1 + f);
        float r = 5.0f + 4.0f * (float)f;
        CV_EACH(&c, X, Y, lx, ly) {
            float dx = lx - 16, dy = ly - 16;
            float d = sqrtf(dx * dx + dy * dy) / r;
            if (d < 1 && hnoise((int)lx, (int)ly, 30 + f) > d * (0.4f + 0.4f * (float)f)) {
                float v = 200 - 60 * d - 40 * (float)f;
                px_put(&c, X, Y, (f == 0 && d < 0.4f ? RGB(255, 230, 140) : rgbf(v, v, v)) | (f == 0 && d < 0.4f ? A_BRIGHT : A_SHADE));
            }
        }
    }
    for (int f = 0; f < 2; f++) {   /* blood */
        c = canvas_spr(SP_BLOOD1 + f);
        for (int k = 0; k < 7; k++) {
            float a = (float)k * 0.9f + (float)f, rr = 3.0f + 6.0f * (float)f * hnoise(k, 0, 40);
            cv_ellipse(&c, 16 + cosf(a) * rr, 16 + sinf(a) * rr + (float)f * 3, 2.2f - 0.5f * (float)f, 2.2f - 0.5f * (float)f,
                       RGB(190, 10, 10), A_SHADE, 0.6f);
        }
    }
    for (int f = 0; f < 2; f++) {   /* fire burst */
        c = canvas_spr(SP_BURST1 + f);
        CV_EACH(&c, X, Y, lx, ly) {
            float dx = lx - 16, dy = ly - 16;
            float d = sqrtf(dx * dx + dy * dy) / 15.0f + (hnoise((int)lx / 2, (int)ly / 2, 50 + f) - 0.5f) * 0.3f;
            if (d >= 1) continue;
            if (f == 0) px_put(&c, X, Y, rgbf(255, 240 - 160 * d, 140 - 140 * d) | A_BRIGHT);
            else if (d > 0.45f && hnoise((int)lx, (int)ly, 52) > 0.35f) px_put(&c, X, Y, rgbf(230, 110 - 70 * d, 20) | A_BRIGHT);
        }
    }

    /* shotgun, seen from behind; frame 1 has the muzzle flash */
    for (int f = 0; f < 3; f++) {
        Canvas w = canvas_wpn(WP_SHOTGUN, f);
        if (f == 1) {
            cv_ellipse(&w, 32, 9, 11, 9, RGB(255, 150, 30), A_BRIGHT, 0);
            for (int k = 0; k < 8; k++) {
                float a = (float)k * 0.785f + 0.3f;
                cv_tri(&w, 32, 9, 32 + cosf(a) * 15, 9 + sinf(a) * 11, 32 + cosf(a + 0.3f) * 6, 9 + sinf(a + 0.3f) * 5,
                       RGB(255, 190, 60), A_BRIGHT);
            }
            cv_ellipse(&w, 32, 10, 6, 5, RGB(255, 245, 190), A_BRIGHT, 0);
        }
        CV_EACH(&w, X, Y, lx, ly) {
            if (ly < 14) continue;
            float t = (ly - 14) / (float)(WPN_LH - 14);
            float hw = 4.0f + 7.0f * t;
            int wood = (ly >= 30 && ly < 43);
            if (wood) hw += 2.2f;
            float dx = (lx - 32) / hw;
            if (fabsf(dx) > 1) continue;
            float l = 0.55f + 0.7f * (1 - dx * dx) - 0.25f * (dx > 0 ? dx : 0);
            if (fabsf(dx) < 0.12f && !wood) l += 0.5f;
            uint32_t col;
            if (wood) {
                col = RGB(128, 80, 42);
                if (((int)ly - 30) % 3 == 2) l *= 0.6f;
            } else col = RGB(72, 72, 80);
            px_put(&w, X, Y, cscale(col, (int)(l * 256)) | A_SHADE);
        }
        cv_ellipse(&w, 32, 15, 3.0f, 1.4f, RGB(10, 10, 10), A_SHADE, 0);
        cv_ellipse(&w, 22.5f, 37.5f, 6.5f, 5.0f, RGB(205, 150, 112), A_SHADE, 1);  /* left hand on pump */
        for (int k = 0; k < 3; k++) cv_ellipse(&w, 39.5f, 33.5f + (float)k * 3.2f, 3.0f, 1.6f, RGB(196, 142, 104), A_SHADE, 1);
        cv_ellipse(&w, 41, 52, 9, 6, RGB(200, 146, 108), A_SHADE, 1);              /* right hand */
    }
}

static const char *const G_QUAD[16] = {"\x20","\xE2\x96\x98","\xE2\x96\x9D","\xE2\x96\x80","\xE2\x96\x96","\xE2\x96\x8C","\xE2\x96\x9E","\xE2\x96\x9B","\xE2\x96\x97","\xE2\x96\x9A","\xE2\x96\x90","\xE2\x96\x9C","\xE2\x96\x84","\xE2\x96\x99","\xE2\x96\x9F","\xE2\x96\x88"};
static const char *const G_SEXT[64] = {
    "\x20", "\xF0\x9F\xAC\x80", "\xF0\x9F\xAC\x81", "\xF0\x9F\xAC\x82", "\xF0\x9F\xAC\x83", "\xF0\x9F\xAC\x84", "\xF0\x9F\xAC\x85", "\xF0\x9F\xAC\x86",
    "\xF0\x9F\xAC\x87", "\xF0\x9F\xAC\x88", "\xF0\x9F\xAC\x89", "\xF0\x9F\xAC\x8A", "\xF0\x9F\xAC\x8B", "\xF0\x9F\xAC\x8C", "\xF0\x9F\xAC\x8D", "\xF0\x9F\xAC\x8E",
    "\xF0\x9F\xAC\x8F", "\xF0\x9F\xAC\x90", "\xF0\x9F\xAC\x91", "\xF0\x9F\xAC\x92", "\xF0\x9F\xAC\x93", "\xE2\x96\x8C", "\xF0\x9F\xAC\x94", "\xF0\x9F\xAC\x95",
    "\xF0\x9F\xAC\x96", "\xF0\x9F\xAC\x97", "\xF0\x9F\xAC\x98", "\xF0\x9F\xAC\x99", "\xF0\x9F\xAC\x9A", "\xF0\x9F\xAC\x9B", "\xF0\x9F\xAC\x9C", "\xF0\x9F\xAC\x9D",
    "\xF0\x9F\xAC\x9E", "\xF0\x9F\xAC\x9F", "\xF0\x9F\xAC\xA0", "\xF0\x9F\xAC\xA1", "\xF0\x9F\xAC\xA2", "\xF0\x9F\xAC\xA3", "\xF0\x9F\xAC\xA4", "\xF0\x9F\xAC\xA5",
    "\xF0\x9F\xAC\xA6", "\xF0\x9F\xAC\xA7", "\xE2\x96\x90", "\xF0\x9F\xAC\xA8", "\xF0\x9F\xAC\xA9", "\xF0\x9F\xAC\xAA", "\xF0\x9F\xAC\xAB", "\xF0\x9F\xAC\xAC",
    "\xF0\x9F\xAC\xAD", "\xF0\x9F\xAC\xAE", "\xF0\x9F\xAC\xAF", "\xF0\x9F\xAC\xB0", "\xF0\x9F\xAC\xB1", "\xF0\x9F\xAC\xB2", "\xF0\x9F\xAC\xB3", "\xF0\x9F\xAC\xB4",
    "\xF0\x9F\xAC\xB5", "\xF0\x9F\xAC\xB6", "\xF0\x9F\xAC\xB7", "\xF0\x9F\xAC\xB8", "\xF0\x9F\xAC\xB9", "\xF0\x9F\xAC\xBA", "\xF0\x9F\xAC\xBB", "\xE2\x96\x88",
};
static const char *const G_OCT[256] = {
    "\x20", "\xF0\x9C\xBA\xA8", "\xF0\x9C\xBA\xAB", "\xF0\x9F\xAE\x82", "\xF0\x9C\xB4\x80", "\xE2\x96\x98", "\xF0\x9C\xB4\x81", "\xF0\x9C\xB4\x82",
    "\xF0\x9C\xB4\x83", "\xF0\x9C\xB4\x84", "\xE2\x96\x9D", "\xF0\x9C\xB4\x85", "\xF0\x9C\xB4\x86", "\xF0\x9C\xB4\x87", "\xF0\x9C\xB4\x88", "\xE2\x96\x80",
    "\xF0\x9C\xB4\x89", "\xF0\x9C\xB4\x8A", "\xF0\x9C\xB4\x8B", "\xF0\x9C\xB4\x8C", "\xF0\x9F\xAF\xA6", "\xF0\x9C\xB4\x8D", "\xF0\x9C\xB4\x8E", "\xF0\x9C\xB4\x8F",
    "\xF0\x9C\xB4\x90", "\xF0\x9C\xB4\x91", "\xF0\x9C\xB4\x92", "\xF0\x9C\xB4\x93", "\xF0\x9C\xB4\x94", "\xF0\x9C\xB4\x95", "\xF0\x9C\xB4\x96", "\xF0\x9C\xB4\x97",
    "\xF0\x9C\xB4\x98", "\xF0\x9C\xB4\x99", "\xF0\x9C\xB4\x9A", "\xF0\x9C\xB4\x9B", "\xF0\x9C\xB4\x9C", "\xF0\x9C\xB4\x9D", "\xF0\x9C\xB4\x9E", "\xF0\x9C\xB4\x9F",
    "\xF0\x9F\xAF\xA7", "\xF0\x9C\xB4\xA0", "\xF0\x9C\xB4\xA1", "\xF0\x9C\xB4\xA2", "\xF0\x9C\xB4\xA3", "\xF0\x9C\xB4\xA4", "\xF0\x9C\xB4\xA5", "\xF0\x9C\xB4\xA6",
    "\xF0\x9C\xB4\xA7", "\xF0\x9C\xB4\xA8", "\xF0\x9C\xB4\xA9", "\xF0\x9C\xB4\xAA", "\xF0\x9C\xB4\xAB", "\xF0\x9C\xB4\xAC", "\xF0\x9C\xB4\xAD", "\xF0\x9C\xB4\xAE",
    "\xF0\x9C\xB4\xAF", "\xF0\x9C\xB4\xB0", "\xF0\x9C\xB4\xB1", "\xF0\x9C\xB4\xB2", "\xF0\x9C\xB4\xB3", "\xF0\x9C\xB4\xB4", "\xF0\x9C\xB4\xB5", "\xF0\x9F\xAE\x85",
    "\xF0\x9C\xBA\xA3", "\xF0\x9C\xB4\xB6", "\xF0\x9C\xB4\xB7", "\xF0\x9C\xB4\xB8", "\xF0\x9C\xB4\xB9", "\xF0\x9C\xB4\xBA", "\xF0\x9C\xB4\xBB", "\xF0\x9C\xB4\xBC",
    "\xF0\x9C\xB4\xBD", "\xF0\x9C\xB4\xBE", "\xF0\x9C\xB4\xBF", "\xF0\x9C\xB5\x80", "\xF0\x9C\xB5\x81", "\xF0\x9C\xB5\x82", "\xF0\x9C\xB5\x83", "\xF0\x9C\xB5\x84",
    "\xE2\x96\x96", "\xF0\x9C\xB5\x85", "\xF0\x9C\xB5\x86", "\xF0\x9C\xB5\x87", "\xF0\x9C\xB5\x88", "\xE2\x96\x8C", "\xF0\x9C\xB5\x89", "\xF0\x9C\xB5\x8A",
    "\xF0\x9C\xB5\x8B", "\xF0\x9C\xB5\x8C", "\xE2\x96\x9E", "\xF0\x9C\xB5\x8D", "\xF0\x9C\xB5\x8E", "\xF0\x9C\xB5\x8F", "\xF0\x9C\xB5\x90", "\xE2\x96\x9B",
    "\xF0\x9C\xB5\x91", "\xF0\x9C\xB5\x92", "\xF0\x9C\xB5\x93", "\xF0\x9C\xB5\x94", "\xF0\x9C\xB5\x95", "\xF0\x9C\xB5\x96", "\xF0\x9C\xB5\x97", "\xF0\x9C\xB5\x98",
    "\xF0\x9C\xB5\x99", "\xF0\x9C\xB5\x9A", "\xF0\x9C\xB5\x9B", "\xF0\x9C\xB5\x9C", "\xF0\x9C\xB5\x9D", "\xF0\x9C\xB5\x9E", "\xF0\x9C\xB5\x9F", "\xF0\x9C\xB5\xA0",
    "\xF0\x9C\xB5\xA1", "\xF0\x9C\xB5\xA2", "\xF0\x9C\xB5\xA3", "\xF0\x9C\xB5\xA4", "\xF0\x9C\xB5\xA5", "\xF0\x9C\xB5\xA6", "\xF0\x9C\xB5\xA7", "\xF0\x9C\xB5\xA8",
    "\xF0\x9C\xB5\xA9", "\xF0\x9C\xB5\xAA", "\xF0\x9C\xB5\xAB", "\xF0\x9C\xB5\xAC", "\xF0\x9C\xB5\xAD", "\xF0\x9C\xB5\xAE", "\xF0\x9C\xB5\xAF", "\xF0\x9C\xB5\xB0",
    "\xF0\x9C\xBA\xA0", "\xF0\x9C\xB5\xB1", "\xF0\x9C\xB5\xB2", "\xF0\x9C\xB5\xB3", "\xF0\x9C\xB5\xB4", "\xF0\x9C\xB5\xB5", "\xF0\x9C\xB5\xB6", "\xF0\x9C\xB5\xB7",
    "\xF0\x9C\xB5\xB8", "\xF0\x9C\xB5\xB9", "\xF0\x9C\xB5\xBA", "\xF0\x9C\xB5\xBB", "\xF0\x9C\xB5\xBC", "\xF0\x9C\xB5\xBD", "\xF0\x9C\xB5\xBE", "\xF0\x9C\xB5\xBF",
    "\xF0\x9C\xB6\x80", "\xF0\x9C\xB6\x81", "\xF0\x9C\xB6\x82", "\xF0\x9C\xB6\x83", "\xF0\x9C\xB6\x84", "\xF0\x9C\xB6\x85", "\xF0\x9C\xB6\x86", "\xF0\x9C\xB6\x87",
    "\xF0\x9C\xB6\x88", "\xF0\x9C\xB6\x89", "\xF0\x9C\xB6\x8A", "\xF0\x9C\xB6\x8B", "\xF0\x9C\xB6\x8C", "\xF0\x9C\xB6\x8D", "\xF0\x9C\xB6\x8E", "\xF0\x9C\xB6\x8F",
    "\xE2\x96\x97", "\xF0\x9C\xB6\x90", "\xF0\x9C\xB6\x91", "\xF0\x9C\xB6\x92", "\xF0\x9C\xB6\x93", "\xE2\x96\x9A", "\xF0\x9C\xB6\x94", "\xF0\x9C\xB6\x95",
    "\xF0\x9C\xB6\x96", "\xF0\x9C\xB6\x97", "\xE2\x96\x90", "\xF0\x9C\xB6\x98", "\xF0\x9C\xB6\x99", "\xF0\x9C\xB6\x9A", "\xF0\x9C\xB6\x9B", "\xE2\x96\x9C",
    "\xF0\x9C\xB6\x9C", "\xF0\x9C\xB6\x9D", "\xF0\x9C\xB6\x9E", "\xF0\x9C\xB6\x9F", "\xF0\x9C\xB6\xA0", "\xF0\x9C\xB6\xA1", "\xF0\x9C\xB6\xA2", "\xF0\x9C\xB6\xA3",
    "\xF0\x9C\xB6\xA4", "\xF0\x9C\xB6\xA5", "\xF0\x9C\xB6\xA6", "\xF0\x9C\xB6\xA7", "\xF0\x9C\xB6\xA8", "\xF0\x9C\xB6\xA9", "\xF0\x9C\xB6\xAA", "\xF0\x9C\xB6\xAB",
    "\xE2\x96\x82", "\xF0\x9C\xB6\xAC", "\xF0\x9C\xB6\xAD", "\xF0\x9C\xB6\xAE", "\xF0\x9C\xB6\xAF", "\xF0\x9C\xB6\xB0", "\xF0\x9C\xB6\xB1", "\xF0\x9C\xB6\xB2",
    "\xF0\x9C\xB6\xB3", "\xF0\x9C\xB6\xB4", "\xF0\x9C\xB6\xB5", "\xF0\x9C\xB6\xB6", "\xF0\x9C\xB6\xB7", "\xF0\x9C\xB6\xB8", "\xF0\x9C\xB6\xB9", "\xF0\x9C\xB6\xBA",
    "\xF0\x9C\xB6\xBB", "\xF0\x9C\xB6\xBC", "\xF0\x9C\xB6\xBD", "\xF0\x9C\xB6\xBE", "\xF0\x9C\xB6\xBF", "\xF0\x9C\xB7\x80", "\xF0\x9C\xB7\x81", "\xF0\x9C\xB7\x82",
    "\xF0\x9C\xB7\x83", "\xF0\x9C\xB7\x84", "\xF0\x9C\xB7\x85", "\xF0\x9C\xB7\x86", "\xF0\x9C\xB7\x87", "\xF0\x9C\xB7\x88", "\xF0\x9C\xB7\x89", "\xF0\x9C\xB7\x8A",
    "\xF0\x9C\xB7\x8B", "\xF0\x9C\xB7\x8C", "\xF0\x9C\xB7\x8D", "\xF0\x9C\xB7\x8E", "\xF0\x9C\xB7\x8F", "\xF0\x9C\xB7\x90", "\xF0\x9C\xB7\x91", "\xF0\x9C\xB7\x92",
    "\xF0\x9C\xB7\x93", "\xF0\x9C\xB7\x94", "\xF0\x9C\xB7\x95", "\xF0\x9C\xB7\x96", "\xF0\x9C\xB7\x97", "\xF0\x9C\xB7\x98", "\xF0\x9C\xB7\x99", "\xF0\x9C\xB7\x9A",
    "\xE2\x96\x84", "\xF0\x9C\xB7\x9B", "\xF0\x9C\xB7\x9C", "\xF0\x9C\xB7\x9D", "\xF0\x9C\xB7\x9E", "\xE2\x96\x99", "\xF0\x9C\xB7\x9F", "\xF0\x9C\xB7\xA0",
    "\xF0\x9C\xB7\xA1", "\xF0\x9C\xB7\xA2", "\xE2\x96\x9F", "\xF0\x9C\xB7\xA3", "\xE2\x96\x86", "\xF0\x9C\xB7\xA4", "\xF0\x9C\xB7\xA5", "\xE2\x96\x88",
};

/* ======================================================================
 * Level state
 * ====================================================================== */

#define MAXM 64
static uint8_t map[MAXM][MAXM];       /* wall texture id, 0 = open */
static uint8_t flr[MAXM][MAXM];       /* floor flags */
#define FL_SKY 1
#define FL_HAZARD 2
static int MW, MH, level_idx = 0;
static const LevelDef *LV = &LEVELS[0];
static float fogk = 1.0f, world_clock = 0;
static uint32_t fogcol = 0;   /* distance fades toward this (black indoors, horizon colour outdoors) */

static void cat(char *dst, size_t cap, const char *s) {
    size_t n = strlen(dst);
    while (*s && n + 1 < cap) dst[n++] = *s++;
    dst[n] = 0;
}
static void cat_int(char *dst, size_t cap, int v) {
    char b[16];
    int n = 0;
    do { b[n++] = (char)('0' + v % 10); v /= 10; } while (v);
    char s[16];
    int k = 0;
    while (n) s[k++] = b[--n];
    s[k] = 0;
    cat(dst, cap, s);
}

static int tile_at(int x, int y) {
    if (x < 0 || y < 0 || x >= MW || y >= MH) return T_BRICK;
    return map[y][x];
}
static int solid_at(float x, float y) { return tile_at((int)floorf(x), (int)floorf(y)) != 0; }
static inline int floor_at(int x, int y) {
    if (x < 0 || y < 0 || x >= MW || y >= MH) return 0;
    return flr[y][x];
}

/* ---- extra textures ---- */
static void gen_textures2(void) {
    for (int y = 0; y < TS; y++)
        for (int x = 0; x < TS; x++) {
            int i = y * TS + x;
            float fx = (float)x, fy = (float)y;
            { /* hell rock with glowing cracks */
                float n = vnoise(fx / 8, fy / 8, 60, 8) * 0.6f + vnoise(fx / 4, fy / 4, 61, 16) * 0.3f + hnoise(x, y, 62) * 0.1f;
                float r = 30 + 120 * n, g = 12 + 42 * n, b = 8 + 26 * n;
                float c = fabsf(vnoise(fx / 8, fy / 8, 63, 8) - 0.5f);
                if (y % 32 == 0 || (x + (y / 32) * 16) % 32 == 0) { r *= 0.45f; g *= 0.45f; b *= 0.45f; }
                else if (c < 0.022f) { float k = 1 - c / 0.022f; r += 200 * k; g += 90 * k; b += 10 * k; }
                tex[T_HELL][i] = rgbf(r, g, b);
            }
            { /* green marble with gold trim */
                float v = sinf((fx + fy) * 0.196f + vnoise(fx / 8, fy / 8, 64, 8) * 9.0f);
                float n = 0.85f + 0.15f * hnoise(x, y, 65);
                float r = 46 * n, g = 100 * n, b = 72 * n;
                if (v > 0.8f) { float k = (v - 0.8f) * 5; r += 120 * k; g += 110 * k; b += 110 * k; }
                if (x % 32 == 0 || y % 32 == 0) { r = 150; g = 118; b = 48; }
                if (x % 32 == 1 || y % 32 == 1) { r = 210; g = 175; b = 80; }
                if (x % 32 == 31 || y % 32 == 31) { r = 80; g = 62; b = 25; }
                tex[T_MARBLE][i] = rgbf(r, g, b);
            }
            { /* metal diamond plate */
                int dx = x % 8, dy = y % 8;
                float n = 0.9f + 0.1f * hnoise(x, y, 66) + 0.08f * (vnoise(fx / 16, fy / 16, 67, 4) - 0.5f);
                float r = 88 * n, g = 90 * n, b = 96 * n;
                if ((dx == dy || dx == 7 - dy) && dx > 1 && dx < 6) { r *= 1.35f; g *= 1.35f; b *= 1.35f; }
                if (x % 32 == 0 || y % 32 == 0) { r = 40; g = 40; b = 44; }
                if ((x % 32 == 3 || x % 32 == 28) && (y % 32 == 3 || y % 32 == 28)) { r = 150; g = 150; b = 156; }
                tex[T_FLOOR2][i] = rgbf(r, g, b);
            }
            { /* dark concrete ceiling */
                float n = 0.8f + 0.2f * vnoise(fx / 8, fy / 8, 68, 8) + 0.06f * hnoise(x, y, 69);
                float r = 52 * n, g = 50 * n, b = 54 * n;
                if (x % 32 == 0 || y % 32 == 0) { r = 24; g = 24; b = 26; }
                if (x >= 28 && x <= 35 && y >= 28 && y <= 35) { r = 255; g = 170; b = 90; }
                tex[T_CEIL2][i] = rgbf(r, g, b);
            }
            { /* dirt and grass */
                float a = vnoise(fx / 8, fy / 8, 70, 8), b2 = vnoise(fx / 4, fy / 4, 71, 16);
                float n = 0.8f + 0.2f * hnoise(x, y, 72);
                float r = (88 - 30 * a) * n, g = (68 + 20 * a) * n, b = (44 - 10 * a) * n;
                if (b2 > 0.62f) { r *= 0.75f; g *= 1.08f; b *= 0.7f; }
                if (hnoise(x, y, 73) > 0.985f) { r = 150; g = 145; b = 135; }
                tex[T_DIRT][i] = rgbf(r, g, b);
            }
            { /* slime and lava */
                float v = vnoise(fx / 8, fy / 8, 74, 8), w = vnoise(fx / 4, fy / 4, 75, 16);
                float s = 0.5f + 0.5f * sinf(v * 14.0f + w * 4.0f);
                tex[T_SLIME][i] = rgbf(25 + 90 * s, 120 + 120 * s, 25 + 55 * s);
                float l = powf(0.5f + 0.5f * sinf(v * 11.0f + w * 5.0f), 2.0f);
                tex[T_LAVA][i] = rgbf(170 + 85 * l, 30 + 170 * l, 5 + 50 * l);
            }
            { /* hell floor tiles */
                float n = 0.7f + 0.3f * vnoise(fx / 8, fy / 8, 76, 8) + 0.08f * hnoise(x, y, 77);
                float r = 90 * n, g = 34 * n, b = 28 * n;
                if (x % 32 == 0 || y % 32 == 0) { r = 30; g = 10; b = 8; }
                float c = fabsf(vnoise(fx / 16, fy / 16, 78, 4) - 0.5f);
                if (c < 0.02f) { r = 230; g = 90; b = 20; }
                tex[T_HELLFLOOR][i] = rgbf(r, g, b);
            }
            { /* hell ceiling */
                float n = 0.6f + 0.4f * vnoise(fx / 8, fy / 8, 79, 8);
                tex[T_HELLCEIL][i] = rgbf(48 * n, 16 * n, 12 * n);
            }
        }
}

/* ---- sky panorama ---- */
#define SKY_W 512
#define SKY_H 128
static uint32_t skytex[SKY_H * SKY_W];
static int sky_kind = -1;
static void gen_sky(int kind) {
    if (kind == sky_kind) return;
    sky_kind = kind;
    const float TAU = 6.2831853f;
    for (int y = 0; y < SKY_H; y++)
        for (int x = 0; x < SKY_W; x++) {
            float t = (float)y / (SKY_H - 1), u = (float)x / SKY_W;
            uint32_t c;
            if (kind == 2) {
                c = t < 0.6f ? cmix(RGB(25, 0, 0), RGB(150, 25, 5), t / 0.6f) : cmix(RGB(150, 25, 5), RGB(255, 110, 20), (t - 0.6f) / 0.4f);
                float cl = vnoise((float)x / 32, (float)y / 4, 85, 16);
                if (cl > 0.55f) c = cmix(c, RGB(40, 5, 5), (cl - 0.55f) * 1.8f);
                float h = 0.70f + 0.10f * fabsf(sinf(u * TAU * 5)) + 0.08f * fabsf(sinf(u * TAU * 13 + 1)) + 0.05f * vnoise(u * 64, 0, 86, 64);
                if (t > h) c = cmix(RGB(30, 6, 4), RGB(10, 2, 2), (t - h) * 3);
            } else {
                c = t < 0.55f ? cmix(RGB(14, 18, 50), RGB(80, 60, 120), t / 0.55f) : cmix(RGB(80, 60, 120), RGB(245, 150, 90), (t - 0.55f) / 0.45f);
                if (t < 0.45f && hnoise(x, y, 80) > 0.992f) c = RGB(230, 230, 255);
                float cl = vnoise((float)x / 32, (float)y / 8, 81, 16);
                if (cl > 0.62f && t > 0.25f) c = cmix(c, RGB(230, 140, 150), (cl - 0.62f) * 1.6f);
                float h = 0.74f + 0.09f * sinf(u * TAU * 3) + 0.05f * sinf(u * TAU * 7 + 1) + 0.04f * vnoise(u * 64, 0, 82, 64);
                if (t > h) c = cmix(RGB(42, 32, 58), RGB(22, 18, 30), (t - h) * 3);
            }
            skytex[y * SKY_W + x] = c;
        }
}

/* ---- more sprites: zombie soldier, brute demon, torches ---- */
static void draw_zombie(Canvas *c, int pose) { /* 0,1 walk 2 fire 3 aim */
    uint32_t skin = RGB(196, 170, 140), suit = RGB(92, 104, 62), pants = RGB(74, 62, 46), boot = RGB(40, 34, 28);
    uint32_t gun = RGB(58, 58, 64), hair = RGB(78, 54, 34);
    float ll = pose == 1 ? 26.4f : 25.6f, rl = pose == 1 ? 25.6f : 26.4f;
    cv_ellipse(c, 13.2f, ll, 2.3f, 5.2f, pants, A_SHADE, 1);
    cv_ellipse(c, 18.8f, rl, 2.3f, 5.2f, pants, A_SHADE, 1);
    cv_ellipse(c, 12.8f, ll + 4.7f, 2.7f, 1.2f, boot, A_SHADE, 0.5f);
    cv_ellipse(c, 19.2f, rl + 4.7f, 2.7f, 1.2f, boot, A_SHADE, 0.5f);
    cv_ellipse(c, 16, 16.5f, 5.6f, 6.4f, suit, A_SHADE, 1);
    cv_rect(c, 11, 20, 21, 22, RGB(60, 44, 30), A_SHADE);
    cv_rect(c, 15, 20, 17, 22, RGB(170, 150, 80), A_SHADE);
    cv_ellipse(c, 16, 7.8f, 3.5f, 4.0f, skin, A_SHADE, 1);
    cv_ellipse(c, 16, 5.0f, 3.7f, 1.9f, hair, A_SHADE, 1);
    cv_put(c, 14, 8, RGB(140, 20, 20) | A_BRIGHT);
    cv_put(c, 17, 8, RGB(140, 20, 20) | A_BRIGHT);
    cv_rect(c, 15, 10, 17, 11, RGB(90, 40, 40), A_SHADE);
    if (pose >= 2) {
        cv_ellipse(c, 11.5f, 15, 2.0f, 3.5f, suit, A_SHADE, 1);
        cv_ellipse(c, 20.5f, 15, 2.0f, 3.5f, suit, A_SHADE, 1);
        cv_ellipse(c, 16, 15.5f, 3.0f, 2.2f, gun, A_SHADE, 1);
        cv_ellipse(c, 16, 15.2f, 1.2f, 1.0f, RGB(10, 10, 10), A_SHADE, 0);
        cv_ellipse(c, 13, 16.5f, 1.6f, 1.3f, skin, A_SHADE, 1);
        cv_ellipse(c, 19, 16.5f, 1.6f, 1.3f, skin, A_SHADE, 1);
        if (pose == 2) {
            cv_ellipse(c, 16, 13.0f, 5.0f, 4.2f, RGB(255, 190, 60), A_BRIGHT, 0);
            cv_ellipse(c, 16, 13.0f, 2.4f, 2.0f, RGB(255, 250, 210), A_BRIGHT, 0);
        }
    } else {
        float sw = pose == 1 ? -0.7f : 0.7f;
        cv_ellipse(c, 10.2f, 16.5f + sw, 1.9f, 5.0f, suit, A_SHADE, 1);
        cv_ellipse(c, 21.8f, 16.5f - sw, 1.9f, 5.0f, suit, A_SHADE, 1);
        for (int k = 0; k <= 10; k++) {   /* rifle held across the body */
            float tt = (float)k / 10.0f;
            cv_ellipse(c, 9 + 15 * tt, 22 - 10 * tt, 1.3f, 1.1f, gun, A_SHADE, 0.6f);
        }
        cv_ellipse(c, 11, 20.8f, 1.5f, 1.3f, skin, A_SHADE, 1);
        cv_ellipse(c, 21, 14.5f, 1.5f, 1.3f, skin, A_SHADE, 1);
    }
}

static void draw_brute(Canvas *c, int pose) { /* 0,1 walk 2 bite */
    uint32_t skin = RGB(214, 118, 128), dark = RGB(110, 36, 46), hoof = RGB(50, 30, 30), bone = RGB(236, 226, 205);
    float ll = pose == 1 ? 27.3f : 26.5f, rl = pose == 1 ? 26.5f : 27.3f;
    cv_ellipse(c, 10.5f, ll, 3.4f, 4.3f, skin, A_SHADE, 1);
    cv_ellipse(c, 21.5f, rl, 3.4f, 4.3f, skin, A_SHADE, 1);
    cv_ellipse(c, 10.5f, ll + 3.6f, 3.2f, 1.2f, hoof, A_SHADE, 0.5f);
    cv_ellipse(c, 21.5f, rl + 3.6f, 3.2f, 1.2f, hoof, A_SHADE, 0.5f);
    cv_ellipse(c, 16, 19.5f, 10.5f, 7.6f, skin, A_SHADE, 1);
    cv_ellipse(c, 16, 22, 6, 4, RGB(232, 150, 156), A_SHADE, 1);
    float aw = pose == 2 ? -2.0f : (pose == 1 ? 0.8f : -0.8f);
    cv_ellipse(c, 4.8f, 20 + aw, 2.4f, 4.4f, skin, A_SHADE, 1);
    cv_ellipse(c, 27.2f, 20 - aw, 2.4f, 4.4f, skin, A_SHADE, 1);
    cv_ellipse(c, 16, 11.0f, 7.8f, 6.4f, skin, A_SHADE, 1);
    cv_tri(c, 10.5f, 6.5f, 13, 6, 9.5f, 2.5f, bone, A_SHADE);
    cv_tri(c, 21.5f, 6.5f, 19, 6, 22.5f, 2.5f, bone, A_SHADE);
    cv_ellipse(c, 12.6f, 8.6f, 1.5f, 1.0f, RGB(255, 70, 40), A_BRIGHT, 0);
    cv_ellipse(c, 19.4f, 8.6f, 1.5f, 1.0f, RGB(255, 70, 40), A_BRIGHT, 0);
    if (pose == 2) {   /* jaws wide open */
        cv_ellipse(c, 16, 14.0f, 6.0f, 4.4f, RGB(90, 10, 15), A_SHADE, 0.3f);
        for (int k = 0; k < 5; k++) {
            float tx = 11.5f + (float)k * 2.25f;
            cv_tri(c, tx - 1, 10.4f, tx + 1, 10.4f, tx, 13.0f, bone, A_SHADE);
            cv_tri(c, tx - 1, 17.8f, tx + 1, 17.8f, tx, 15.2f, bone, A_SHADE);
        }
    } else {
        cv_rect(c, 10, 13, 23, 15, dark, A_SHADE);
        for (int k = 0; k < 6; k++) cv_tri(c, 10.5f + (float)k * 2.2f, 13, 12.3f + (float)k * 2.2f, 13, 11.4f + (float)k * 2.2f, 15.2f, bone, A_SHADE);
    }
}

static void draw_corpse(Canvas *c, uint32_t body, uint32_t head, int dying) {
    uint32_t blood = RGB(120, 8, 8);
    if (dying) {
        cv_ellipse(c, 16, 29.6f, 9, 2.2f, blood, A_SHADE, 0.3f);
        cv_ellipse(c, 15, 23.5f, 8, 5.8f, cmix(body, RGB(200, 30, 30), 0.35f), A_SHADE, 1);
        cv_ellipse(c, 23, 18.5f, 4.4f, 4.1f, head, A_SHADE, 1);
        cv_ellipse(c, 13, 21, 3, 2, RGB(200, 20, 20), A_SHADE, 0.5f);
    } else {
        cv_ellipse(c, 16, 29.6f, 13.5f, 2.4f, blood, A_SHADE, 0.3f);
        cv_ellipse(c, 14, 27.6f, 9.5f, 3.1f, cscale(body, 200), A_SHADE, 1);
        cv_ellipse(c, 25.5f, 26.8f, 3.6f, 2.9f, cscale(head, 210), A_SHADE, 1);
        cv_ellipse(c, 11, 27, 2.5f, 1.6f, RGB(190, 25, 20), A_SHADE, 0.4f);
    }
}

static void gen_sprites2(void) {
    Canvas c;
    c = canvas_spr(SP_ZOM_W1); draw_zombie(&c, 0);
    c = canvas_spr(SP_ZOM_W2); draw_zombie(&c, 1);
    c = canvas_spr(SP_ZOM_ATK); draw_zombie(&c, 2);
    c = canvas_spr(SP_ZOM_PAIN); draw_zombie(&c, 3); cv_tint(&c, RGB(255, 200, 190), 0.45f);
    c = canvas_spr(SP_ZOM_DIE); draw_corpse(&c, RGB(92, 104, 62), RGB(196, 170, 140), 1);
    c = canvas_spr(SP_ZOM_DEAD); draw_corpse(&c, RGB(92, 104, 62), RGB(196, 170, 140), 0);
    c = canvas_spr(SP_BRU_W1); draw_brute(&c, 0);
    c = canvas_spr(SP_BRU_W2); draw_brute(&c, 1);
    c = canvas_spr(SP_BRU_ATK); draw_brute(&c, 2);
    c = canvas_spr(SP_BRU_PAIN); draw_brute(&c, 0); cv_tint(&c, RGB(255, 230, 230), 0.45f);
    c = canvas_spr(SP_BRU_DIE); draw_corpse(&c, RGB(214, 118, 128), RGB(214, 118, 128), 1);
    c = canvas_spr(SP_BRU_DEAD); draw_corpse(&c, RGB(214, 118, 128), RGB(214, 118, 128), 0);
    for (int f = 0; f < 2; f++) {   /* hell torches */
        c = canvas_spr(SP_TORCH1 + f);
        cv_ellipse(&c, 16, 30, 5.5f, 1.8f, RGB(50, 40, 40), A_SHADE, 1);
        cv_rect(&c, 14, 12, 18, 30, RGB(70, 60, 60), A_SHADE);
        cv_rect(&c, 14, 12, 15, 30, RGB(110, 95, 95), A_SHADE);
        cv_ellipse(&c, 16, 12, 4.5f, 1.6f, RGB(80, 70, 70), A_SHADE, 1);
        for (int y = 0; y < 12; y++)
            for (int x = 8; x < 24; x++) {
                float dx = ((float)x + 0.5f - 16) / 4.6f, dy = ((float)y + 0.5f - 10.5f) / 9.0f;
                float wob = 0.25f * sinf((float)y * 0.9f + (float)f * 2.5f);
                float d = (dx - wob * (1 - dy)) * (dx - wob * (1 - dy)) + dy * dy * (dy < 0 ? 1.0f : 3.0f);
                d += (hnoise(x, y, 90 + f) - 0.5f) * 0.3f;
                if (d < 1) cv_put(&c, x, y, rgbf(255, 240 - 170 * d, 120 - 120 * d) | A_BRIGHT);
            }
    }
}

/* ======================================================================
 * Game state
 * ====================================================================== */

enum {
    ET_NONE,
    ET_IMP, ET_ZOMBIE, ET_BRUTE, ET_SERGEANT, ET_CACO, ET_SKULL, ET_REVENANT, ET_CYBER,   /* monsters */
    ET_HEALTH, ET_AMMO, ET_WEAPON, ET_LAMP,                                              /* things */
    ET_FIREBALL, ET_CACOBALL, ET_HOMING, ET_CROCKET, ET_ROCKET, ET_PLASMA,               /* projectiles */
    ET_PUFF, ET_BLOOD, ET_BURST, ET_EXPLO, ET_SMOKE, ET_SPARK, ET_PLASPOP                /* effects */
};
enum { ST_IDLE, ST_CHASE, ST_ATTACK, ST_PAIN, ST_CHARGE, ST_DYING, ST_DEAD };
enum { GS_TITLE, GS_PLAY, GS_DEAD, GS_INTER, GS_WIN };
enum { AM_BULLETS, AM_SHELLS, AM_ROCKETS, AM_CELLS, AM_COUNT };

typedef struct {
    int type, state, hp, kind, bounces, burst;
    float x, y, z, vx, vy;
    float t, cd, anim, lx, ly, seed, ft, trail;
} Ent;

typedef struct {
    int hp;
    float speed, radius, w, h, pain, windup, cd0, cd1;
    int spr;
    float fly;      /* hover height for flying monsters */
    float range;    /* attack range */
} MonInfo;
static const MonInfo MON[8] = {
    /*               hp    speed  rad    w      h      pain   windup cd0   cd1   sprites    fly    range */
    /* imp      */ {60,   1.6f, 0.28f, 0.95f, 0.95f, 0.55f, 0.45f, 1.3f, 3.0f, SP_IMP_W1, 0,     11},
    /* zombie   */ {30,   1.3f, 0.25f, 0.92f, 0.92f, 0.80f, 0.40f, 1.1f, 2.6f, SP_ZOM_W1, 0,     14},
    /* brute    */ {150,  2.7f, 0.36f, 1.18f, 1.10f, 0.30f, 0.30f, 0.6f, 1.0f, SP_BRU_W1, 0,     1.25f},
    /* sergeant */ {40,   1.35f, 0.25f, 0.92f, 0.92f, 0.70f, 0.45f, 1.4f, 2.8f, SP_SGT_W1, 0,    11},
    /* caco     */ {220,  1.1f, 0.42f, 1.05f, 1.05f, 0.45f, 0.45f, 1.4f, 2.8f, SP_CAC_W1, 0.30f, 12},
    /* skull    */ {40,   2.0f, 0.22f, 0.55f, 0.55f, 0.90f, 0.40f, 1.6f, 2.8f, SP_SKL_W1, 0.32f, 8},
    /* revenant */ {280,  2.3f, 0.27f, 0.95f, 1.18f, 0.35f, 0.40f, 1.2f, 2.4f, SP_REV_W1, 0,     13},
    /* cyber    */ {1200, 1.4f, 0.62f, 1.90f, 2.05f, 0.05f, 0.55f, 1.4f, 2.2f, SP_CYB_W1, 0,     18},
};
static int is_mon(int type) { return type >= ET_IMP && type <= ET_CYBER; }
static const MonInfo *mon_info(const Ent *e) { return &MON[e->type - ET_IMP]; }

typedef struct {
    const char *name, *ammo_name;
    int ammo;
    float cooldown;
} WeapInfo;
static const WeapInfo WEAP[WP_COUNT] = {
    {"PISTOL", "BULLETS", AM_BULLETS, 0.36f},
    {"SHOTGUN", "SHELLS", AM_SHELLS, 0.62f},
    {"CHAINGUN", "BULLETS", AM_BULLETS, 0.095f},
    {"ROCKET LAUNCHER", "ROCKETS", AM_ROCKETS, 0.72f},
    {"PLASMA RIFLE", "CELLS", AM_CELLS, 0.09f},
};
static const int AMMO_MAX[AM_COUNT] = {200, 50, 50, 300};
static const int AMMO_BOX[AM_COUNT] = {20, 8, 4, 40};    /* what a full pickup gives */

#define MAXE 600
static Ent ents[MAXE];
static int nents;

typedef struct {
    float x, y, a, vx, vy, camz;
    int hp, kills;
    int ammo[AM_COUNT], has[WP_COUNT], weapon, want;
    float fire_cd, hurt, bonus, bob, recoil, flash, turn_t, turn_v, use_cd, haz_t, switch_t, spin;
    int turn_dir;
} Player;
static Player P;

static int game_state = GS_TITLE, total_mon = 0, show_map = 0, truecolor = 1, start_level = 0;
static int lvl_start_hp = 100, lvl_start_ammo[AM_COUNT], lvl_start_has[WP_COUNT], lvl_start_weapon = WP_SHOTGUN;
static int g_kills = 0, g_total = 0;
static float g_time = 0, play_time = 0, msg_t = 0, title_t = 0, boom = 0, shake = 0;
static char msg[96];
static float fps = 0;

static void set_msg(const char *s) {
    size_t n = strlen(s);
    if (n >= sizeof msg) n = sizeof msg - 1;
    memcpy(msg, s, n); msg[n] = 0;
    msg_t = 2.5f;
}

static Ent *spawn(int type, float x, float y, float z) {
    Ent *e = NULL;
    for (int i = 0; i < nents; i++)
        if (ents[i].type == ET_NONE) { e = &ents[i]; break; }
    if (!e) {
        if (nents >= MAXE) return NULL;
        e = &ents[nents++];
    }
    memset(e, 0, sizeof *e);
    e->type = type; e->x = x; e->y = y; e->z = z;
    e->seed = frnd() * 6.28f;
    return e;
}

static int is_floor_ch(char c) { return c == '.' || c == ':' || c == ',' || c == ';'; }
static int floor_flags_ch(char c) {
    return (c == ':' || c == ';' ? FL_SKY : 0) | (c == ',' || c == ';' ? FL_HAZARD : 0);
}

static void give_start_kit(void) {
    memset(P.ammo, 0, sizeof P.ammo);
    memset(P.has, 0, sizeof P.has);
    P.hp = 100;
    P.has[WP_PISTOL] = P.has[WP_SHOTGUN] = 1;
    P.ammo[AM_BULLETS] = 50; P.ammo[AM_SHELLS] = 16;
    P.weapon = P.want = WP_SHOTGUN;
}

static void load_level(int idx, int fresh) {
    if (idx < 0) idx = 0;
    if (idx >= NUM_LEVELS) idx = NUM_LEVELS - 1;
    level_idx = idx;
    LV = &LEVELS[idx];
    MW = LV->w; MH = LV->h; fogk = LV->fog;
    Player keep = P;
    memset(&P, 0, sizeof P);
    if (fresh) give_start_kit();
    else {
        P.hp = keep.hp; P.weapon = P.want = keep.want;
        memcpy(P.ammo, keep.ammo, sizeof P.ammo);
        memcpy(P.has, keep.has, sizeof P.has);
    }
    lvl_start_hp = P.hp; lvl_start_weapon = P.weapon;
    memcpy(lvl_start_ammo, P.ammo, sizeof P.ammo);
    memcpy(lvl_start_has, P.has, sizeof P.has);
    nents = 0; total_mon = 0;
    memset(map, 0, sizeof map);
    memset(flr, 0, sizeof flr);
    for (int y = 0; y < MH; y++)
        for (int x = 0; x < MW; x++) {
            char c = LV->rows[y][x];
            float cx = (float)x + 0.5f, cy = (float)y + 0.5f;
            int t = 0;
            switch (c) {
            case '#': t = T_BRICK; break;
            case '%': t = T_STONE; break;
            case '=': t = T_TECH; break;
            case '&': t = T_WOOD; break;
            case '$': t = T_HELL; break;
            case 'M': t = T_MARBLE; break;
            case 'D': t = T_DOOR; break;
            case 'X': t = T_EXIT; break;
            }
            map[y][x] = (uint8_t)t;
            if (t) continue;
            if (is_floor_ch(c)) flr[y][x] = (uint8_t)floor_flags_ch(c);
            else {   /* an entity: its floor is the same as a neighbouring floor tile */
                static const int nb[4][2] = {{-1, 0}, {1, 0}, {0, -1}, {0, 1}};
                for (int k = 0; k < 4; k++) {
                    int nx = x + nb[k][0], ny = y + nb[k][1];
                    if (nx >= 0 && ny >= 0 && nx < MW && ny < MH && is_floor_ch(LV->rows[ny][nx])) {
                        flr[y][x] = (uint8_t)(floor_flags_ch(LV->rows[ny][nx]) & FL_SKY);
                        break;
                    }
                }
            }
            Ent *e = NULL, *it = NULL;
            switch (c) {
            case 'P': P.x = cx; P.y = cy; break;
            case 'i': e = spawn(ET_IMP, cx, cy, 0); break;
            case 'z': e = spawn(ET_ZOMBIE, cx, cy, 0); break;
            case 'b': e = spawn(ET_BRUTE, cx, cy, 0); break;
            case 's': e = spawn(ET_SERGEANT, cx, cy, 0); break;
            case 'o': e = spawn(ET_CACO, cx, cy, 0); break;
            case 'k': e = spawn(ET_SKULL, cx, cy, 0); break;
            case 'r': e = spawn(ET_REVENANT, cx, cy, 0); break;
            case 'Y': e = spawn(ET_CYBER, cx, cy, 0); break;
            case 'H': spawn(ET_HEALTH, cx, cy, 0); break;
            case 'A': it = spawn(ET_AMMO, cx, cy, 0); if (it) it->kind = AM_SHELLS; break;
            case 'C': it = spawn(ET_AMMO, cx, cy, 0); if (it) it->kind = AM_BULLETS; break;
            case 'R': it = spawn(ET_AMMO, cx, cy, 0); if (it) it->kind = AM_ROCKETS; break;
            case 'Q': it = spawn(ET_AMMO, cx, cy, 0); if (it) it->kind = AM_CELLS; break;
            case '3': it = spawn(ET_WEAPON, cx, cy, 0); if (it) it->kind = WP_CHAINGUN; break;
            case '4': it = spawn(ET_WEAPON, cx, cy, 0); if (it) it->kind = WP_ROCKET; break;
            case '5': it = spawn(ET_WEAPON, cx, cy, 0); if (it) it->kind = WP_PLASMA; break;
            case 'L': spawn(ET_LAMP, cx, cy, 0); break;
            }
            if (e) { e->hp = mon_info(e)->hp; e->z = mon_info(e)->fly; total_mon++; }
        }
    /* face the most open direction */
    float best = -1;
    for (int k = 0; k < 4; k++) {
        float a = (float)k * 1.5707963f, d = 0;
        while (d < 30 && !solid_at(P.x + cosf(a) * d, P.y + sinf(a) * d)) d += 0.25f;
        if (d > best) { best = d; P.a = a; }
    }
    P.camz = 0.5f; P.fire_cd = 0.4f;
    play_time = 0; boom = shake = 0;
    if (LV->sky) gen_sky(LV->sky);
    fogcol = LV->sky == 1 ? RGB(64, 50, 84) : LV->sky == 2 ? RGB(110, 28, 8) : 0;
    char m[96];
    size_t n = 0;
    const char *pre = "LEVEL ";
    while (*pre) m[n++] = *pre++;
    m[n++] = (char)('1' + idx);
    m[n++] = ':'; m[n++] = ' ';
    for (const char *s = LV->name; *s && n < sizeof m - 1; s++) m[n++] = *s;
    m[n] = 0;
    set_msg(m);
}

/* ---- ray casting ---- */
typedef struct { float dist, wallx; int tile, side; } Hit;

static Hit cast_ray(float ox, float oy, float dx, float dy, float maxd) {
    Hit h = {maxd, 0, 0, 0};
    int mx = (int)floorf(ox), my = (int)floorf(oy);
    float ddx = dx == 0 ? 1e30f : fabsf(1 / dx), ddy = dy == 0 ? 1e30f : fabsf(1 / dy);
    int sx, sy;
    float sdx, sdy;
    if (dx < 0) { sx = -1; sdx = (ox - (float)mx) * ddx; } else { sx = 1; sdx = ((float)mx + 1 - ox) * ddx; }
    if (dy < 0) { sy = -1; sdy = (oy - (float)my) * ddy; } else { sy = 1; sdy = ((float)my + 1 - oy) * ddy; }
    int side = 0;
    for (int steps = 0; steps < 256; steps++) {
        if (fminf(sdx, sdy) > maxd) return h;
        if (sdx < sdy) { sdx += ddx; mx += sx; side = 0; }
        else { sdy += ddy; my += sy; side = 1; }
        int t = tile_at(mx, my);
        if (t) {
            h.tile = t; h.side = side;
            h.dist = side == 0 ? sdx - ddx : sdy - ddy;
            float wx = side == 0 ? oy + h.dist * dy : ox + h.dist * dx;
            h.wallx = wx - floorf(wx);
            return h;
        }
    }
    return h;
}

static int line_of_sight(float ax, float ay, float bx, float by) {
    float dx = bx - ax, dy = by - ay, d = sqrtf(dx * dx + dy * dy);
    if (d < 1e-4f) return 1;
    Hit h = cast_ray(ax, ay, dx / d, dy / d, d);
    return h.tile == 0 || h.dist >= d;
}

static int box_free(float x, float y, float r) {
    return !solid_at(x - r, y - r) && !solid_at(x + r, y - r) && !solid_at(x - r, y + r) && !solid_at(x + r, y + r);
}

static int can_move(float ox, float oy, float nx, float ny, float r, const Ent *self, int is_player) {
    if (!box_free(nx, ny, r)) return 0;
    int flyer = self && is_mon(self->type) && mon_info(self)->fly > 0;
    for (int i = 0; i < nents; i++) {
        const Ent *e = &ents[i];
        if (e == self) continue;
        float rad;
        if (e->type == ET_LAMP && !flyer) rad = 0.25f;
        else if (is_mon(e->type) && e->state < ST_DYING) rad = mon_info(e)->radius;
        else continue;
        float lim = rad + r;
        float dn = (e->x - nx) * (e->x - nx) + (e->y - ny) * (e->y - ny);
        float dold = (e->x - ox) * (e->x - ox) + (e->y - oy) * (e->y - oy);
        if (dn < lim * lim && dn < dold) return 0;
    }
    if (!is_player && game_state == GS_PLAY) {
        float lim = r + 0.25f;
        float dn = (P.x - nx) * (P.x - nx) + (P.y - ny) * (P.y - ny);
        float dold = (P.x - ox) * (P.x - ox) + (P.y - oy) * (P.y - oy);
        if (dn < lim * lim && dn < dold) return 0;
    }
    return 1;
}

static void hurt_player(int d) {
    if (game_state != GS_PLAY || d <= 0) return;
    P.hp -= d;
    P.hurt = fminf(1.0f, P.hurt + (float)d / 30.0f + 0.2f);
    if (P.hp <= 0) {
        P.hp = 0;
        game_state = GS_DEAD;
        set_msg("YOU DIED");
    }
}

static void damage_mon(Ent *e, int d) {
    if (e->state >= ST_DYING || d <= 0) return;
    const MonInfo *mi = mon_info(e);
    e->hp -= d;
    e->lx = P.x; e->ly = P.y;
    if (e->hp <= 0) {
        e->state = ST_DYING; e->t = 0;
        P.kills++;
        Ent *a = NULL;
        if (e->type == ET_ZOMBIE) { a = spawn(ET_AMMO, e->x + 0.15f, e->y + 0.1f, 0); if (a) { a->kind = AM_BULLETS; a->hp = 10; } }
        if (e->type == ET_SERGEANT) { a = spawn(ET_AMMO, e->x + 0.15f, e->y + 0.1f, 0); if (a) { a->kind = AM_SHELLS; a->hp = 4; } }
        if (e->type == ET_CYBER) set_msg("THE CYBERDEMON FALLS!");
        else if (P.kills == total_mon) set_msg("ALL MONSTERS SLAIN - FIND THE EXIT");
    } else if (e->state == ST_IDLE || (e->state != ST_CHARGE && frnd() < mi->pain)) {
        e->state = ST_PAIN; e->t = 0.22f;
    } else if (e->state == ST_IDLE) e->state = ST_CHASE;
}

/* blast damage with falloff, blocked by walls */
static void explode(float x, float y, float radius, float dmg, int self_scale_pct) {
    spawn(ET_EXPLO, x, y, 0.0f);
    int n0 = nents;
    for (int i = 0; i < n0; i++) {
        Ent *e = &ents[i];
        if (!is_mon(e->type) || e->state >= ST_DYING) continue;
        float dx = e->x - x, dy = e->y - y, d = sqrtf(dx * dx + dy * dy) - mon_info(e)->radius;
        if (d < 0) d = 0;
        if (d < radius && line_of_sight(x, y, e->x, e->y)) {
            damage_mon(e, (int)(dmg * (1 - d / radius)));
            if (e->state == ST_IDLE) e->state = ST_CHASE;
        }
    }
    float dx = P.x - x, dy = P.y - y, d = sqrtf(dx * dx + dy * dy);
    if (d < radius && line_of_sight(x, y, P.x, P.y)) hurt_player((int)(dmg * (1 - d / radius) * (float)self_scale_pct / 100.0f));
    boom = fmaxf(boom, 1.0f - d / 12.0f);
    shake = fmaxf(shake, 1.0f - d / 7.0f);
}

/* bullets: n rays with random spread; returns nothing, spawns blood or puffs */
static void fire_hitscan(int pellets, float spread, int dmin, int dmax) {
    float dmg[MAXE] = {0};
    int n0 = nents;   /* puffs/blood spawned below must not be damaged */
    for (int p = 0; p < pellets; p++) {
        float a = P.a + (frnd() - 0.5f) * spread;
        float dx = cosf(a), dy = sinf(a);
        Hit h = cast_ray(P.x, P.y, dx, dy, 48);
        float bd = h.dist;
        int best = -1;
        for (int i = 0; i < n0; i++) {
            Ent *e = &ents[i];
            if (!is_mon(e->type) || e->state >= ST_DYING) continue;
            float rx = e->x - P.x, ry = e->y - P.y;
            float along = rx * dx + ry * dy;
            if (along <= 0.05f || along >= bd) continue;
            float perp = fabsf(rx * dy - ry * dx);
            if (perp < mon_info(e)->radius + 0.06f) { best = i; bd = along; }
        }
        if (best >= 0) {
            dmg[best] += (float)irnd(dmin, dmax);
            spawn(ET_BLOOD, P.x + dx * (bd - 0.2f), P.y + dy * (bd - 0.2f), 0.35f + frnd() * 0.3f + ents[best].z);
        } else if (h.tile) {
            spawn(ET_PUFF, P.x + dx * (h.dist - 0.04f), P.y + dy * (h.dist - 0.04f), 0.32f + frnd() * 0.3f);
        }
    }
    for (int i = 0; i < n0; i++)
        if (dmg[i] > 0 && is_mon(ents[i].type)) damage_mon(&ents[i], (int)dmg[i]);
}

static void alert_monsters(float radius) {
    for (int i = 0; i < nents; i++) {
        Ent *e = &ents[i];
        if (is_mon(e->type) && e->state == ST_IDLE) {
            float dx = e->x - P.x, dy = e->y - P.y;
            if (dx * dx + dy * dy < radius * radius) { e->state = ST_CHASE; e->lx = P.x; e->ly = P.y; e->cd = 0.5f + frnd(); }
        }
    }
}

static int pick_best_weapon(void) {
    static const int pref[WP_COUNT] = {WP_PLASMA, WP_CHAINGUN, WP_SHOTGUN, WP_PISTOL, WP_ROCKET};
    for (int i = 0; i < WP_COUNT; i++)
        if (P.has[pref[i]] && P.ammo[WEAP[pref[i]].ammo] > 0) return pref[i];
    return P.weapon;
}

static void fire_weapon(void) {
    int w = P.weapon;
    P.ammo[WEAP[w].ammo]--;
    P.fire_cd = WEAP[w].cooldown;
    P.flash = 1;
    float dx = cosf(P.a), dy = sinf(P.a);
    switch (w) {
    case WP_PISTOL: fire_hitscan(1, P.recoil > 0.2f ? 0.05f : 0.01f, 8, 15); P.recoil = 0.6f; break;
    case WP_SHOTGUN: fire_hitscan(7, 0.12f, 5, 15); P.recoil = 1; break;
    case WP_CHAINGUN: fire_hitscan(1, 0.06f, 7, 14); P.recoil = 0.35f; P.spin += 1; break;
    case WP_ROCKET: {
        Ent *r = spawn(ET_ROCKET, P.x + dx * 0.45f, P.y + dy * 0.45f, 0.4f);
        if (r) { r->vx = dx * 10.0f; r->vy = dy * 10.0f; }
        P.recoil = 1;
    } break;
    case WP_PLASMA: {
        float a = P.a + (frnd() - 0.5f) * 0.03f;
        Ent *r = spawn(ET_PLASMA, P.x + cosf(a) * 0.45f, P.y + sinf(a) * 0.45f, 0.42f);
        if (r) { r->vx = cosf(a) * 17.0f; r->vy = sinf(a) * 17.0f; }
        P.recoil = 0.25f;
    } break;
    }
    alert_monsters(w == WP_PLASMA ? 9 : 12);
}

static void use_action(void) {
    float dx = cosf(P.a), dy = sinf(P.a);
    Hit h = cast_ray(P.x, P.y, dx, dy, 1.6f);
    if (h.tile == T_DOOR) {
        int mx = (int)floorf(P.x + dx * (h.dist + 0.01f)), my = (int)floorf(P.y + dy * (h.dist + 0.01f));
        if (tile_at(mx, my) == T_DOOR) {
            map[my][mx] = 0;
            /* a door between outdoor tiles opens to the sky */
            int sky = (floor_at(mx - 1, my) & floor_at(mx + 1, my) & FL_SKY) | (floor_at(mx, my - 1) & floor_at(mx, my + 1) & FL_SKY);
            flr[my][mx] = (uint8_t)sky;
            set_msg("THE DOOR GRINDS OPEN");
        }
    } else if (h.tile == T_EXIT) {
        g_kills += P.kills; g_total += total_mon; g_time += play_time;
        game_state = level_idx + 1 < NUM_LEVELS ? GS_INTER : GS_WIN;
    }
}

static void update_player(float dt, double t) {
    float dx = cosf(P.a), dy = sinf(P.a), rx = -dy, ry = dx;
    float fwd = hmax(hamt(K_UP, t), hamt(K_W, t)) - hmax(hamt(K_DOWN, t), hamt(K_S, t));
    float str = hmax(hamt(K_D, t), hamt(K_DOT, t)) - hmax(hamt(K_A, t), hamt(K_COMMA, t));
    float turnf = hamt(K_RIGHT, t) - hamt(K_LEFT, t);
    int turn = turnf > 0 ? 1 : turnf < 0 ? -1 : 0;
    if (turn != P.turn_dir) { P.turn_dir = turn; P.turn_t = 0; }
    else P.turn_t += dt;
    float want = turnf * 2.6f * (0.4f + 0.6f * fminf(1.0f, P.turn_t / 0.25f));
    P.turn_v += (want - P.turn_v) * fminf(1.0f, dt * (turn ? 25.0f : 30.0f));
    P.a += P.turn_v * dt;
    if (P.a > 3.14159265f) P.a -= 6.2831853f;
    if (P.a < -3.14159265f) P.a += 6.2831853f;

    float tvx = dx * fwd + rx * str, tvy = dy * fwd + ry * str;
    float l = sqrtf(tvx * tvx + tvy * tvy);
    float top = held(K_RUN, t) ? 5.2f : 3.3f;
    if (l > 0) { float m = fminf(1.0f, l) * top / l; tvx *= m; tvy *= m; }
    float k = fminf(1.0f, dt * (l > 0 ? 12.0f : 22.0f));
    P.vx += (tvx - P.vx) * k;
    P.vy += (tvy - P.vy) * k;
    float nx = P.x + P.vx * dt, ny = P.y + P.vy * dt;
    if (can_move(P.x, P.y, nx, P.y, 0.22f, NULL, 1)) P.x = nx; else P.vx = 0;
    if (can_move(P.x, P.y, P.x, ny, 0.22f, NULL, 1)) P.y = ny; else P.vy = 0;
    float spd = sqrtf(P.vx * P.vx + P.vy * P.vy);
    P.bob += spd * dt * 2.4f;
    P.camz = 0.5f + sinf(P.bob * 2) * 0.014f * fminf(1.5f, spd / 3.3f);

    /* slime / lava */
    if (floor_at((int)floorf(P.x), (int)floorf(P.y)) & FL_HAZARD) {
        P.haz_t += dt;
        if (P.haz_t > 0.55f) { P.haz_t -= 0.55f; hurt_player(LV->lava ? 7 : 4); }
    } else P.haz_t = 0.4f;   /* first step onto the hazard bites quickly */

    /* weapon selection: lower the current gun, swap, raise the new one */
    for (int w = 0; w < WP_COUNT; w++)
        if (k_edge[K_W1 + w]) {
            if (P.has[w]) P.want = w;
            else set_msg("YOU DON'T HAVE THAT WEAPON YET");
        }
    if (k_edge[K_NEXTW]) {
        for (int i = 1; i <= WP_COUNT; i++) {
            int w = (P.want + i) % WP_COUNT;
            if (P.has[w] && P.ammo[WEAP[w].ammo] > 0) { P.want = w; break; }
        }
    }
    if (P.want != P.weapon) {
        P.switch_t += dt * 7.0f;
        if (P.switch_t >= 1) { P.switch_t = 1; P.weapon = P.want; P.fire_cd = fmaxf(P.fire_cd, 0.05f); }
    } else if (P.switch_t > 0) P.switch_t = fmaxf(0, P.switch_t - dt * 7.0f);

    P.fire_cd -= dt;
    if (held(K_FIRE, t) && P.fire_cd <= 0 && P.switch_t == 0 && P.want == P.weapon) {
        if (P.ammo[WEAP[P.weapon].ammo] > 0) fire_weapon();
        else {
            int b = pick_best_weapon();
            if (b != P.weapon) P.want = b;
            else if (k_edge[K_FIRE]) set_msg("OUT OF AMMO!");
            P.fire_cd = 0.3f;
        }
    }
    P.use_cd -= dt;
    if (k_edge[K_USE] && P.use_cd <= 0) { use_action(); P.use_cd = 0.25f; }

    for (int i = 0; i < nents; i++) {   /* pickups */
        Ent *e = &ents[i];
        if (e->type != ET_HEALTH && e->type != ET_AMMO && e->type != ET_WEAPON) continue;
        float ex = e->x - P.x, ey = e->y - P.y;
        if (ex * ex + ey * ey > 0.55f * 0.55f) continue;
        if (e->type == ET_HEALTH) {
            if (P.hp >= 100) continue;
            P.hp = mini(100, P.hp + 25);
            set_msg("PICKED UP A MEDIKIT");
        } else if (e->type == ET_AMMO) {
            int am = e->kind;
            if (P.ammo[am] >= AMMO_MAX[am]) continue;
            int amt = e->hp ? e->hp : AMMO_BOX[am];
            P.ammo[am] = mini(AMMO_MAX[am], P.ammo[am] + amt);
            static const char *const names[AM_COUNT] = {"PICKED UP A BOX OF BULLETS", "PICKED UP SOME SHELLS",
                                                          "PICKED UP ROCKETS", "PICKED UP AN ENERGY CELL"};
            set_msg(names[am]);
        } else {
            int w = e->kind, am = WEAP[w].ammo;
            P.ammo[am] = mini(AMMO_MAX[am], P.ammo[am] + AMMO_BOX[am] * (w == WP_PLASMA ? 1 : 2));
            if (!P.has[w]) { P.has[w] = 1; P.want = w; }
            char m[96] = "YOU GOT THE ";
            cat(m, sizeof m, WEAP[w].name);
            cat(m, sizeof m, "!");
            set_msg(m);
        }
        P.bonus = 1;
        e->type = ET_NONE;
    }
}

static void monster_attack(Ent *e, float dist, int see) {
    float px = P.x - e->x, py = P.y - e->y;
    float ux = dist > 0 ? px / dist : 1, uy = dist > 0 ? py / dist : 0;
    Ent *f = NULL;
    switch (e->type) {
    case ET_IMP:
        if (dist < 1.3f) hurt_player(irnd(6, 12));
        else if ((f = spawn(ET_FIREBALL, e->x + ux * 0.4f, e->y + uy * 0.4f, 0.42f))) { f->vx = ux * 5.5f; f->vy = uy * 5.5f; }
        break;
    case ET_ZOMBIE:
        e->ft = 0.15f;
        if (see && frnd() < clampf(0.9f - dist * 0.045f, 0.25f, 0.9f)) hurt_player(irnd(3, 10));
        break;
    case ET_SERGEANT: {
        e->ft = 0.15f;
        int d = 0;
        for (int p = 0; p < 3; p++)
            if (see && frnd() < clampf(0.85f - dist * 0.05f, 0.2f, 0.85f)) d += irnd(3, 8);
        hurt_player(d);
    } break;
    case ET_BRUTE:
        if (dist < 1.6f) hurt_player(irnd(10, 22));
        break;
    case ET_CACO:
        if (dist < 1.5f) hurt_player(irnd(10, 20));
        else if ((f = spawn(ET_CACOBALL, e->x + ux * 0.5f, e->y + uy * 0.5f, e->z + 0.35f))) { f->vx = ux * 6.0f; f->vy = uy * 6.0f; }
        break;
    case ET_SKULL:
        e->state = ST_CHARGE; e->t = 0.9f;
        e->vx = ux * 8.5f; e->vy = uy * 8.5f;
        return;
    case ET_REVENANT:
        if (dist < 1.4f) { hurt_player(irnd(8, 16)); break; }
        e->ft = 0.2f;
        if ((f = spawn(ET_HOMING, e->x + ux * 0.4f, e->y + uy * 0.4f, 0.8f))) { f->vx = ux * 6.0f; f->vy = uy * 6.0f; }
        break;
    case ET_CYBER: {
        /* rockets come in bursts of three */
        float a = atan2f(uy, ux) + (frnd() - 0.5f) * 0.08f;
        float sx = e->x + cosf(a) * 0.8f - sinf(a) * 0.35f, sy = e->y + sinf(a) * 0.8f + cosf(a) * 0.35f;
        if ((f = spawn(ET_CROCKET, sx, sy, 0.7f))) { f->vx = cosf(a) * 10.0f; f->vy = sinf(a) * 10.0f; }
        e->ft = 0.15f;
        if (--e->burst > 0) { e->t = 0.32f; return; }   /* stay in the attack state */
    } break;
    }
    const MonInfo *mi = mon_info(e);
    e->cd = mi->cd0 + frnd() * (mi->cd1 - mi->cd0);
    e->state = ST_CHASE;
}

static void update_mon(Ent *e, float dt) {
    const MonInfo *mi = mon_info(e);
    if (e->state == ST_DYING) {
        e->t += dt;
        e->z = fmaxf(0, e->z - dt * 1.2f);   /* flyers drop */
        float dur = e->type == ET_CYBER ? 1.6f : e->type == ET_SKULL ? 0.35f : 0.45f;
        if (e->type == ET_CYBER && ((int)(e->t * 8) != (int)((e->t - dt) * 8))) {
            Ent *x = spawn(ET_EXPLO, e->x + (frnd() - 0.5f) * 1.2f, e->y + (frnd() - 0.5f) * 1.2f, 0.4f + frnd() * 0.8f);
            (void)x;
            boom = fmaxf(boom, 0.5f);
        }
        if (e->t > dur) e->state = ST_DEAD;
        return;
    }
    if (e->state == ST_DEAD) return;
    e->ft -= dt;
    if (mi->fly > 0) e->z = mi->fly + sinf(world_clock * 2.0f + e->seed) * 0.06f;
    float px = P.x - e->x, py = P.y - e->y, dist = sqrtf(px * px + py * py);
    int alive = game_state == GS_PLAY;
    int see = alive && dist < 22 && line_of_sight(e->x, e->y, P.x, P.y);
    if (see) { e->lx = P.x; e->ly = P.y; }
    switch (e->state) {
    case ST_IDLE:
        if (see && dist < (e->type == ET_CYBER ? 20.0f : 15.0f)) {
            e->state = ST_CHASE; e->cd = 0.5f + frnd();
            if (e->type == ET_CYBER) set_msg("THE CYBERDEMON HAS SEEN YOU");
        }
        return;
    case ST_PAIN:
        e->t -= dt;
        if (e->t <= 0) e->state = ST_CHASE;
        return;
    case ST_ATTACK:
        e->t -= dt;
        if (e->t <= 0) {
            if (alive) monster_attack(e, dist, see);
            else e->state = ST_CHASE;
        }
        return;
    case ST_CHARGE: {   /* lost soul flying at you */
        e->t -= dt;
        float mx = e->vx * dt, my = e->vy * dt;
        int hitwall = 0;
        if (box_free(e->x + mx, e->y, mi->radius)) e->x += mx; else hitwall = 1;
        if (box_free(e->x, e->y + my, mi->radius)) e->y += my; else hitwall = 1;
        float ddx = P.x - e->x, ddy = P.y - e->y;
        if (alive && ddx * ddx + ddy * ddy < 0.5f * 0.5f) { hurt_player(irnd(8, 15)); hitwall = 1; }
        if (hitwall || e->t <= 0) {
            e->vx = e->vy = 0; e->state = ST_CHASE;
            e->cd = mi->cd0 + frnd() * (mi->cd1 - mi->cd0);
        }
        return;
    }
    case ST_CHASE: {
        e->cd -= dt;
        if (see && e->cd <= 0) {
            int go = dist < mi->range;
            if (e->type == ET_REVENANT && dist < 1.4f) go = 1;
            if (go) {
                e->state = ST_ATTACK; e->t = mi->windup;
                if (e->type == ET_CYBER) e->burst = 3;
                return;
            }
        }
        float tx = e->lx - e->x, ty = e->ly - e->y, td = sqrtf(tx * tx + ty * ty);
        float stop = (e->type == ET_BRUTE || e->type == ET_REVENANT) ? 0.5f : e->type == ET_CYBER ? 2.5f : 0.7f;
        if (td < stop) return;
        tx /= td; ty /= td;
        float wig = (see && e->type != ET_BRUTE) ? sinf(e->anim * 1.7f + e->seed) * 0.7f : 0;
        float mx = (tx - ty * wig) * mi->speed * dt, my = (ty + tx * wig) * mi->speed * dt;
        if (can_move(e->x, e->y, e->x + mx, e->y, mi->radius, e, 0)) e->x += mx;
        if (can_move(e->x, e->y, e->x, e->y + my, mi->radius, e, 0)) e->y += my;
        e->anim += dt * (e->type == ET_BRUTE ? 1.6f : e->type == ET_CYBER ? 0.7f : 1.0f);
        return;
    }
    }
}

static void update_projectile(Ent *e, float dt) {
    e->t += dt;
    int player_shot = e->type == ET_ROCKET || e->type == ET_PLASMA;
    /* smoke trails */
    if (e->type == ET_ROCKET || e->type == ET_HOMING || e->type == ET_CROCKET) {
        e->trail -= dt;
        if (e->trail <= 0) { e->trail = 0.045f; spawn(ET_SMOKE, e->x - e->vx * 0.02f, e->y - e->vy * 0.02f, e->z); }
    }
    /* revenant missiles steer toward you */
    if (e->type == ET_HOMING && game_state == GS_PLAY) {
        float cur = atan2f(e->vy, e->vx), want = atan2f(P.y - e->y, P.x - e->x);
        float d = want - cur;
        while (d > 3.14159f) d -= 6.28318f;
        while (d < -3.14159f) d += 6.28318f;
        float maxturn = 2.2f * dt;
        cur += clampf(d, -maxturn, maxturn);
        float sp = sqrtf(e->vx * e->vx + e->vy * e->vy);
        e->vx = cosf(cur) * sp; e->vy = sinf(cur) * sp;
    }
    int steps = 3;
    float sdt = dt / (float)steps;
    for (int s = 0; s < steps; s++) {
        float ox = e->x, oy = e->y;
        float nx = e->x + e->vx * sdt, ny = e->y + e->vy * sdt;
        int hit_wall = 0;
        if (e->type == ET_ROCKET) {
            /* bounce off walls, one axis at a time */
            if (solid_at(nx, e->y)) { e->vx = -e->vx * 0.92f; hit_wall = 1; } else e->x = nx;
            if (solid_at(e->x, ny)) { e->vy = -e->vy * 0.92f; hit_wall = 1; } else e->y = ny;
            if (hit_wall) {
                e->bounces++;
                spawn(ET_SPARK, ox, oy, e->z);
                if (e->bounces > 4) { e->type = ET_NONE; explode(ox, oy, 2.6f, 130, 60); return; }
                hit_wall = 0;
            }
        } else {
            if (solid_at(nx, ny)) hit_wall = 1;
            else { e->x = nx; e->y = ny; }
        }
        if (hit_wall || e->t > 6) {
            int type = e->type;
            e->type = ET_NONE;
            switch (type) {
            case ET_PLASMA: spawn(ET_PLASPOP, ox, oy, e->z); break;
            case ET_CROCKET: explode(ox, oy, 2.0f, 55, 100); break;
            case ET_HOMING: explode(ox, oy, 1.4f, 40, 100); break;
            default: spawn(ET_BURST, ox, oy, 0.2f); break;
            }
            return;
        }
        if (player_shot) {
            for (int i = 0; i < nents; i++) {
                Ent *m = &ents[i];
                if (!is_mon(m->type) || m->state >= ST_DYING) continue;
                float dx = m->x - e->x, dy = m->y - e->y, r = mon_info(m)->radius + 0.14f;
                if (dx * dx + dy * dy > r * r) continue;
                if (e->type == ET_PLASMA) {
                    damage_mon(m, irnd(12, 25));
                    spawn(ET_PLASPOP, e->x, e->y, e->z);
                    e->type = ET_NONE;
                } else {
                    damage_mon(m, irnd(20, 40));   /* direct hit, then the blast */
                    e->type = ET_NONE;
                    explode(e->x, e->y, 2.6f, 130, 60);
                }
                return;
            }
            /* a bounced rocket can come back for you */
            if (e->type == ET_ROCKET && e->t > 0.35f && game_state == GS_PLAY) {
                float dx = P.x - e->x, dy = P.y - e->y;
                if (dx * dx + dy * dy < 0.35f * 0.35f) { e->type = ET_NONE; explode(e->x, e->y, 2.6f, 130, 60); return; }
            }
        } else if (game_state == GS_PLAY) {
            float dx = P.x - e->x, dy = P.y - e->y;
            if (dx * dx + dy * dy < 0.4f * 0.4f) {
                int type = e->type;
                e->type = ET_NONE;
                switch (type) {
                case ET_FIREBALL: hurt_player(irnd(8, 15)); spawn(ET_BURST, e->x, e->y, 0.2f); break;
                case ET_CACOBALL: hurt_player(irnd(10, 20)); spawn(ET_BURST, e->x, e->y, 0.2f); break;
                case ET_HOMING: hurt_player(irnd(10, 20)); explode(e->x, e->y, 1.4f, 30, 100); break;
                case ET_CROCKET: hurt_player(irnd(10, 25)); explode(e->x, e->y, 2.0f, 55, 100); break;
                }
                return;
            }
        }
    }
}

static void update_world(float dt) {
    for (int i = 0; i < nents; i++) {
        Ent *e = &ents[i];
        if (is_mon(e->type)) { update_mon(e, dt); continue; }
        switch (e->type) {
        case ET_FIREBALL: case ET_CACOBALL: case ET_HOMING: case ET_CROCKET: case ET_ROCKET: case ET_PLASMA:
            update_projectile(e, dt);
            break;
        case ET_PUFF: e->t += dt; if (e->t > 0.3f) e->type = ET_NONE; break;
        case ET_BLOOD: e->t += dt; e->z -= dt * 0.6f; if (e->t > 0.35f) e->type = ET_NONE; break;
        case ET_BURST: case ET_PLASPOP: e->t += dt; if (e->t > 0.35f) e->type = ET_NONE; break;
        case ET_EXPLO: e->t += dt; if (e->t > 0.5f) e->type = ET_NONE; break;
        case ET_SMOKE: e->t += dt; e->z += dt * 0.25f; if (e->t > 0.5f) e->type = ET_NONE; break;
        case ET_SPARK: e->t += dt; if (e->t > 0.15f) e->type = ET_NONE; break;
        default: break;
        }
    }
    for (int i = 0; i < nents; i++) {   /* keep live monsters from stacking */
        Ent *a = &ents[i];
        if (!is_mon(a->type) || a->state >= ST_DYING) continue;
        for (int j = i + 1; j < nents; j++) {
            Ent *b = &ents[j];
            if (!is_mon(b->type) || b->state >= ST_DYING) continue;
            float lim = mon_info(a)->radius + mon_info(b)->radius;
            float dx = b->x - a->x, dy = b->y - a->y, d2 = dx * dx + dy * dy;
            if (d2 < lim * lim && d2 > 1e-6f) {
                float d = sqrtf(d2), push = (lim - d) * 0.5f;
                dx /= d; dy /= d;
                if (box_free(a->x - dx * push, a->y - dy * push, mon_info(a)->radius)) { a->x -= dx * push; a->y -= dy * push; }
                if (box_free(b->x + dx * push, b->y + dy * push, mon_info(b)->radius)) { b->x += dx * push; b->y += dy * push; }
            }
        }
    }
}

/* ======================================================================
 * Display modes and buffers
 *
 * Every character cell holds DMX x DMY sub-pixels drawn with one Unicode
 * block glyph and two colours. The world is rendered at ssaa x that
 * resolution and box-filtered down, which kills jaggies and texture shimmer.
 * ====================================================================== */

enum { DM_HALF, DM_QUAD, DM_SEXT, DM_OCT, DM_COUNT };
static const int DMX[DM_COUNT] = {1, 2, 2, 2}, DMY[DM_COUNT] = {2, 2, 3, 4};
static const char *const DM_NAME[DM_COUNT] = {"half-blocks 1x2", "quadrants 2x2", "sextants 2x3", "octants 2x4"};
static const char *const DM_SHORT[DM_COUNT] = {"1x2", "2x2", "2x3", "2x4"};
static int dmode = DM_HALF, ssaa = 2, need_realloc = 1, auto_ssaa = 1;
static float cell_asp = 2.0f;                   /* character cell height / width */
static int cols, rows, gcols, grows;            /* terminal; game area in cells */
static int SW, SH, W, H;                        /* sub-pixel grid; render buffer */
static uint32_t *fb, *sub;
static float *zbuf, *col_ang;
static uint16_t *prev_g;
static uint32_t *prev_fg, *prev_bg;
static int full_redraw = 1;
static float plane_len = 0.8f, Sh = 100, Sv = 100, pasp = 1;

static int alloc_buffers(void) {
    gcols = cols; grows = rows - 1;
    if (gcols < 1) gcols = 1;
    if (grows < 1) grows = 1;
    SW = gcols * DMX[dmode]; SH = grows * DMY[dmode];
    W = SW * ssaa; H = SH * ssaa;
    free(fb); free(sub); free(zbuf); free(col_ang); free(prev_g); free(prev_fg); free(prev_bg);
    size_t cells = (size_t)gcols * (size_t)grows;
    fb = malloc((size_t)W * (size_t)H * 4);
    sub = malloc((size_t)SW * (size_t)SH * 4);
    zbuf = malloc((size_t)W * sizeof(float));
    col_ang = malloc((size_t)W * sizeof(float));
    prev_g = malloc(cells * 2);
    prev_fg = malloc(cells * 4);
    prev_bg = malloc(cells * 4);
    if (!fb || !sub || !zbuf || !col_ang || !prev_g || !prev_fg || !prev_bg) return -1;
    pasp = cell_asp * (float)DMX[dmode] / (float)DMY[dmode];   /* render pixel height/width */
    plane_len = clampf((float)gcols / (2.0f * (float)grows * cell_asp), 0.6f, 1.0f);
    Sh = (float)W / (2.0f * plane_len);
    Sv = Sh / pasp;
    for (int x = 0; x < W; x++) col_ang[x] = atanf((2.0f * ((float)x + 0.5f) / (float)W - 1.0f) * plane_len);
    full_redraw = 1;
    return 0;
}

/* ======================================================================
 * Rendering
 * ====================================================================== */

static inline uint32_t shade(uint32_t c, int f) {
    uint32_t a = cscale(c, f);
    if (!fogcol) return a;
    int g = 256 - (f > 256 ? 256 : f);
    uint32_t b = cscale(fogcol, g);
    uint32_t r = ((a >> 16) & 255) + ((b >> 16) & 255), gg = ((a >> 8) & 255) + ((b >> 8) & 255), bb = (a & 255) + (b & 255);
    return RGB(r > 255 ? 255 : r, gg > 255 ? 255 : gg, bb > 255 ? 255 : bb);
}
static inline int fog256(float d, float boost) {
    float dk = d * fogk;
    float f = 1.0f / (1.0f + 0.09f * dk + 0.028f * dk * dk);
    f += boost / (1.0f + 0.25f * d * d);
    if (f > 1.15f) f = 1.15f;
    if (f < 0.035f) f = 0.035f;
    return (int)(f * 256);
}

typedef struct { float w, h; } Dim;
static Dim ent_dim(const Ent *e) {
    if (is_mon(e->type)) { const MonInfo *mi = mon_info(e); return (Dim){mi->w, mi->h}; }
    switch (e->type) {
    case ET_HEALTH: return (Dim){0.42f, 0.42f};
    case ET_AMMO: return e->hp ? (Dim){0.32f, 0.32f} : e->kind == AM_ROCKETS ? (Dim){0.5f, 0.55f} : (Dim){0.42f, 0.42f};
    case ET_WEAPON: return (Dim){0.75f, 0.75f};
    case ET_LAMP: return LV->lava ? (Dim){0.6f, 0.9f} : (Dim){0.55f, 1.0f};
    case ET_FIREBALL: return (Dim){0.34f, 0.34f};
    case ET_CACOBALL: return (Dim){0.42f, 0.42f};
    case ET_HOMING: return (Dim){0.32f, 0.32f};
    case ET_CROCKET: return (Dim){0.38f, 0.38f};
    case ET_ROCKET: return (Dim){0.3f, 0.3f};
    case ET_PLASMA: return (Dim){0.28f, 0.28f};
    case ET_PUFF: return (Dim){0.28f, 0.28f};
    case ET_BLOOD: return (Dim){0.3f, 0.3f};
    case ET_BURST: return (Dim){0.75f, 0.75f};
    case ET_EXPLO: return (Dim){1.6f, 1.6f};
    case ET_SMOKE: return (Dim){0.32f, 0.32f};
    case ET_SPARK: return (Dim){0.35f, 0.35f};
    case ET_PLASPOP: return (Dim){0.5f, 0.5f};
    }
    return (Dim){0, 0};
}
static int ent_sprite(const Ent *e) {
    if (is_mon(e->type)) {
        int b = mon_info(e)->spr;
        if (e->state == ST_DEAD) return b + F_DEAD;
        if (e->state == ST_DYING) return e->t < (e->type == ET_CYBER ? 1.3f : 0.22f) ? b + F_DIE : b + F_DEAD;
        if (e->state == ST_PAIN) return b + F_PAIN;
        if (e->type == ET_ZOMBIE || e->type == ET_SERGEANT || e->type == ET_CYBER) {
            if (e->ft > 0) return b + F_ATK;
            if (e->state == ST_ATTACK) return b + F_W1;
        }
        if (e->state == ST_ATTACK || e->state == ST_CHARGE) return b + F_ATK;
        if (e->state == ST_CHASE || mon_info(e)->fly > 0) return ((int)(e->anim * 5 + (mon_info(e)->fly > 0 ? world_clock * 3 : 0))) & 1 ? b + F_W2 : b + F_W1;
        return b + F_W1;
    }
    int flick = ((int)(e->t * 12)) & 1;
    switch (e->type) {
    case ET_HEALTH: return SP_HEALTH;
    case ET_AMMO: return e->kind == AM_BULLETS ? SP_CLIP : e->kind == AM_ROCKETS ? SP_ROCKETBOX : e->kind == AM_CELLS ? SP_CELL : SP_AMMO;
    case ET_WEAPON: return e->kind == WP_CHAINGUN ? SP_W_CHAIN : e->kind == WP_ROCKET ? SP_W_ROCKET : SP_W_PLASMA;
    case ET_LAMP: return LV->lava ? (((int)(world_clock * 8 + e->seed * 3)) & 1 ? SP_TORCH2 : SP_TORCH1) : SP_LAMP;
    case ET_FIREBALL: return flick ? SP_FIRE2 : SP_FIRE1;
    case ET_CACOBALL: return flick ? SP_CBALL2 : SP_CBALL1;
    case ET_HOMING: case ET_CROCKET: case ET_ROCKET: return flick ? SP_ROCKET2 : SP_ROCKET1;
    case ET_PLASMA: return flick ? SP_PLASMA2 : SP_PLASMA1;
    case ET_PUFF: return e->t < 0.12f ? SP_PUFF1 : SP_PUFF2;
    case ET_BLOOD: return e->t < 0.15f ? SP_BLOOD1 : SP_BLOOD2;
    case ET_BURST: return e->t < 0.15f ? SP_BURST1 : SP_BURST2;
    case ET_EXPLO: return e->t < 0.12f ? SP_EXPLO1 : e->t < 0.28f ? SP_EXPLO2 : SP_EXPLO3;
    case ET_SMOKE: return SP_SMOKE;
    case ET_SPARK: return SP_SPARK;
    case ET_PLASPOP: return SP_PLASPOP;
    }
    return -1;
}

static void render_world(void) {
    float dx = cosf(P.a), dy = sinf(P.a), rx = -dy, ry = dx;
    float plane = plane_len;
    float hor = (float)H * 0.5f + shake * (float)H * 0.03f * sinf(world_clock * 57.0f), camz = P.camz;
    float boost = P.flash * 0.7f + boom * 0.9f;
    int out_floor = LV->sky == 2 ? T_HELLFLOOR : T_DIRT;
    int haz_tex = LV->lava ? T_LAVA : T_SLIME;
    int anim = (int)(world_clock * 9.0f);
    static int skyu_cap = 0;
    static int *skyu = NULL;
    if (skyu_cap < W) { free(skyu); skyu = malloc((size_t)W * sizeof(int)); skyu_cap = W; }
    const float sky_scale = (float)(SKY_W * 2) / 6.2831853f;
    for (int x = 0; x < W; x++) skyu[x] = ((int)floorf((P.a + col_ang[x]) * sky_scale)) & (SKY_W - 1);

    /* floor and ceiling, with per-tile floor types and open sky */
    float r0x = dx - rx * plane, r0y = dy - ry * plane, r1x = dx + rx * plane, r1y = dy + ry * plane;
    for (int y = 0; y < H; y++) {
        float yc = (float)y + 0.5f - hor;
        uint32_t *row = fb + (size_t)y * (size_t)W;
        if (fabsf(yc) < 0.01f) { memset(row, 0, (size_t)W * 4); continue; }
        int is_floor = yc > 0;
        float d = is_floor ? camz * Sv / yc : (1 - camz) * Sv / -yc;
        int f = fog256(d, boost), fh = f < 150 ? 150 : f;
        const uint32_t *T = is_floor ? tex[LV->floor_tex] : tex[LV->ceil_tex];
        const uint32_t *TO = tex[out_floor], *TH = tex[haz_tex];
        int skyv = (int)((float)y / hor * SKY_H);
        if (skyv >= SKY_H) skyv = SKY_H - 1;
        const uint32_t *skyrow = skytex + (size_t)skyv * SKY_W;
        float stx = d * (r1x - r0x) / (float)W, sty = d * (r1y - r0y) / (float)W;
        float fx = P.x + d * r0x + stx * 0.5f, fy = P.y + d * r0y + sty * 0.5f;
        for (int x = 0; x < W; x++, fx += stx, fy += sty) {
            int cx = (int)fx, cy = (int)fy;
            if (fx < 0) cx--;
            if (fy < 0) cy--;
            int fl = floor_at(cx, cy);
            int tx = (int)(fx * TS) & TM, ty = (int)(fy * TS) & TM;
            if (is_floor) {
                if (fl & FL_HAZARD) row[x] = shade(TH[ty * TS + ((tx + anim) & TM)], fh);
                else row[x] = shade((fl & FL_SKY ? TO : T)[ty * TS + tx], f);
            } else {
                if (fl & FL_SKY) row[x] = skyrow[skyu[x]];
                else row[x] = shade(T[ty * TS + tx], f);
            }
        }
    }

    /* walls */
    for (int x = 0; x < W; x++) {
        float cam = 2.0f * ((float)x + 0.5f) / (float)W - 1.0f;
        float rdx = dx + rx * plane * cam, rdy = dy + ry * plane * cam;
        Hit h = cast_ray(P.x, P.y, rdx, rdy, 80);
        float perp = h.dist < 0.02f ? 0.02f : h.dist;
        zbuf[x] = perp;
        if (!h.tile) continue;
        int texx = (int)(h.wallx * TS);
        if (texx > TM) texx = TM;
        if (h.side == 0 && rdx > 0) texx = TM - texx;
        if (h.side == 1 && rdy < 0) texx = TM - texx;
        float top = hor + (camz - 1) * Sv / perp, bot = hor + camz * Sv / perp;
        int y0 = maxi(0, (int)ceilf(top - 0.5f)), y1 = mini(H, (int)ceilf(bot - 0.5f));
        int f = fog256(perp, boost);
        if (h.side) f = f * 200 >> 8;
        const uint32_t *T = tex[h.tile];
        float step = (float)TS / (bot - top), tp = ((float)y0 + 0.5f - top) * step;
        for (int y = y0; y < y1; y++) {
            int ty = (int)tp;
            if (ty > TM) ty = TM;
            fb[(size_t)y * (size_t)W + (size_t)x] = shade(T[ty * TS + texx], f);
            tp += step;
        }
    }

    /* sprites, far to near */
    static int order[MAXE];
    static float depth[MAXE];
    int n = 0;
    for (int i = 0; i < nents; i++) {
        Ent *e = &ents[i];
        if (e->type == ET_NONE) continue;
        float ex = e->x - P.x, ey = e->y - P.y;
        float ty = ex * dx + ey * dy;
        if (ty < 0.12f) continue;
        depth[i] = ty;
        int j = n++;
        while (j > 0 && depth[order[j - 1]] < ty) { order[j] = order[j - 1]; j--; }
        order[j] = i;
    }
    for (int k = 0; k < n; k++) {
        Ent *e = &ents[order[k]];
        float ex = e->x - P.x, ey = e->y - P.y;
        float ty = depth[order[k]], tx = (ex * rx + ey * ry) / plane;
        Dim dm = ent_dim(e);
        int sid = ent_sprite(e);
        if (sid < 0) continue;
        const uint32_t *sp = spr[sid];
        float scx = (float)W * 0.5f * (1 + tx / ty);
        float pw = dm.w * Sh / ty, ph = dm.h * Sv / ty;
        float bottom = hor + (camz - e->z) * Sv / ty, top = bottom - ph, left = scx - pw * 0.5f;
        int x0 = maxi(0, (int)ceilf(left - 0.5f)), x1 = mini(W, (int)ceilf(left + pw - 0.5f));
        int y0 = maxi(0, (int)ceilf(top - 0.5f)), y1 = mini(H, (int)ceilf(bottom - 0.5f));
        int f = fog256(ty, boost);
        float du = SS / pw, dv = SS / ph;
        for (int x = x0; x < x1; x++) {
            if (ty >= zbuf[x]) continue;
            int u = (int)(((float)x + 0.5f - left) * du);
            if (u < 0) u = 0;
            if (u >= SS) u = SS - 1;
            for (int y = y0; y < y1; y++) {
                int v = (int)(((float)y + 0.5f - top) * dv);
                if (v < 0) v = 0;
                if (v >= SS) v = SS - 1;
                uint32_t p = sp[v * SS + u];
                uint32_t a = p >> 24;
                if (!a) continue;
                fb[(size_t)y * (size_t)W + (size_t)x] = a == 2 ? (p & 0xFFFFFF) : shade(p, f);
            }
        }
    }

    /* weapon (drawn at full render resolution so it gets anti-aliased too) */
    if (game_state == GS_PLAY) {
        float scv = (float)H * 0.5f / WPN_H, sch = scv * pasp;
        if (WPN_W * sch > (float)W * 0.42f) { float k = (float)W * 0.42f / (WPN_W * sch); sch *= k; scv *= k; }
        float spd = clampf(sqrtf(P.vx * P.vx + P.vy * P.vy) / 3.3f, 0, 1.5f);
        float bobx = sinf(P.bob) * (float)W * 0.018f * spd;
        float boby = fabsf(cosf(P.bob)) * (float)H * 0.035f * spd;
        float kick = P.recoil > 0 ? sinf(P.recoil * 3.14159f) * (float)H * 0.07f : 0;
        float wx0 = (float)W * 0.5f - WPN_W * 0.5f * sch + bobx;
        float wy0 = (float)H - WPN_H * scv + boby + kick + (float)H * 0.03f + P.switch_t * (float)H * 0.6f;
        int frame = P.flash > 0.45f ? 1 : 0;
        if (!frame && P.weapon == WP_CHAINGUN && ((int)P.spin & 1)) frame = 2;
        if (!frame && P.weapon == WP_PLASMA && ((int)(world_clock * 6) & 1)) frame = 2;
        const uint32_t *wp = wpn[P.weapon][frame];
        int light = 205 + (int)(P.flash * 90);
        int xs = maxi(0, (int)wx0), xe = mini(W, (int)(wx0 + WPN_W * sch) + 1);
        int ys = maxi(0, (int)wy0);
        for (int y = ys; y < H; y++) {
            int v = (int)(((float)y + 0.5f - wy0) / scv);
            if (v < 0 || v >= WPN_H) continue;
            for (int x = xs; x < xe; x++) {
                int u = (int)(((float)x + 0.5f - wx0) / sch);
                if (u < 0 || u >= WPN_W) continue;
                uint32_t p = wp[v * WPN_W + u], a = p >> 24;
                if (!a) continue;
                fb[(size_t)y * (size_t)W + (size_t)x] = a == 2 ? (p & 0xFFFFFF) : cscale(p, light);
            }
        }
    }
}

/* box-filter the supersampled render buffer down to the sub-pixel grid */
static void downsample(void) {
    if (ssaa == 1) { memcpy(sub, fb, (size_t)SW * (size_t)SH * 4); return; }
    int s = ssaa, n = s * s;
    for (int y = 0; y < SH; y++) {
        uint32_t *out = sub + (size_t)y * (size_t)SW;
        for (int x = 0; x < SW; x++) {
            uint32_t r = 0, g = 0, b = 0;
            for (int j = 0; j < s; j++) {
                const uint32_t *p = fb + (size_t)(y * s + j) * (size_t)W + (size_t)(x * s);
                for (int i = 0; i < s; i++) {
                    uint32_t c = p[i];
                    r += (c >> 16) & 255; g += (c >> 8) & 255; b += c & 255;
                }
            }
            out[x] = RGB(r / (uint32_t)n, g / (uint32_t)n, b / (uint32_t)n);
        }
    }
}

static void sblend(int x, int y, uint32_t c, float t) {
    if (x < 0 || y < 0 || x >= SW || y >= SH) return;
    uint32_t *p = &sub[(size_t)y * (size_t)SW + (size_t)x];
    *p = cmix(*p, c, t);
}

/* HUD bits drawn on the sub-pixel grid so they stay crisp */
static void render_hud(void) {
    float ky_per_x = (float)DMY[dmode] / (cell_asp * (float)DMX[dmode]);   /* sub-pixels tall per sub-pixel wide, physically square */
    if (game_state == GS_PLAY) {
        int cx = SW / 2, cy = SH / 2;
        float s = (float)DMX[dmode];
        for (float i = 1.6f * s; i <= 2.8f * s; i += 1) {
            sblend(cx + (int)i, cy, RGB(120, 255, 120), 0.75f);
            sblend(cx - (int)i, cy, RGB(120, 255, 120), 0.75f);
        }
        for (float i = 1.6f * s * ky_per_x; i <= 2.8f * s * ky_per_x; i += 1) {
            sblend(cx, cy + (int)i, RGB(120, 255, 120), 0.75f);
            sblend(cx, cy - (int)i, RGB(120, 255, 120), 0.75f);
        }
    }
    float red = P.hurt * 0.55f, gold = P.bonus * 0.25f;
    if (game_state == GS_DEAD) red = 0.5f;
    if (red > 0.01f || gold > 0.01f) {
        uint32_t tc = red >= gold ? RGB(200, 0, 0) : RGB(255, 220, 90);
        float tt = red >= gold ? red : gold;
        for (int i = 0; i < SW * SH; i++) sub[i] = cmix(sub[i], tc, tt);
    }
    if (show_map && game_state != GS_TITLE) {
        int kx = 3 * DMX[dmode];
        int ky;
        for (;;) {
            ky = maxi(1, (int)lroundf((float)kx * ky_per_x));
            if (kx == 1 || (MW * kx <= SW / 2 && MH * ky <= SH - 2)) break;
            kx--;
        }
        int ox = 1, oy = 1;
        for (int my = 0; my < MH; my++)
            for (int mx = 0; mx < MW; mx++) {
                int t = map[my][mx], fl = flr[my][mx];
                uint32_t c = 0;
                switch (t) {
                case T_BRICK: c = RGB(160, 64, 44); break;
                case T_STONE: c = RGB(130, 128, 118); break;
                case T_TECH: c = RGB(80, 100, 145); break;
                case T_WOOD: c = RGB(140, 96, 54); break;
                case T_HELL: c = RGB(120, 40, 25); break;
                case T_MARBLE: c = RGB(60, 120, 85); break;
                case T_DOOR: c = RGB(230, 190, 40); break;
                case T_EXIT: c = RGB(40, 230, 70); break;
                }
                for (int yy = 0; yy < ky; yy++)
                    for (int xx = 0; xx < kx; xx++) {
                        int px = ox + mx * kx + xx, py = oy + my * ky + yy;
                        if (t) sblend(px, py, c, 0.9f);
                        else if (fl & FL_HAZARD) sblend(px, py, LV->lava ? RGB(200, 60, 10) : RGB(40, 160, 40), 0.6f);
                        else sblend(px, py, RGB(0, 0, 0), 0.6f);
                    }
            }
        for (int i = 0; i < nents; i++) {
            Ent *e = &ents[i];
            uint32_t c;
            if (is_mon(e->type) && e->state < ST_DYING) c = RGB(255, 40, 40);
            else if (e->type == ET_HEALTH) c = RGB(255, 255, 255);
            else if (e->type == ET_AMMO) c = RGB(255, 220, 60);
            else continue;
            sblend(ox + (int)(e->x * (float)kx), oy + (int)(e->y * (float)ky), c, 1);
        }
        int ppx = ox + (int)(P.x * (float)kx), ppy = oy + (int)(P.y * (float)ky);
        for (int i = 1; i <= kx + 2; i++)
            sblend(ppx + (int)lroundf(cosf(P.a) * (float)i), ppy + (int)lroundf(sinf(P.a) * (float)i * ky_per_x), RGB(120, 255, 120), 0.8f);
        sblend(ppx, ppy, RGB(255, 255, 80), 1);
    }
}

/* ======================================================================
 * Encoding cells and presenting them to the terminal
 * ====================================================================== */

/* best two colours for a cell's sub-pixels (a tiny 2-means), plus which
   sub-pixels take the foreground colour */
static void fit2(const uint32_t *px, int n, int *mask, uint32_t *bg, uint32_t *fg) {
    int lo = 0, hi = 0, lum[8];
    for (int k = 0; k < n; k++) {
        uint32_t c = px[k];
        lum[k] = (int)((c >> 16) & 255) * 2 + (int)((c >> 8) & 255) * 5 + (int)(c & 255);
        if (lum[k] < lum[lo]) lo = k;
        if (lum[k] > lum[hi]) hi = k;
    }
    if (lum[hi] - lum[lo] < 40) {
        uint32_t r = 0, g = 0, b = 0;
        for (int k = 0; k < n; k++) { r += (px[k] >> 16) & 255; g += (px[k] >> 8) & 255; b += px[k] & 255; }
        *bg = *fg = RGB(r / (uint32_t)n, g / (uint32_t)n, b / (uint32_t)n);
        *mask = 0;
        return;
    }
    int m0[3] = {(int)(px[lo] >> 16) & 255, (int)(px[lo] >> 8) & 255, (int)px[lo] & 255};
    int m1[3] = {(int)(px[hi] >> 16) & 255, (int)(px[hi] >> 8) & 255, (int)px[hi] & 255};
    int m = 0;
    for (int it = 0; it < 3; it++) {
        int s0[3] = {0, 0, 0}, s1[3] = {0, 0, 0}, n0 = 0, n1 = 0, nm = 0;
        for (int k = 0; k < n; k++) {
            int c[3] = {(int)(px[k] >> 16) & 255, (int)(px[k] >> 8) & 255, (int)px[k] & 255};
            int d0 = 0, d1 = 0;
            for (int j = 0; j < 3; j++) {
                d0 += (c[j] - m0[j]) * (c[j] - m0[j]);
                d1 += (c[j] - m1[j]) * (c[j] - m1[j]);
            }
            if (d1 < d0) { nm |= 1 << k; n1++; for (int j = 0; j < 3; j++) s1[j] += c[j]; }
            else { n0++; for (int j = 0; j < 3; j++) s0[j] += c[j]; }
        }
        m = nm;
        if (!n0 || !n1) break;
        for (int j = 0; j < 3; j++) { m0[j] = s0[j] / n0; m1[j] = s1[j] / n1; }
    }
    *mask = m;
    *bg = RGB(m0[0], m0[1], m0[2]);
    *fg = RGB(m1[0], m1[1], m1[2]);
}

static inline uint32_t qcol(uint32_t c) {
    if (truecolor) return c & 0xF8F8F8;
    uint32_t r = (c >> 19) & 31, g = (c >> 11) & 31, b = (c >> 3) & 31;
    return 0x1000000u | lut256[(r << 10) | (g << 5) | b];
}

/* glyph id: 0 = blank (background only), otherwise 1 + mask */
static void encode_cell(int r, int c, int *gid, uint32_t *fg, uint32_t *bg) {
    int dx = DMX[dmode], dy = DMY[dmode], n = dx * dy;
    uint32_t px[8];
    for (int j = 0; j < dy; j++)
        for (int i = 0; i < dx; i++) px[j * dx + i] = sub[(size_t)(r * dy + j) * (size_t)SW + (size_t)(c * dx + i)];
    if (dmode == DM_HALF) {
        *fg = qcol(px[0]); *bg = qcol(px[1]);
        *gid = *fg == *bg ? 0 : 2;   /* mask 1 = top pixel = upper half block */
        if (!*gid) *fg = 0;
        return;
    }
    int mask;
    uint32_t b, f;
    fit2(px, n, &mask, &b, &f);
    *bg = qcol(b); *fg = qcol(f);
    int full = (1 << n) - 1;
    if (mask == full) { *bg = *fg; mask = 0; }
    if (mask == 0 || *fg == *bg) { *gid = 0; *fg = 0; return; }
    *gid = 1 + mask;
}
static const char *glyph_str(int gid) {
    int m = gid - 1;
    switch (dmode) {
    case DM_HALF: return "\xE2\x96\x80";
    case DM_QUAD: return G_QUAD[m];
    case DM_SEXT: return G_SEXT[m];
    default: return G_OCT[m];
    }
}

static int last_truecolor = -1;
static int ov_r0, ov_r1, ov_c0, ov_c1;   /* overlay rect in cells (0-based, exclusive) */

static void emit_color(int bg, uint32_t q) {
    if (q & 0x1000000u) {
        ob_str(bg ? "\x1b[48;5;" : "\x1b[38;5;");
        ob_dec((int)(q & 255));
    } else {
        ob_str(bg ? "\x1b[48;2;" : "\x1b[38;2;");
        ob_dec((int)((q >> 16) & 255)); ob_put(";", 1);
        ob_dec((int)((q >> 8) & 255)); ob_put(";", 1);
        ob_dec((int)(q & 255));
    }
    ob_put("m", 1);
}

static int st_vis;
static void st_txt(const char *s, int color) {
    if (color >= 0) { ob_str("\x1b[38;5;"); ob_int(color); ob_put("m", 1); }
    for (; *s && st_vis < cols; s++, st_vis++) ob_put(s, 1);
}
static void st_num(int v, int color) {
    char b[16], s[18];
    int n = 0, k = 0, neg = v < 0;
    if (neg) v = -v;
    do { b[n++] = (char)('0' + v % 10); v /= 10; } while (v);
    if (neg) s[k++] = '-';
    while (n) s[k++] = b[--n];
    s[k] = 0;
    st_txt(s, color);
}
static void fmt_time(char *out, float secs) {
    int s = (int)secs, mm = s / 60, ss = s % 60, k = 0;
    if (mm >= 10) out[k++] = (char)('0' + (mm / 10) % 10);
    out[k++] = (char)('0' + mm % 10); out[k++] = ':';
    out[k++] = (char)('0' + ss / 10); out[k++] = (char)('0' + ss % 10);
    out[k] = 0;
}
typedef struct { const char *text; int color; } OvLine;
static size_t last_frame_bytes = 0;

static void present(void) {
    ob_len = 0;
    ob_str("\x1b[?2026h");
    if (truecolor != last_truecolor) { full_redraw = 1; last_truecolor = truecolor; }
    if (full_redraw) ob_str("\x1b[0m\x1b[2J");

    /* work out the overlay box first so we can skip the cells under it */
    OvLine lines[24];
    int nl = 0;
    char l1[96] = "", l2[96] = "", l3[96] = "";
    if (game_state == GS_TITLE) {
        lines[nl++] = (OvLine){"D  O  O  M  -  I  S  H", 196};
        lines[nl++] = (OvLine){"a tiny shooter in pure C, rendered in your terminal", 244};
        lines[nl++] = (OvLine){"", 0};
        lines[nl++] = (OvLine){"UP/DOWN or W/S ...... move", 252};
        lines[nl++] = (OvLine){"LEFT/RIGHT .......... turn", 252};
        lines[nl++] = (OvLine){"A/D or , . .......... strafe", 252};
        lines[nl++] = (OvLine){"SHIFT (held) ........ run", 252};
        lines[nl++] = (OvLine){"SPACE or F .......... fire", 252};
        lines[nl++] = (OvLine){"1-5 or TAB .......... switch weapon", 252};
        lines[nl++] = (OvLine){"E ................... open door / exit", 252};
        lines[nl++] = (OvLine){"M map   V display mode   C colors   Q quit", 252};
        lines[nl++] = (OvLine){"", 0};
        if (hid_active) lines[nl++] = (OvLine){"keyboard: direct (Input Monitoring on) - hold any keys you like", 77};
        else if (kitty_keys) lines[nl++] = (OvLine){"keyboard: kitty protocol - hold any keys you like", 77};
        else if (hid_status == 2 || hid_status == 3) {
            lines[nl++] = (OvLine){"keyboard: terminal only - one held key at a time", 214};
            lines[nl++] = (OvLine){hid_why, 203};
        }
        cat(l1, sizeof l1, "");
        cat_int(l1, sizeof l1, NUM_LEVELS);
        cat(l1, sizeof l1, " levels - starting at level ");
        cat_int(l1, sizeof l1, start_level + 1);
        lines[nl++] = (OvLine){l1, 244};
        lines[nl++] = (OvLine){"", 0};
        lines[nl++] = (OvLine){((int)(title_t * 2)) & 1 ? "> press SPACE to start <" : "  press SPACE to start  ", 226};
    } else if (game_state == GS_DEAD) {
        lines[nl++] = (OvLine){"Y O U   D I E D", 196};
        lines[nl++] = (OvLine){"", 0};
        lines[nl++] = (OvLine){"R restart level     Q quit", 252};
    } else if (game_state == GS_INTER || game_state == GS_WIN) {
        char tb[16];
        cat(l1, sizeof l1, LV->name);
        cat(l1, sizeof l1, "  -  COMPLETE");
        cat(l2, sizeof l2, "kills ");
        cat_int(l2, sizeof l2, P.kills); cat(l2, sizeof l2, "/"); cat_int(l2, sizeof l2, total_mon);
        cat(l2, sizeof l2, "     time ");
        fmt_time(tb, play_time); cat(l2, sizeof l2, tb);
        if (game_state == GS_WIN) {
            lines[nl++] = (OvLine){"Y O U   W I N", 46};
            lines[nl++] = (OvLine){"", 0};
            lines[nl++] = (OvLine){l1, 252};
            lines[nl++] = (OvLine){l2, 252};
            cat(l3, sizeof l3, "whole game: kills ");
            cat_int(l3, sizeof l3, g_kills); cat(l3, sizeof l3, "/"); cat_int(l3, sizeof l3, g_total);
            cat(l3, sizeof l3, "   time ");
            fmt_time(tb, g_time); cat(l3, sizeof l3, tb);
            lines[nl++] = (OvLine){l3, 214};
            lines[nl++] = (OvLine){"", 0};
            lines[nl++] = (OvLine){"R play again from level 1     Q quit", 252};
        } else {
            lines[nl++] = (OvLine){l1, 46};
            lines[nl++] = (OvLine){"", 0};
            lines[nl++] = (OvLine){l2, 252};
            lines[nl++] = (OvLine){P.kills == total_mon ? "100% KILLS - RIP AND TEAR" : "some monsters still lurk...", 214};
            lines[nl++] = (OvLine){"", 0};
            cat(l3, sizeof l3, "next: ");
            cat(l3, sizeof l3, LEVELS[level_idx + 1].name);
            lines[nl++] = (OvLine){l3, 250};
            lines[nl++] = (OvLine){"press SPACE to continue", 226};
        }
    }
    ov_r0 = ov_r1 = ov_c0 = ov_c1 = 0;
    int bw = 0, bh = 0;
    if (nl) {
        for (int i = 0; i < nl; i++) bw = maxi(bw, (int)strlen(lines[i].text));
        bw = mini(bw + 6, cols);
        bh = nl + 2;
        ov_r0 = maxi(0, (grows - bh) / 2); ov_c0 = maxi(0, (cols - bw) / 2);
        ov_r1 = mini(grows, ov_r0 + bh); ov_c1 = ov_c0 + bw;
    }

    uint32_t cf = 0xFFFFFFFFu, cb = 0xFFFFFFFFu;
    int crow = -1, ccol = -1;
    for (int r = 0; r < grows; r++) {
        for (int c = 0; c < gcols; c++) {
            size_t idx = (size_t)r * (size_t)gcols + (size_t)c;
            if (r >= ov_r0 && r < ov_r1 && c >= ov_c0 && c < ov_c1) { prev_g[idx] = 0xFFFF; continue; }
            int gid;
            uint32_t fq, bq;
            encode_cell(r, c, &gid, &fq, &bq);
            if (!full_redraw && prev_g[idx] == gid && prev_fg[idx] == fq && prev_bg[idx] == bq) continue;
            prev_g[idx] = (uint16_t)gid; prev_fg[idx] = fq; prev_bg[idx] = bq;
            if (crow != r || ccol > c) { ob_cup(r + 1, c + 1); crow = r; }
            else if (ccol < c) {   /* short hop forward on the same row */
                ob_str("\x1b["); ob_int(c - ccol); ob_put("C", 1);
            }
            if (bq != cb) { emit_color(1, bq); cb = bq; }
            if (gid) {
                if (fq != cf) { emit_color(0, fq); cf = fq; }
                ob_str(glyph_str(gid));
            } else ob_put(" ", 1);
            ccol = c + 1;
        }
    }
    full_redraw = 0;

    /* status bar */
    ob_cup(rows, 1);
    ob_str("\x1b[0m\x1b[48;5;235m");
    st_vis = 0;
    int hc = P.hp > 60 ? 46 : P.hp > 30 ? 226 : 196;
    st_txt(" L", 244); st_num(level_idx + 1, 244); st_txt(" ", -1);
    st_txt(LV->name, 250);
    st_txt("  HEALTH ", 250); st_num(P.hp, hc); st_txt("%", hc);
    st_txt("  ", -1);
    for (int w = 0; w < WP_COUNT; w++) {
        st_num(w + 1, w == P.weapon ? 226 : P.has[w] ? 250 : 237);
        if (w < WP_COUNT - 1) st_txt(" ", -1);
    }
    {
        int am = WEAP[P.weapon].ammo, n = P.ammo[am];
        st_txt("  ", -1); st_txt(WEAP[P.weapon].ammo_name, 250); st_txt(" ", -1);
        st_num(n, n > AMMO_BOX[am] / 2 ? 214 : 196);
    }
    st_txt("  KILLS ", 250); st_num(P.kills, 203); st_txt("/", 244); st_num(total_mon, 203);
    {
        char tb[16];
        fmt_time(tb, play_time);
        st_txt("  ", -1); st_txt(tb, 255);
    }
    if (msg_t > 0 && game_state != GS_TITLE) { st_txt("   ", -1); st_txt(msg, 229); }
    char right[96] = " ";
    cat(right, sizeof right, hid_active ? "kbd:direct " : kitty_keys ? "kbd:kitty " : "kbd:legacy ");
    cat(right, sizeof right, DM_SHORT[dmode]);
    cat(right, sizeof right, "x");
    cat_int(right, sizeof right, ssaa);
    cat(right, sizeof right, truecolor ? " 24bit " : " 256c ");
    cat_int(right, sizeof right, (int)(fps + 0.5f));
    cat(right, sizeof right, "fps ");
    int rl = (int)strlen(right);
    if (st_vis + rl < cols) {
        while (st_vis < cols - rl) { ob_put(" ", 1); st_vis++; }
        st_txt(right, 240);
    }
    while (st_vis < cols) { ob_put(" ", 1); st_vis++; }

    for (int i = 0; i < bh && ov_r0 + i < grows; i++) {
        ob_cup(ov_r0 + i + 1, ov_c0 + 1);
        ob_str("\x1b[0m\x1b[48;5;232m");
        const char *t = (i >= 1 && i <= nl) ? lines[i - 1].text : "";
        int col = (i >= 1 && i <= nl) ? lines[i - 1].color : 0;
        int tl = (int)strlen(t);
        if (tl > bw) tl = bw;
        int pad = (bw - tl) / 2, vis = 0;
        for (; vis < pad; vis++) ob_put(" ", 1);
        if (tl) { ob_str("\x1b[1;38;5;"); ob_int(col); ob_put("m", 1); ob_put(t, (size_t)tl); vis += tl; ob_str("\x1b[22m"); }
        for (; vis < bw; vis++) ob_put(" ", 1);
    }
    ob_str("\x1b[0m\x1b[?2026l");
    last_frame_bytes = ob_len;
    if (!force_keys) write_all(ob, ob_len);
}

static void game_update(float dt, double t) {
    world_clock += dt;
    if (k_edge[K_COLOR]) {
        truecolor ^= 1;
        set_msg(truecolor ? "COLOR: 24-BIT TRUECOLOR" : "COLOR: 256 PALETTE");
    }
    if (k_edge[K_VIDEO]) {
        dmode = (dmode + 1) % DM_COUNT;
        need_realloc = 1;
        char m[96] = "DISPLAY: ";
        cat(m, sizeof m, DM_NAME[dmode]);
        if (dmode != DM_HALF) cat(m, sizeof m, " - garbled? press V again");
        set_msg(m);
    }
    if (k_edge[K_MAP]) show_map ^= 1;
    msg_t -= dt;
    P.hurt = fmaxf(0, P.hurt - dt * 1.4f);
    P.bonus = fmaxf(0, P.bonus - dt * 2.5f);
    P.flash = fmaxf(0, P.flash - dt * 9.0f);
    P.recoil = fmaxf(0, P.recoil - dt * 2.6f);
    boom = fmaxf(0, boom - dt * 3.0f);
    shake = fmaxf(0, shake - dt * 3.5f);

    switch (game_state) {
    case GS_TITLE:
        title_t += dt;
        P.a += dt * 0.22f;
        if (k_edge[K_FIRE] || k_edge[K_ENTER] || k_edge[K_USE]) {
            g_kills = g_total = 0; g_time = 0;
            load_level(start_level, 1);
            game_state = GS_PLAY;
        }
        break;
    case GS_PLAY:
        play_time += dt;
        update_player(dt, t);
        update_world(dt);
        break;
    case GS_DEAD:
        P.camz += (0.1f - P.camz) * fminf(1.0f, dt * 4);
        P.vx = P.vy = 0;
        update_world(dt);
        if (k_edge[K_RESTART] || k_edge[K_ENTER]) {
            P.hp = maxi(lvl_start_hp, 50);
            memcpy(P.ammo, lvl_start_ammo, sizeof P.ammo);
            memcpy(P.has, lvl_start_has, sizeof P.has);
            P.ammo[AM_BULLETS] = maxi(P.ammo[AM_BULLETS], 50);
            P.ammo[AM_SHELLS] = maxi(P.ammo[AM_SHELLS], 16);
            P.want = lvl_start_weapon;
            load_level(level_idx, 0);
            game_state = GS_PLAY;
        }
        break;
    case GS_INTER:
        if (k_edge[K_FIRE] || k_edge[K_ENTER] || k_edge[K_USE]) {
            load_level(level_idx + 1, 0);
            game_state = GS_PLAY;
            P.fire_cd = 0.4f;
        }
        break;
    case GS_WIN:
        if (k_edge[K_RESTART] || k_edge[K_ENTER]) {
            g_kills = g_total = 0; g_time = 0;
            load_level(0, 1);
            game_state = GS_PLAY;
        }
        break;
    }
}

/* ======================================================================
 * Headless self-test
 * ====================================================================== */

static void save_ppm(const char *path, const uint32_t *px, int w, int h) {
    int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0) return;
    ob_len = 0;
    ob_str("P6\n"); ob_int(w); ob_str(" "); ob_int(h); ob_str("\n255\n");
    for (int i = 0; i < w * h; i++) {
        char p[3] = {(char)((px[i] >> 16) & 255), (char)((px[i] >> 8) & 255), (char)(px[i] & 255)};
        ob_put(p, 3);
    }
    ssize_t wr = write(fd, ob, ob_len);
    (void)wr;
    close(fd);
}

/* paint what the terminal would show (each cell's 2 colours and glyph mask) */
static void save_cellshot(const char *path) {
    int cw = 8, ch = 16;   /* pretend font cell */
    int iw = gcols * cw, ih = grows * ch;
    uint32_t *img = malloc((size_t)iw * (size_t)ih * 4);
    if (!img) return;
    int dx = DMX[dmode], dy = DMY[dmode];
    int saved_tc = truecolor;
    truecolor = 1;
    for (int r = 0; r < grows; r++)
        for (int c = 0; c < gcols; c++) {
            int gid;
            uint32_t fg, bg;
            encode_cell(r, c, &gid, &fg, &bg);
            int mask = dmode == DM_HALF ? (gid ? 1 : 0) : (gid ? gid - 1 : 0);
            for (int y = 0; y < ch; y++)
                for (int x = 0; x < cw; x++) {
                    int sx = x * dx / cw, sy = y * dy / ch;
                    int bit = (mask >> (sy * dx + sx)) & 1;
                    img[(size_t)(r * ch + y) * (size_t)iw + (size_t)(c * cw + x)] = bit ? fg : bg;
                }
        }
    truecolor = saved_tc;
    save_ppm(path, img, iw, ih);
    free(img);
}

static void path_join(char *out, size_t cap, const char *dir, const char *name) {
    out[0] = 0;
    cat(out, cap, dir); cat(out, cap, "/"); cat(out, cap, name);
}

static int selftest(const char *dir) {
    force_keys = 1;
    cols = 120; rows = 41;
    char path[512], name[64];
    /* every level: render the opening view, then fuzz it */
    for (int L = 0; L < NUM_LEVELS; L++) {
        dmode = DM_HALF; ssaa = 2;
        if (alloc_buffers() < 0) return 1;
        load_level(L, 1);
        game_state = GS_PLAY;
        if (solid_at(P.x, P.y)) { write_str("FAIL: player starts in a wall\n"); return 1; }
        for (int i = 0; i < nents; i++)
            if (ents[i].type != ET_NONE && solid_at(ents[i].x, ents[i].y)) { write_str("FAIL: entity in wall\n"); return 1; }
        for (int i = 0; i < nents; i++)
            if (is_mon(ents[i].type) && !box_free(ents[i].x, ents[i].y, mon_info(&ents[i])->radius)) {
                ob_len = 0; ob_str("WARN: monster wedged at "); ob_int((int)ents[i].x); ob_str(","); ob_int((int)ents[i].y);
                ob_str(" level "); ob_int(L + 1); ob_str("\n"); write_all(ob, ob_len);
            }
        render_world(); downsample(); render_hud();
        name[0] = 0; cat(name, sizeof name, "level"); cat_int(name, sizeof name, L + 1); cat(name, sizeof name, ".ppm");
        path_join(path, sizeof path, dir, name);
        save_ppm(path, sub, SW, SH);
        present();
        int deaths = 0, wins = 0, maxk = 0;
        for (int w = 0; w < WP_COUNT; w++) P.has[w] = 1;
        for (int a2 = 0; a2 < AM_COUNT; a2++) P.ammo[a2] = AMMO_MAX[a2];
        double t = 0;
        for (int step = 0; step < 40000; step++) {
            if (step % 30 == 0)
                for (int k = 0; k < K_COUNT; k++)
                    k_down[k] = (k != K_QUIT && k != K_COLOR && k != K_MAP && k != K_VIDEO) && (rnd() % 4 == 0);
            for (int k = 0; k < K_COUNT; k++) k_edge[k] = k_down[k] && (rnd() % 8 == 0);
            if (game_state != GS_PLAY) {
                if (game_state == GS_DEAD) deaths++; else wins++;
                load_level(L, 1); game_state = GS_PLAY;
                for (int w = 0; w < WP_COUNT; w++) P.has[w] = 1;
                for (int a2 = 0; a2 < AM_COUNT; a2++) P.ammo[a2] = AMMO_MAX[a2];
            }
            game_update(1.0f / 60.0f, t);
            t += 1.0 / 60.0;
            if (step % 2000 == 0) { render_world(); downsample(); render_hud(); present(); }
            if (!(P.x > 0.5f && P.x < (float)MW - 0.5f && P.y > 0.5f && P.y < (float)MH - 0.5f) || P.x != P.x) {
                write_str("FAIL: player escaped map\n"); return 1;
            }
            if (solid_at(P.x, P.y)) { write_str("FAIL: player inside wall\n"); return 1; }
            int dead = 0;
            for (int i = 0; i < nents; i++)
                if (is_mon(ents[i].type) && ents[i].state >= ST_DYING) dead++;
            if (dead != P.kills) { write_str("FAIL: kill count mismatch\n"); return 1; }
            maxk = maxi(maxk, P.kills);
        }
        ob_len = 0;
        ob_str("level "); ob_int(L + 1); ob_str(" ok  monsters="); ob_int(total_mon);
        ob_str(" fuzz deaths="); ob_int(deaths); ob_str(" exits="); ob_int(wins); ob_str(" max kills="); ob_int(maxk); ob_str("\n");
        write_all(ob, ob_len);
    }
    /* display modes on one scene: cell mosaics + bytes per frame */
    for (int m = 0; m < DM_COUNT; m++) {
        dmode = m; ssaa = 2;
        alloc_buffers();
        load_level(2, 1); game_state = GS_PLAY;
        P.x = 9.5f; P.y = 13.0f; P.a = 0.15f;
        render_world(); downsample(); render_hud();
        name[0] = 0; cat(name, sizeof name, "mode"); cat_int(name, sizeof name, m); cat(name, sizeof name, ".ppm");
        path_join(path, sizeof path, dir, name);
        save_cellshot(path);
        full_redraw = 1;
        double t0 = now_s();
        present();
        double t1 = now_s();
        ob_len = 0;
        ob_str("mode "); ob_str(DM_NAME[m]); ob_str(": full frame "); ob_int((int)(last_frame_bytes / 1024)); ob_str(" KB, encode ");
        ob_int((int)((t1 - t0) * 1e6)); ob_str(" us\n");
        write_all(ob, ob_len);
    }
    /* showcase: every weapon, every monster, a rocket mid-bounce and an explosion */
    dmode = DM_HALF; ssaa = 2; cols = 120; rows = 41; alloc_buffers();
    for (int w = 0; w < WP_COUNT; w++) {
        load_level(0, 1); game_state = GS_PLAY;
        P.x = 3.5f; P.y = 3.0f; P.a = 0;
        P.has[w] = 1; P.weapon = P.want = w; P.flash = (w % 2) ? 1.0f : 0.0f;
        render_world(); downsample(); render_hud();
        name[0] = 0; cat(name, sizeof name, "weapon"); cat_int(name, sizeof name, w + 1); cat(name, sizeof name, ".ppm");
        path_join(path, sizeof path, dir, name);
        save_ppm(path, sub, SW, SH);
    }
    for (int row = 0; row < 2; row++) {
        load_level(2, 1); game_state = GS_PLAY;
        nents = 0;
        P.x = 2.6f; P.y = 14.0f; P.a = 0; P.flash = 0;
        int types[8] = {ET_IMP, ET_ZOMBIE, ET_BRUTE, ET_SERGEANT, ET_CACO, ET_SKULL, ET_REVENANT, ET_CYBER};
        for (int k = 0; k < 4; k++) {
            int ty = types[row * 4 + k];
            Ent *e = spawn(ty, ty == ET_CYBER ? 7.5f : 6.0f, 11.6f + (float)k * 1.6f, 0);
            e->hp = mon_info(e)->hp; e->z = mon_info(e)->fly; e->state = ST_CHASE; e->anim = (float)k * 0.1f;
            if (k == 1) { e->state = ST_ATTACK; e->ft = 0.1f; }
        }
        render_world(); downsample(); render_hud();
        name[0] = 0; cat(name, sizeof name, "monsters"); cat_int(name, sizeof name, row + 1); cat(name, sizeof name, ".ppm");
        path_join(path, sizeof path, dir, name);
        save_ppm(path, sub, SW, SH);
    }
    {
        load_level(2, 1); game_state = GS_PLAY; nents = 0;
        P.x = 2.6f; P.y = 14.0f; P.a = 0;
        Ent *r = spawn(ET_ROCKET, 4.2f, 13.6f, 0.4f); r->t = 0.2f;
        spawn(ET_SMOKE, 3.9f, 13.7f, 0.4f); spawn(ET_SMOKE, 3.6f, 13.8f, 0.42f);
        Ent *x = spawn(ET_EXPLO, 7.5f, 15.2f, 0); x->t = 0.18f;
        Ent *p = spawn(ET_PLASMA, 4.6f, 14.5f, 0.42f); (void)p;
        Ent *cb = spawn(ET_CACOBALL, 6.0f, 12.6f, 0.6f); (void)cb;
        boom = 0.6f;
        render_world(); downsample(); render_hud();
        path_join(path, sizeof path, dir, "boom.ppm");
        save_ppm(path, sub, SW, SH);
        boom = 0;
    }
    /* bouncing rocket physics: fire straight at a wall, it must come back */
    {
        load_level(5, 1); game_state = GS_PLAY; nents = 0;
        P.x = 3.5f; P.y = 20.5f; P.a = 3.14159f; P.hp = 1000;
        Ent *r = spawn(ET_ROCKET, 3.0f, 20.5f, 0.4f); r->vx = -10; r->vy = 0.0f;
        float minx = 99, maxx = 0;
        for (int i = 0; i < 40 && r->type == ET_ROCKET; i++) { update_world(1.0f / 60); minx = fminf(minx, r->x); maxx = fmaxf(maxx, r->x); }
        ob_len = 0;
        ob_str("rocket bounce: went to x="); ob_int((int)(minx * 100)); ob_str("/100 then back to x="); ob_int((int)(maxx * 100));
        ob_str("/100, bounces="); ob_int(r->bounces); ob_str(r->type == ET_ROCKET ? " (still flying)\n" : " (exploded)\n");
        write_all(ob, ob_len);
    }
    /* timing of the renderer at a big terminal size */
    cols = 200; rows = 61; dmode = DM_OCT; ssaa = 2; alloc_buffers();
    load_level(2, 1); game_state = GS_PLAY;
    double t0 = now_s();
    for (int i = 0; i < 20; i++) { P.a += 0.05f; render_world(); downsample(); render_hud(); }
    double t1 = now_s();
    ob_len = 0;
    ob_str("render 200x60 cells, octants x2 SSAA ("); ob_int(W); ob_str("x"); ob_int(H); ob_str(" px): ");
    ob_int((int)((t1 - t0) / 20 * 1e6)); ob_str(" us/frame\n");
    write_all(ob, ob_len);
    return 0;
}

/* ======================================================================
 * Sprites: second wave of monsters, items, projectiles and weapons
 * ====================================================================== */

static const uint32_t SKIN = RGB(205, 150, 112);

static void draw_sergeant(Canvas *c, int pose) { /* 0,1 walk 2 fire 3 aim */
    uint32_t skin = RGB(176, 150, 124), armor = RGB(54, 56, 64), pants = RGB(38, 38, 44), boot = RGB(24, 22, 20);
    uint32_t gun = RGB(44, 44, 50), wood = RGB(112, 72, 42);
    float ll = pose == 1 ? 26.4f : 25.6f, rl = pose == 1 ? 25.6f : 26.4f;
    cv_ellipse(c, 13.2f, ll, 2.4f, 5.2f, pants, A_SHADE, 1);
    cv_ellipse(c, 18.8f, rl, 2.4f, 5.2f, pants, A_SHADE, 1);
    cv_ellipse(c, 12.8f, ll + 4.7f, 2.8f, 1.2f, boot, A_SHADE, 0.5f);
    cv_ellipse(c, 19.2f, rl + 4.7f, 2.8f, 1.2f, boot, A_SHADE, 0.5f);
    cv_ellipse(c, 16, 16.5f, 6.0f, 6.4f, armor, A_SHADE, 1);
    cv_rect(c, 12, 14, 20, 15, RGB(90, 92, 100), A_SHADE);
    cv_rect(c, 12, 17, 20, 18, RGB(90, 92, 100), A_SHADE);
    cv_ellipse(c, 10.2f, 12.0f, 2.6f, 2.0f, RGB(70, 72, 80), A_SHADE, 1);
    cv_ellipse(c, 21.8f, 12.0f, 2.6f, 2.0f, RGB(70, 72, 80), A_SHADE, 1);
    cv_rect(c, 11, 20, 21, 22, RGB(30, 26, 22), A_SHADE);
    cv_ellipse(c, 16, 7.8f, 3.6f, 4.0f, skin, A_SHADE, 1);
    cv_rect(c, 13, 6, 19, 7, RGB(110, 90, 75), A_SHADE);
    cv_put(c, 14, 7, RGB(230, 30, 20) | A_BRIGHT);
    cv_put(c, 17, 7, RGB(230, 30, 20) | A_BRIGHT);
    cv_rect(c, 14, 10, 18, 11, RGB(80, 30, 30), A_SHADE);
    if (pose >= 2) {
        cv_ellipse(c, 11.5f, 15, 2.0f, 3.5f, armor, A_SHADE, 1);
        cv_ellipse(c, 20.5f, 15, 2.0f, 3.5f, armor, A_SHADE, 1);
        cv_ellipse(c, 16, 15.5f, 4.0f, 2.4f, gun, A_SHADE, 1);
        cv_ellipse(c, 14.8f, 15.2f, 1.1f, 1.0f, RGB(5, 5, 5), A_SHADE, 0);
        cv_ellipse(c, 17.2f, 15.2f, 1.1f, 1.0f, RGB(5, 5, 5), A_SHADE, 0);
        cv_ellipse(c, 12.5f, 17, 1.6f, 1.3f, skin, A_SHADE, 1);
        cv_ellipse(c, 19.5f, 17, 1.6f, 1.3f, skin, A_SHADE, 1);
        if (pose == 2) {
            cv_ellipse(c, 16, 13.5f, 6.5f, 5.0f, RGB(255, 170, 50), A_BRIGHT, 0);
            cv_ellipse(c, 16, 13.5f, 3.2f, 2.4f, RGB(255, 250, 210), A_BRIGHT, 0);
        }
    } else {
        float sw = pose == 1 ? -0.7f : 0.7f;
        cv_ellipse(c, 10.0f, 16.5f + sw, 2.0f, 5.0f, armor, A_SHADE, 1);
        cv_ellipse(c, 22.0f, 16.5f - sw, 2.0f, 5.0f, armor, A_SHADE, 1);
        cv_line(c, 12, 20.5f, 25.5f, 10.5f, 1.2f, gun, A_SHADE, 0.6f);
        cv_line(c, 8, 23.5f, 12, 20.5f, 1.5f, wood, A_SHADE, 0.6f);
        cv_ellipse(c, 11.5f, 21, 1.5f, 1.3f, skin, A_SHADE, 1);
        cv_ellipse(c, 20.5f, 14.5f, 1.5f, 1.3f, skin, A_SHADE, 1);
    }
}

static void draw_caco(Canvas *c, int pose) { /* 0,1 idle 2 attack 4 dying */
    uint32_t red = RGB(200, 42, 46), horn = RGB(230, 222, 200), dark = RGB(70, 10, 15);
    if (pose == 4) {
        cv_ellipse(c, 16, 22.5f, 12.5f, 7.5f, cscale(red, 210), A_SHADE, 1);
        cv_rect(c, 11, 19, 21, 20, RGB(40, 5, 5), A_SHADE);
        cv_ellipse(c, 16, 26, 6, 2.5f, RGB(130, 8, 8), A_SHADE, 0.4f);
        for (int k = 0; k < 5; k++) cv_ellipse(c, 6.0f + (float)k * 5, 29.5f, 1.4f, 2.2f, RGB(150, 10, 10), A_SHADE, 0.4f);
        return;
    }
    cv_tri(c, 10, 6, 13, 4.5f, 8.5f, 0.0f, horn, A_SHADE);
    cv_tri(c, 22, 6, 19, 4.5f, 23.5f, 0.0f, horn, A_SHADE);
    cv_tri(c, 4.8f, 11, 5.5f, 15, 0.5f, 10.5f, horn, A_SHADE);
    cv_tri(c, 27.2f, 11, 26.5f, 15, 31.5f, 10.5f, horn, A_SHADE);
    cv_ellipse(c, 16, 15, 12, 11.5f, red, A_SHADE, 1);
    cv_ellipse(c, 16, 10.6f, 5.2f, 4.6f, RGB(236, 236, 220), A_SHADE, 0.4f);
    cv_ellipse(c, 16, 10.8f, 2.8f, 2.8f, RGB(40, 190, 70), A_SHADE, 0.3f);
    cv_ellipse(c, 16, 10.8f, 1.1f, 1.7f, RGB(5, 5, 5), A_SHADE, 0);
    cv_ellipse(c, 16, 7.0f, 5.6f, 1.1f, cscale(red, 150), A_SHADE, 0.3f);   /* eyelid */
    float mr = pose == 2 ? 5.2f : pose == 1 ? 3.2f : 2.7f;
    cv_ellipse(c, 16, 20.5f, 8.0f, mr, dark, A_SHADE, 0.2f);
    if (pose == 2) {
        cv_ellipse(c, 16, 21, 4.5f, 3.0f, RGB(225, 90, 255), A_BRIGHT, 0);
        cv_ellipse(c, 16, 21, 2.2f, 1.5f, RGB(255, 220, 255), A_BRIGHT, 0);
    }
    for (int k = 0; k < 6; k++) {
        float tx = 10.5f + (float)k * 2.2f;
        cv_tri(c, tx - 0.9f, 20.5f - mr, tx + 0.9f, 20.5f - mr, tx, 21.5f - mr * 0.4f, horn, A_SHADE);
        cv_tri(c, tx - 0.9f, 20.5f + mr, tx + 0.9f, 20.5f + mr, tx, 19.5f + mr * 0.4f, horn, A_SHADE);
    }
}

static void skull_flames(Canvas *c, int seed, float scale, float hot) {
    CV_EACH(c, X, Y, lx, ly) {
        float dx = (lx - 16) / (10.5f * scale), dy = (ly - 15) / (13.0f * scale);
        float wob = 0.3f * sinf(ly * 0.7f + (float)seed * 2.1f);
        float d = (dx - wob * (dy < 0 ? -dy : 0)) * (dx - wob * (dy < 0 ? -dy : 0)) + dy * dy * (dy > 0 ? 2.2f : 0.7f);
        d += (hnoise((int)lx, (int)ly, 100 + seed) - 0.5f) * 0.45f;
        if (d < 1) px_put(c, X, Y, rgbf(255, 200 * hot - 140 * d, 80 * hot - 80 * d) | A_BRIGHT);
    }
}
static void draw_skull(Canvas *c, int pose) { /* 0,1 fly 2 charge */
    uint32_t bone = RGB(226, 220, 200), dark = RGB(30, 20, 14);
    skull_flames(c, pose, pose == 2 ? 1.15f : 1.0f, pose == 2 ? 1.25f : 1.0f);
    cv_ellipse(c, 16, 15, 6.6f, 6.4f, bone, A_SHADE, 1);
    float jy = pose == 2 ? 22.6f : 20.6f;
    if (pose == 2) cv_ellipse(c, 16, 20.8f, 3.6f, 1.8f, RGB(255, 230, 120), A_BRIGHT, 0);
    cv_ellipse(c, 16, jy, 4.4f, 2.5f, bone, A_SHADE, 1);
    cv_ellipse(c, 13.3f, 15.2f, 2.0f, 2.1f, dark, A_SHADE, 0);
    cv_ellipse(c, 18.7f, 15.2f, 2.0f, 2.1f, dark, A_SHADE, 0);
    cv_put(c, 13, 15, RGB(255, 60, 30) | A_BRIGHT);
    cv_put(c, 18, 15, RGB(255, 60, 30) | A_BRIGHT);
    cv_tri(c, 15, 18.6f, 17, 18.6f, 16, 16.8f, dark, A_SHADE);
    for (int k = 0; k < 4; k++) cv_rect(c, 13 + k * 2, (int)jy - 2, 14 + k * 2, (int)jy - 1, RGB(250, 245, 230), A_SHADE);
}

static void draw_revenant(Canvas *c, int pose) { /* 0,1 walk 2 fire 3 punch */
    uint32_t bone = RGB(226, 218, 198), armor = RGB(112, 82, 56), metal = RGB(110, 110, 118);
    float kl = pose == 1 ? -1.0f : 1.0f;
    cv_line(c, 13.5f, 21, 12.5f + kl, 26, 0.9f, bone, A_SHADE, 0.8f);
    cv_line(c, 12.5f + kl, 26, 12.5f, 30.5f, 0.9f, bone, A_SHADE, 0.8f);
    cv_line(c, 18.5f, 21, 19.5f - kl, 26, 0.9f, bone, A_SHADE, 0.8f);
    cv_line(c, 19.5f - kl, 26, 19.5f, 30.5f, 0.9f, bone, A_SHADE, 0.8f);
    cv_ellipse(c, 12, 31, 2.0f, 0.9f, bone, A_SHADE, 0.6f);
    cv_ellipse(c, 20, 31, 2.0f, 0.9f, bone, A_SHADE, 0.6f);
    cv_ellipse(c, 16, 21, 3.8f, 1.7f, bone, A_SHADE, 1);
    cv_line(c, 16, 21, 16, 10.5f, 0.9f, bone, A_SHADE, 0.8f);
    for (int k = 0; k < 4; k++) cv_ellipse(c, 16, 12.8f + (float)k * 1.9f, 4.6f - (float)k * 0.5f, 0.65f, bone, A_SHADE, 0.8f);
    /* shoulder armour with missile pods */
    cv_ellipse(c, 10.5f, 10.5f, 3.2f, 2.3f, armor, A_SHADE, 1);
    cv_ellipse(c, 21.5f, 10.5f, 3.2f, 2.3f, armor, A_SHADE, 1);
    cv_rect(c, 8, 6, 13, 9, metal, A_SHADE);
    cv_rect(c, 19, 6, 24, 9, metal, A_SHADE);
    if (pose == 2) {
        cv_ellipse(c, 10.5f, 5.5f, 2.8f, 2.4f, RGB(255, 160, 50), A_BRIGHT, 0);
        cv_ellipse(c, 21.5f, 5.5f, 2.8f, 2.4f, RGB(255, 160, 50), A_BRIGHT, 0);
    }
    if (pose == 3) {   /* punch: arms reach forward */
        cv_line(c, 10, 11.5f, 12, 15, 0.8f, bone, A_SHADE, 0.8f);
        cv_line(c, 22, 11.5f, 20, 15, 0.8f, bone, A_SHADE, 0.8f);
        cv_ellipse(c, 12.5f, 15.5f, 1.8f, 1.6f, bone, A_SHADE, 1);
        cv_ellipse(c, 19.5f, 15.5f, 1.8f, 1.6f, bone, A_SHADE, 1);
    } else {
        float aw = pose == 1 ? 0.8f : -0.8f;
        cv_line(c, 9.5f, 11.5f, 8.0f, 16 + aw, 0.8f, bone, A_SHADE, 0.8f);
        cv_line(c, 8.0f, 16 + aw, 8.8f, 20.5f + aw, 0.8f, bone, A_SHADE, 0.8f);
        cv_line(c, 22.5f, 11.5f, 24.0f, 16 - aw, 0.8f, bone, A_SHADE, 0.8f);
        cv_line(c, 24.0f, 16 - aw, 23.2f, 20.5f - aw, 0.8f, bone, A_SHADE, 0.8f);
    }
    cv_ellipse(c, 16, 5.6f, 3.1f, 3.4f, bone, A_SHADE, 1);
    cv_ellipse(c, 14.7f, 5.4f, 1.0f, 1.1f, RGB(20, 15, 10), A_SHADE, 0);
    cv_ellipse(c, 17.3f, 5.4f, 1.0f, 1.1f, RGB(20, 15, 10), A_SHADE, 0);
    cv_put(c, 14, 5, RGB(255, 200, 60) | A_BRIGHT);
    cv_put(c, 17, 5, RGB(255, 200, 60) | A_BRIGHT);
    cv_rect(c, 14, 8, 18, 9, RGB(240, 235, 220), A_SHADE);
}

static void draw_cyber(Canvas *c, int pose) { /* 0,1 walk 2 fire */
    uint32_t flesh = RGB(150, 96, 70), metal = RGB(122, 122, 132), dark = RGB(50, 34, 26), horn = RGB(232, 222, 192);
    float ll = pose == 1 ? 26.2f : 25.4f, rl = pose == 1 ? 25.4f : 26.2f;
    cv_ellipse(c, 11.5f, ll, 3.2f, 5.4f, flesh, A_SHADE, 1);
    cv_ellipse(c, 20.5f, rl, 2.7f, 5.4f, metal, A_SHADE, 1);
    cv_rect(c, 18, (int)rl - 1, 23, (int)rl, RGB(60, 60, 66), A_SHADE);
    cv_ellipse(c, 11.5f, ll + 4.8f, 3.4f, 1.2f, dark, A_SHADE, 0.5f);
    cv_ellipse(c, 20.5f, rl + 4.8f, 3.0f, 1.2f, RGB(70, 70, 76), A_SHADE, 0.5f);
    cv_ellipse(c, 16, 15.5f, 8.6f, 8.0f, flesh, A_SHADE, 1);
    cv_ellipse(c, 16, 18, 4.5f, 4.0f, RGB(176, 120, 90), A_SHADE, 1);
    for (int k = 0; k < 3; k++) cv_rect(c, 11, 13 + k * 2, 21, 14 + k * 2, cscale(flesh, 160), A_SHADE);
    cv_ellipse(c, 6.2f, 15.5f, 2.5f, 6.2f, flesh, A_SHADE, 1);
    cv_ellipse(c, 6.2f, 22, 2.0f, 1.5f, dark, A_SHADE, 0.5f);
    cv_ellipse(c, 25.8f, 15.5f, 3.2f, 6.4f, metal, A_SHADE, 1);   /* rocket arm */
    cv_rect(c, 23, 12, 29, 13, RGB(70, 70, 78), A_SHADE);
    cv_ellipse(c, 25.8f, 21.6f, 2.6f, 1.8f, RGB(15, 15, 18), A_SHADE, 0);
    if (pose == 2) {
        cv_ellipse(c, 25.8f, 22.5f, 4.6f, 3.6f, RGB(255, 150, 40), A_BRIGHT, 0);
        cv_ellipse(c, 25.8f, 22.5f, 2.2f, 1.8f, RGB(255, 245, 200), A_BRIGHT, 0);
    }
    cv_tri(c, 13.6f, 5.0f, 14.8f, 6.8f, 4.5f, 0.3f, horn, A_SHADE);
    cv_tri(c, 18.4f, 5.0f, 17.2f, 6.8f, 27.5f, 0.3f, horn, A_SHADE);
    cv_ellipse(c, 16, 6.6f, 3.2f, 3.3f, flesh, A_SHADE, 1);
    cv_put(c, 14, 6, RGB(255, 40, 20) | A_BRIGHT);
    cv_put(c, 17, 6, RGB(255, 40, 20) | A_BRIGHT);
    cv_rect(c, 14, 8, 18, 9, RGB(60, 15, 10), A_SHADE);
}

static void radial(Canvas *c, float cx, float cy, float r, uint32_t core, uint32_t edge, int seed, float noise) {
    CV_EACH(c, X, Y, lx, ly) {
        float dx = lx - cx, dy = ly - cy;
        float d = sqrtf(dx * dx + dy * dy) / r + (hnoise((int)lx, (int)ly, seed) - 0.5f) * noise;
        if (d < 1) px_put(c, X, Y, cmix(core, edge, d * d) | A_BRIGHT);
    }
}

static void gen_sprites3(void) {
    Canvas c;
    /* sergeant */
    c = canvas_spr(SP_SGT_W1); draw_sergeant(&c, 0);
    c = canvas_spr(SP_SGT_W2); draw_sergeant(&c, 1);
    c = canvas_spr(SP_SGT_ATK); draw_sergeant(&c, 2);
    c = canvas_spr(SP_SGT_PAIN); draw_sergeant(&c, 3); cv_tint(&c, RGB(255, 200, 190), 0.45f);
    c = canvas_spr(SP_SGT_DIE); draw_corpse(&c, RGB(54, 56, 64), RGB(176, 150, 124), 1);
    c = canvas_spr(SP_SGT_DEAD); draw_corpse(&c, RGB(54, 56, 64), RGB(176, 150, 124), 0);
    /* cacodemon */
    c = canvas_spr(SP_CAC_W1); draw_caco(&c, 0);
    c = canvas_spr(SP_CAC_W2); draw_caco(&c, 1);
    c = canvas_spr(SP_CAC_ATK); draw_caco(&c, 2);
    c = canvas_spr(SP_CAC_PAIN); draw_caco(&c, 1); cv_tint(&c, RGB(255, 230, 230), 0.4f);
    c = canvas_spr(SP_CAC_DIE); draw_caco(&c, 4);
    c = canvas_spr(SP_CAC_DEAD);
    cv_ellipse(&c, 16, 28.5f, 13.5f, 3.6f, RGB(150, 30, 34), A_SHADE, 1);
    cv_ellipse(&c, 16, 30, 15, 2, RGB(110, 8, 8), A_SHADE, 0.3f);
    cv_tri(&c, 7, 27, 9, 26, 4, 22, RGB(230, 222, 200), A_SHADE);
    /* lost soul */
    c = canvas_spr(SP_SKL_W1); draw_skull(&c, 0);
    c = canvas_spr(SP_SKL_W2); draw_skull(&c, 1);
    c = canvas_spr(SP_SKL_ATK); draw_skull(&c, 2);
    c = canvas_spr(SP_SKL_PAIN); draw_skull(&c, 0); cv_tint(&c, RGB(255, 255, 255), 0.5f);
    c = canvas_spr(SP_SKL_DIE); radial(&c, 16, 16, 14, RGB(255, 250, 200), RGB(255, 80, 10), 110, 0.5f);
    for (int k = 0; k < 6; k++) cv_ellipse(&c, 16 + cosf((float)k) * 8, 16 + sinf((float)k) * 8, 1.6f, 1.2f, RGB(226, 220, 200), A_SHADE, 1);
    c = canvas_spr(SP_SKL_DEAD);   /* lost souls leave nothing behind */
    /* revenant */
    c = canvas_spr(SP_REV_W1); draw_revenant(&c, 0);
    c = canvas_spr(SP_REV_W2); draw_revenant(&c, 1);
    c = canvas_spr(SP_REV_ATK); draw_revenant(&c, 2);
    c = canvas_spr(SP_REV_PAIN); draw_revenant(&c, 3); cv_tint(&c, RGB(255, 200, 190), 0.35f);
    c = canvas_spr(SP_REV_DIE);
    cv_line(&c, 10, 28, 22, 22, 1.0f, RGB(226, 218, 198), A_SHADE, 0.8f);
    cv_ellipse(&c, 23, 21, 3.1f, 3.3f, RGB(226, 218, 198), A_SHADE, 1);
    cv_ellipse(&c, 14, 25, 3.2f, 2.3f, RGB(112, 82, 56), A_SHADE, 1);
    c = canvas_spr(SP_REV_DEAD);
    for (int k = 0; k < 7; k++) cv_line(&c, 6.0f + (float)k * 3, 30, 9.0f + (float)k * 3, 27.5f - (float)(k % 3), 0.7f, RGB(220, 212, 190), A_SHADE, 0.7f);
    cv_ellipse(&c, 25, 28.5f, 2.8f, 2.6f, RGB(226, 218, 198), A_SHADE, 1);
    cv_ellipse(&c, 12, 29, 3.0f, 1.6f, RGB(112, 82, 56), A_SHADE, 1);
    /* cyberdemon */
    c = canvas_spr(SP_CYB_W1); draw_cyber(&c, 0);
    c = canvas_spr(SP_CYB_W2); draw_cyber(&c, 1);
    c = canvas_spr(SP_CYB_ATK); draw_cyber(&c, 2);
    c = canvas_spr(SP_CYB_PAIN); draw_cyber(&c, 0); cv_tint(&c, RGB(255, 220, 210), 0.4f);
    c = canvas_spr(SP_CYB_DIE); draw_cyber(&c, 1); cv_tint(&c, RGB(255, 90, 20), 0.35f);
    for (int k = 0; k < 4; k++) cv_ellipse(&c, 8.0f + (float)k * 5.5f, 10.0f + (float)(k % 2) * 8, 3.2f, 3.0f, RGB(255, 190, 60), A_BRIGHT, 0);
    c = canvas_spr(SP_CYB_DEAD);
    cv_ellipse(&c, 16, 28.5f, 15, 3.5f, RGB(110, 8, 8), A_SHADE, 0.3f);
    cv_ellipse(&c, 14, 26.5f, 11, 4.2f, RGB(130, 84, 62), A_SHADE, 1);
    cv_ellipse(&c, 25, 26, 3.5f, 2.6f, RGB(122, 122, 132), A_SHADE, 1);
    cv_tri(&c, 5, 25, 7, 24, 1, 18, RGB(232, 222, 192), A_SHADE);

    /* ammo and weapon pickups */
    c = canvas_spr(SP_CLIP);
    for (int k = 0; k < 6; k++) {
        cv_rect(&c, 7 + k * 3, 16, 9 + k * 3, 22, RGB(205, 170, 64), A_SHADE);
        cv_rect(&c, 7 + k * 3, 15, 9 + k * 3, 17, RGB(186, 110, 60), A_SHADE);
    }
    cv_rect(&c, 5, 21, 27, 32, RGB(82, 88, 60), A_SHADE);
    cv_rect(&c, 5, 21, 27, 23, RGB(120, 128, 88), A_SHADE);
    c = canvas_spr(SP_ROCKETBOX);
    for (int k = 0; k < 2; k++) {
        int x0 = 9 + k * 8;
        cv_rect(&c, x0, 10, x0 + 5, 32, RGB(98, 110, 70), A_SHADE);
        cv_rect(&c, x0, 10, x0 + 1, 32, RGB(140, 155, 100), A_SHADE);
        cv_tri(&c, (float)x0, 10, (float)x0 + 5, 10, (float)x0 + 2.5f, 4, RGB(200, 40, 30), A_SHADE);
        cv_rect(&c, x0 - 1, 28, x0 + 6, 32, RGB(50, 50, 50), A_SHADE);
    }
    c = canvas_spr(SP_CELL);
    cv_rect(&c, 7, 14, 25, 32, RGB(210, 178, 40), A_SHADE);
    for (int k = 0; k < 3; k++) cv_rect(&c, 7, 15 + k * 6, 25, 16 + k * 6, RGB(30, 30, 30), A_SHADE);
    cv_rect(&c, 11, 19, 21, 27, RGB(10, 20, 30), A_SHADE);
    for (int k = 0; k < 3; k++) cv_rect(&c, 12 + k * 3, 20, 14 + k * 3, 26, RGB(80, 220, 255), A_BRIGHT);
    c = canvas_spr(SP_W_CHAIN);
    cv_rect(&c, 3, 21, 18, 30, RGB(64, 66, 72), A_SHADE);
    for (int k = 0; k < 3; k++) cv_rect(&c, 18, 22 + k * 2, 30, 23 + k * 2, RGB(110, 110, 120), A_SHADE);
    cv_rect(&c, 28, 21, 30, 28, RGB(40, 40, 44), A_SHADE);
    cv_rect(&c, 7, 29, 11, 32, RGB(40, 40, 44), A_SHADE);
    c = canvas_spr(SP_W_ROCKET);
    cv_rect(&c, 2, 21, 30, 28, RGB(92, 104, 62), A_SHADE);
    cv_rect(&c, 2, 21, 30, 22, RGB(130, 145, 90), A_SHADE);
    cv_rect(&c, 27, 20, 30, 29, RGB(50, 56, 34), A_SHADE);
    cv_rect(&c, 12, 28, 15, 32, RGB(40, 40, 40), A_SHADE);
    cv_rect(&c, 8, 18, 12, 21, RGB(30, 30, 30), A_SHADE);
    c = canvas_spr(SP_W_PLASMA);
    cv_rect(&c, 3, 20, 26, 29, RGB(78, 88, 118), A_SHADE);
    for (int k = 0; k < 4; k++) cv_rect(&c, 6 + k * 5, 20, 8 + k * 5, 29, RGB(70, 200, 255), A_BRIGHT);
    cv_rect(&c, 26, 22, 30, 27, RGB(40, 44, 60), A_SHADE);
    cv_rect(&c, 10, 29, 13, 32, RGB(40, 40, 50), A_SHADE);

    /* projectiles and effects */
    for (int f = 0; f < 2; f++) {
        c = canvas_spr(SP_ROCKET1 + f);
        cv_ellipse(&c, 16, 16, 5.5f, 5.0f, RGB(130, 130, 120), A_SHADE, 1);
        radial(&c, 16, 16, 4.5f + (float)f, RGB(255, 255, 220), RGB(255, 120, 20), 120 + f, 0.4f);
        c = canvas_spr(SP_PLASMA1 + f);
        radial(&c, 16, 16, 7.0f + (float)f * 1.5f, RGB(250, 255, 255), RGB(40, 120, 255), 125 + f, 0.25f);
        c = canvas_spr(SP_CBALL1 + f);
        radial(&c, 16, 16, 9.0f + (float)f, RGB(255, 220, 255), RGB(190, 40, 220), 130 + f, 0.3f);
    }
    c = canvas_spr(SP_PLASPOP);
    CV_EACH(&c, X, Y, lx, ly) {
        float d = sqrtf((lx - 16) * (lx - 16) + (ly - 16) * (ly - 16)) / 12;
        if (d > 0.5f && d < 1 && hnoise((int)lx, (int)ly, 135) > 0.4f) px_put(&c, X, Y, RGB(120, 200, 255) | A_BRIGHT);
    }
    c = canvas_spr(SP_EXPLO1); radial(&c, 16, 16, 13, RGB(255, 255, 230), RGB(255, 140, 20), 140, 0.3f);
    c = canvas_spr(SP_EXPLO2);
    CV_EACH(&c, X, Y, lx, ly) {
        float d = sqrtf((lx - 16) * (lx - 16) + (ly - 16) * (ly - 16)) / 15 + (hnoise((int)lx / 2, (int)ly / 2, 141) - 0.5f) * 0.4f;
        if (d < 1) px_put(&c, X, Y, (d < 0.75f ? rgbf(255, 200 - 160 * d, 60 - 60 * d) : rgbf(120, 50, 30)) | A_BRIGHT);
    }
    c = canvas_spr(SP_EXPLO3);
    CV_EACH(&c, X, Y, lx, ly) {
        float d = sqrtf((lx - 16) * (lx - 16) + (ly - 16) * (ly - 16)) / 15 + (hnoise((int)lx / 2, (int)ly / 2, 142) - 0.5f) * 0.5f;
        if (d < 1 && d > 0.3f && hnoise((int)lx, (int)ly, 143) > 0.45f) px_put(&c, X, Y, (d < 0.6f ? rgbf(200, 70, 20) | A_BRIGHT : rgbf(80, 76, 72) | A_SHADE));
    }
    c = canvas_spr(SP_SMOKE);
    CV_EACH(&c, X, Y, lx, ly) {
        float d = sqrtf((lx - 16) * (lx - 16) + (ly - 16) * (ly - 16)) / 7;
        if (d < 1 && hnoise((int)lx, (int)ly, 144) > d * 0.8f) px_put(&c, X, Y, rgbf(150 - 40 * d, 150 - 40 * d, 150 - 40 * d) | A_SHADE);
    }
    c = canvas_spr(SP_SPARK);
    for (int k = 0; k < 7; k++) {
        float a = (float)k * 0.9f;
        cv_ellipse(&c, 16 + cosf(a) * 5, 16 + sinf(a) * 5, 1.0f, 1.0f, RGB(255, 230, 120), A_BRIGHT, 0);
    }
    cv_ellipse(&c, 16, 16, 2.5f, 2.5f, RGB(255, 255, 220), A_BRIGHT, 0);

    /* ---- first-person weapons ---- */
    for (int f = 0; f < 3; f++) {   /* pistol */
        Canvas w = canvas_wpn(WP_PISTOL, f);
        if (f == 1) {
            cv_ellipse(&w, 32, 17, 7.5f, 6.5f, RGB(255, 170, 40), A_BRIGHT, 0);
            cv_ellipse(&w, 32, 17.5f, 3.5f, 3.0f, RGB(255, 250, 210), A_BRIGHT, 0);
        }
        float rec = f == 1 ? 1.5f : 0;
        CV_EACH(&w, X, Y, lx, ly) {
            float y = ly - rec;
            if (y < 22 || y > 41) continue;
            float hw = 3.6f + (y - 22) * 0.13f, dx = (lx - 32) / hw;
            if (fabsf(dx) > 1) continue;
            float l = 0.6f + 0.6f * (1 - dx * dx) - 0.3f * (dx > 0 ? dx : 0);
            if (y < 24) l += 0.3f;
            px_put(&w, X, Y, cscale(RGB(86, 86, 94), (int)(l * 256)) | A_SHADE);
        }
        cv_ellipse(&w, 32, 23.2f + rec, 1.7f, 1.0f, RGB(8, 8, 8), A_SHADE, 0);
        cv_rect(&w, 29, 41, 36, 56, RGB(46, 46, 52), A_SHADE);
        cv_ellipse(&w, 32, 49, 9, 7, SKIN, A_SHADE, 1);
        for (int k = 0; k < 3; k++) cv_ellipse(&w, 26.5f, 44.5f + (float)k * 2.6f, 2.6f, 1.4f, cscale(SKIN, 235), A_SHADE, 1);
        cv_ellipse(&w, 36.5f, 42, 2.4f, 4.0f, SKIN, A_SHADE, 1);
    }
    for (int f = 0; f < 3; f++) {   /* chaingun: frame 2 has the barrels rotated */
        Canvas w = canvas_wpn(WP_CHAINGUN, f);
        if (f == 1) {
            cv_ellipse(&w, 32, 9, 9, 8, RGB(255, 175, 40), A_BRIGHT, 0);
            cv_ellipse(&w, 32, 9.5f, 4.5f, 4, RGB(255, 250, 210), A_BRIGHT, 0);
        }
        CV_EACH(&w, X, Y, lx, ly) {
            if (ly < 30) continue;
            float hw = 10 + (ly - 30) * 0.18f, dx = (lx - 32) / hw;
            if (fabsf(dx) > 1) continue;
            float l = 0.55f + 0.6f * (1 - dx * dx) - 0.25f * (dx > 0 ? dx : 0);
            px_put(&w, X, Y, cscale(RGB(62, 64, 70), (int)(l * 256)) | A_SHADE);
        }
        float off = f == 2 ? 2.5f : 0;
        float bx[3] = {26 + off, 32 + off, 38 + off};
        for (int k = 0; k < 3; k++) {
            float tx = 32 + (bx[k] - 32) * 0.55f;
            if (bx[k] > 40) continue;
            cv_line(&w, bx[k], 33, tx, 12, 1.7f, RGB(98, 98, 108), A_SHADE, 1);
        }
        cv_ellipse(&w, 32, 12.5f, 5.5f, 2.0f, RGB(40, 40, 46), A_SHADE, 0.5f);
        cv_ellipse(&w, 32, 30, 9, 2.5f, RGB(45, 45, 50), A_SHADE, 0.5f);
        cv_ellipse(&w, 18.5f, 45, 6, 5, SKIN, A_SHADE, 1);
        cv_ellipse(&w, 45.5f, 48, 7, 6, SKIN, A_SHADE, 1);
    }
    for (int f = 0; f < 3; f++) {   /* rocket launcher */
        Canvas w = canvas_wpn(WP_ROCKET, f);
        if (f == 1) {
            cv_ellipse(&w, 32, 9, 14, 10, RGB(255, 140, 30), A_BRIGHT, 0);
            cv_ellipse(&w, 32, 10, 7, 5, RGB(255, 245, 200), A_BRIGHT, 0);
        }
        CV_EACH(&w, X, Y, lx, ly) {
            if (ly < 16) continue;
            float hw = 7.5f + (ly - 16) * 0.2f, dx = (lx - 32) / hw;
            if (fabsf(dx) > 1) continue;
            float l = 0.5f + 0.7f * (1 - dx * dx) - 0.25f * (dx > 0 ? dx : 0);
            int band = ((int)ly >= 26 && (int)ly <= 27) || ((int)ly >= 44 && (int)ly <= 45);
            if (band) l *= 0.55f;
            px_put(&w, X, Y, cscale(RGB(92, 104, 62), (int)(l * 256)) | A_SHADE);
        }
        cv_ellipse(&w, 32, 17, 7.6f, 2.5f, RGB(24, 26, 20), A_SHADE, 0);
        if (f != 1) cv_tri(&w, 29.2f, 18, 34.8f, 18, 32, 15.2f, RGB(205, 45, 32), A_SHADE);
        cv_rect(&w, 21, 25, 24, 34, RGB(28, 28, 30), A_SHADE);
        cv_ellipse(&w, 21, 46, 7, 5, SKIN, A_SHADE, 1);
        cv_ellipse(&w, 44, 50, 8, 6, SKIN, A_SHADE, 1);
    }
    for (int f = 0; f < 3; f++) {   /* plasma rifle: frame 2 = coils pulsing */
        Canvas w = canvas_wpn(WP_PLASMA, f);
        if (f == 1) {
            cv_ellipse(&w, 32, 13, 9, 8, RGB(120, 200, 255), A_BRIGHT, 0);
            cv_ellipse(&w, 32, 13.5f, 4.5f, 4, RGB(240, 250, 255), A_BRIGHT, 0);
        }
        CV_EACH(&w, X, Y, lx, ly) {
            if (ly < 20) continue;
            float hw = 6.5f + (ly - 20) * 0.19f, dx = (lx - 32) / hw;
            if (fabsf(dx) > 1) continue;
            float l = 0.55f + 0.65f * (1 - dx * dx) - 0.25f * (dx > 0 ? dx : 0);
            int coil = ((int)ly % 5 == 0) && ly > 24 && ly < 46 && fabsf(dx) > 0.55f;
            if (coil) px_put(&w, X, Y, (f == 2 ? RGB(150, 235, 255) : RGB(60, 190, 255)) | A_BRIGHT);
            else px_put(&w, X, Y, cscale(RGB(78, 88, 118), (int)(l * 256)) | A_SHADE);
        }
        cv_ellipse(&w, 32, 20.5f, 4.8f, 1.8f, RGB(20, 24, 34), A_SHADE, 0);
        cv_ellipse(&w, 32, 20.5f, 2.6f, 1.0f, f == 2 ? RGB(200, 245, 255) : RGB(90, 200, 255), A_BRIGHT, 0);
        cv_ellipse(&w, 21, 46, 7, 5, SKIN, A_SHADE, 1);
        cv_ellipse(&w, 44, 50, 8, 6, SKIN, A_SHADE, 1);
    }
}
/* ./doomish --keytest : explains what keyboard access we have, then shows live key state */
static void kt_line(const char *a, const char *b) { write_str(a); write_str(b); write_str("\r\n"); }
static int keytest(void) {
    const char *tp = getenv("TERM_PROGRAM"), *tn = getenv("TERM");
    kt_line("TERM_PROGRAM = ", tp ? tp : "(unset)");
    kt_line("TERM         = ", tn ? tn : "(unset)");
#if defined(__APPLE__) || defined(HID_COMPILE_TEST)
    struct utsname u;
    if (uname(&u) == 0) kt_line("darwin       = ", u.release);
#endif
    hid_status = hid_init();
    hid_active = hid_status == 1;
    ob_len = 0; ob_str("access check = before "); ob_int(hid_access_before); ob_str(", after "); ob_int(hid_access_after);
    ob_str("   (0 granted, 1 denied, 2 undecided, -1 not checked)");
    write_all(ob, ob_len); write_str("\r\n");
    kt_line("direct keys  = ", hid_active ? "ON" : "OFF");
    if (!hid_active) kt_line("reason       = ", hid_why);
    if (term_setup(0) < 0) return 1;
    write_str("\x1b[?1049l\x1b[?25h\x1b[?7h");   /* stay on the normal screen for this test */
    write_str("\r\nHold several keys (arrows, WASD, space, shift). Press Q to finish (auto-stops after 30s).\r\n\r\n");
    static const char *names[K_COUNT] = {"UP", "DOWN", "LEFT", "RIGHT", "W", "A", "S", "D", ",", ".",
                                         "FIRE", "E", "M", "Q", "R", "C", "ENTER", "SHIFT", "V", "1", "2", "3", "4", "5", "TAB"};
    long ttybytes = 0;
    double t0 = now_s();
    while (now_s() - t0 < 30) {
        char b[256];
        ssize_t r;
        while ((r = read(STDIN_FILENO, b, sizeof b)) > 0) {
            ttybytes += r;
            if (!hid_active) parse_input(b, (int)r, now_s(), 1);
            for (ssize_t i = 0; i < r; i++) if (b[i] == 'q' || b[i] == 'Q' || b[i] == 3) t0 = -1e9;
            if (r > 2 && b[0] == 0x1b && b[1] == '[' && (b[r - 1] == 'O' || b[r - 1] == 'I')) term_focused = b[r - 1] == 'I';
        }
        hid_poll();
        if (k_edge[K_QUIT]) break;
        memset(k_edge, 0, sizeof k_edge);
        ob_len = 0;
        ob_str("\r\x1b[2K");
        ob_str(hid_active ? "[direct] " : "[terminal] ");
        ob_str("events "); ob_int((int)hid_events); ob_str("  tty bytes "); ob_int((int)ttybytes);
        ob_str(term_focused ? "  focused " : "  UNFOCUSED ");
        ob_str(" held:");
        double t = now_s();
        for (int k = 0; k < K_COUNT; k++) if (held(k, t)) { ob_put(" ", 1); ob_str(names[k]); }
        write_all(ob, ob_len);
        struct timespec ts = {0, 20 * 1000 * 1000};
        nanosleep(&ts, NULL);
    }
    term_restore();
    write_str("\r\n\nPaste everything above back to Claude.\n");
    return 0;
}

/* ======================================================================
 * Main loop
 * ====================================================================== */

static void read_term_geometry(void) {
    struct winsize ws;
    if (ioctl(STDOUT_FILENO, TIOCGWINSZ, &ws) < 0 || ws.ws_col == 0) return;
    cols = ws.ws_col; rows = ws.ws_row;
    /* real character cell shape, when the terminal reports pixel sizes */
    if (ws.ws_xpixel > 0 && ws.ws_ypixel > 0) {
        float cw = (float)ws.ws_xpixel / (float)ws.ws_col, ch = (float)ws.ws_ypixel / (float)ws.ws_row;
        if (cw > 0) cell_asp = clampf(ch / cw, 1.4f, 2.8f);
    }
}

static int parse_mode(const char *s) {
    if (!strcmp(s, "half") || !strcmp(s, "1x2")) return DM_HALF;
    if (!strcmp(s, "quad") || !strcmp(s, "2x2")) return DM_QUAD;
    if (!strcmp(s, "sext") || !strcmp(s, "2x3")) return DM_SEXT;
    if (!strcmp(s, "oct") || !strcmp(s, "2x4")) return DM_OCT;
    return -1;
}

int main(int argc, char **argv) {
    init_dec();
    init_lut256();
    keys_release_all();
    gen_textures();
    gen_textures2();
    gen_sprites();
    gen_sprites2();
    gen_sprites3();
    rng_state ^= (uint32_t)(now_s() * 1000.0);
    if (rng_state == 0) rng_state = 1;

    if (argc > 2 && strcmp(argv[1], "--selftest") == 0) return selftest(argv[2]);
    if (argc > 1 && strcmp(argv[1], "--keytest") == 0) return keytest();

    const char *ct = getenv("COLORTERM");
    const char *tp = getenv("TERM_PROGRAM");
    const char *tn = getenv("TERM");
    truecolor = (ct && (strstr(ct, "truecolor") || strstr(ct, "24bit"))) ? 1 : 0;
    if (tp && (strcmp(tp, "iTerm.app") == 0 || strcmp(tp, "WezTerm") == 0 || strcmp(tp, "ghostty") == 0 || strcmp(tp, "vscode") == 0))
        truecolor = 1;
    if (tp && strcmp(tp, "Apple_Terminal") == 0) {
        /* Terminal.app gained 24-bit colour in macOS 26 Tahoe (Darwin 25) */
        struct utsname u;
        truecolor = (uname(&u) == 0 && atoi(u.release) >= 25) ? 1 : 0;
    }
    int no_hid = 0;
    for (int i = 1; i < argc; i++) {
        const char *a = argv[i], *v = i + 1 < argc ? argv[i + 1] : NULL;
        if (!strcmp(a, "--truecolor")) truecolor = 1;
        else if (!strcmp(a, "--256")) truecolor = 0;
        else if (!strcmp(a, "--no-hid")) no_hid = 1;
        else if (!strcmp(a, "--level") && v) { start_level = clampf((float)(atoi(v) - 1), 0, (float)(NUM_LEVELS - 1)); i++; }
        else if (!strcmp(a, "--mode") && v) { int m = parse_mode(v); if (m >= 0) dmode = m; i++; }
        else if (!strcmp(a, "--ssaa") && v) { ssaa = mini(3, maxi(1, atoi(v))); auto_ssaa = 0; i++; }
    }
    /* terminals with full kitty keyboard support don't need Input Monitoring */
    if ((tp && strcmp(tp, "ghostty") == 0) || (tn && strcmp(tn, "xterm-kitty") == 0)) no_hid = 1;
    if (!no_hid && isatty(STDIN_FILENO)) {
        hid_status = hid_init();
        hid_active = hid_status == 1;
    }
    if (term_setup(!hid_active) < 0) {
        write_str("doomish needs to run in an interactive terminal.\n");
        return 1;
    }
    load_level(start_level, 1);
    game_state = GS_TITLE;
    P.a = 0.4f;

    double last = now_s(), slow_since = 0;
    float render_ms = 0;
    for (;;) {
        if (got_winch) { got_winch = 0; read_term_geometry(); need_realloc = 1; }
        if (need_realloc) { need_realloc = 0; if (alloc_buffers() < 0) break; }
        double t = now_s();
        poll_input(t);
        hid_poll();
        if (k_edge[K_QUIT]) break;
        float dt = (float)(t - last);
        last = t;
        if (dt > 0.05f) dt = 0.05f;
        if (dt > 0) fps = fps * 0.92f + (1.0f / dt) * 0.08f;

        if (cols < 40 || rows < 12) {
            ob_len = 0;
            ob_str("\x1b[0m\x1b[2J\x1b[H");
            ob_str("Terminal too small - make it at least 40x12 (Cmd -/+ changes font size).");
            write_all(ob, ob_len);
            full_redraw = 1;
            memset(k_edge, 0, sizeof k_edge);
            struct timespec ts = {0, 100 * 1000 * 1000};
            nanosleep(&ts, NULL);
            continue;
        }

        game_update(dt, t);
        memset(k_edge, 0, sizeof k_edge);
        if (need_realloc) { need_realloc = 0; if (alloc_buffers() < 0) break; }
        double r0 = now_s();
        render_world();
        downsample();
        render_hud();
        render_ms = render_ms * 0.9f + (float)((now_s() - r0) * 1000.0) * 0.1f;
        present();

        /* if rendering itself can't hold ~60fps, drop the supersampling a notch */
        if (auto_ssaa && ssaa > 1 && render_ms > 9.0f) {
            if (slow_since == 0) slow_since = t;
            else if (t - slow_since > 1.5) { ssaa--; need_realloc = 1; slow_since = 0; render_ms = 0; }
        } else slow_since = 0;

        double spent = now_s() - t, target = 1.0 / 60.0;
        if (spent < target) {
            double s = target - spent;
            struct timespec ts = {(time_t)s, (long)((s - (double)(time_t)s) * 1e9)};
            nanosleep(&ts, NULL);
        }
    }
    term_restore();
    return 0;
}
