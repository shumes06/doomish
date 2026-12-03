# DOOM-ISH

![Monsters, and a rocket going off](screenshot.png)

A tiny Doom-like first-person shooter in a single C file. It uses no graphics,
windowing or curses libraries. The terminal is the screen:

- **Video:** each frame is rendered supersampled into a pixel buffer, then
  box-filtered down. Each character cell is then encoded as one Unicode block
  glyph plus two colours, and the frame goes to the terminal as ANSI escape
  codes with `write(2)`. Only changed cells are redrawn.
- **Input:** raw `read(2)` on a tty in `termios` raw mode. On macOS the game
  can also read the keyboard directly through IOKit (see *Keyboard* below).
- **Art:** every texture, sprite, sky and the shotgun are generated in code.
  There are no asset files.

## Build & run (macOS / Apple Silicon)

```sh
make          # or: cc -O2 -o doomish doomish.c
./doomish
```

Options:

| Option | What it does |
|---|---|
| `--level N` | start at level N (1–6) |
| `--mode half\|quad\|sext\|oct` | display mode (see below) |
| `--ssaa 1\|2\|3` | supersampling factor (default 2, lowered automatically if your Mac can't keep up) |
| `--256` / `--truecolor` | force a colour mode |
| `--no-hid` | don't use direct keyboard access |
| `--keytest` | keyboard diagnostics |

## Controls

| Key | Action |
|---|---|
| ↑ / ↓  or  W / S | move forward / back |
| ← / → | turn |
| A / D  or  , / . | strafe |
| Shift (hold) | run |
| Space or F | fire |
| 1–5 or Tab | switch weapon |
| E | open doors / hit the EXIT switch |
| M | automap |
| V | cycle display mode |
| C | switch between 24-bit and 256-colour mode |
| R | restart the level (after dying) |
| Q / Esc | quit |

## Weapons

| Key | Weapon | Ammo | Notes |
|---|---|---|---|
| 1 | Pistol | bullets | accurate if you don't spam it |
| 2 | Shotgun | shells | 7 pellets, brutal up close |
| 3 | Chaingun | bullets | 10 rounds a second (found in level 2) |
| 4 | Rocket launcher | rockets | **rockets bounce off walls** up to 4 times, then explode. A direct hit or any monster contact detonates them, and the blast hurts everything nearby, you included. Bank shots around corners; watch out for ricochets (found in level 3) |
| 5 | Plasma rifle | cells | fast stream of plasma bolts (found in level 5) |

You start each new game with the pistol and shotgun. Picking up a new weapon
switches to it. Running dry switches you to the best gun you still have
ammo for.

## Levels

1. **Hangar.** Brick and tech rooms.
2. **Toxin Refinery.** Slime vats that burn your feet.
3. **Courtyard.** Open sky at dusk, buildings to clear.
4. **The Labyrinth.** A dark marble maze; good for bank shots.
5. **Blood Fortress.** A hell keep ringed by lava.
6. **The Arena.** A Cyberdemon waits.

Health, weapons and ammo carry over between levels. Dying restarts the
current level with what you had when you entered it.

## Monsters

| Monster | Behaviour |
|---|---|
| Zombie | rifle (hitscan), drops bullets |
| Sergeant | shotgun blast (hitscan), drops shells |
| Imp | throws fireballs, claws up close |
| Brute | tanky, charges in to bite |
| Cacodemon | floating; spits purple balls, bites up close |
| Lost soul | flaming skull that charges straight at you |
| Revenant | skeleton with **homing missiles** (break line of sight!), punches up close |
| Cyberdemon | the boss: bursts of three rockets with splash damage. Keep moving |

## Display modes and resolution

Every character cell shows two colours. The `V` key switches how many
sub-pixels those two colours are spread over:

| Mode | Pixels per cell | Notes |
|---|---|---|
| half-blocks | 1×2 | works everywhere, full colour per pixel (default) |
| quadrants | 2×2 | double horizontal detail |
| sextants | 2×3 | needs a font/terminal with Unicode 13 "legacy computing" blocks |
| octants | 2×4 | **4 scan lines per text row.** Needs Unicode 16 octants: Ghostty, kitty, WezTerm and recent iTerm2 draw them natively |

If a mode shows boxes or gaps, your terminal's font lacks those characters, so
press `V` again. The biggest resolution lever is still font size: shrink it
with ⌘ − and make the window large.

## Keyboard

Terminals can't report several held keys at once. On macOS the game reads
the keyboard directly through IOKit, which needs **Input Monitoring**
permission for your terminal app:

1. Run the game once; macOS will ask. Allow it under System Settings →
   Privacy & Security → Input Monitoring.
2. Quit and reopen the terminal (⌘Q), then run the game again.

The status bar shows `kbd:direct` when it works. Without it the game falls
back to terminal input (`kbd:legacy`), where only one held key at a time is
seen. Run `./doomish --keytest` to see what's going on.

Things to know:

- The permission belongs to the terminal app, so turn it off again when
  you're done if you like.
- If Terminal → *Secure Keyboard Entry* is on, the game can't see keys.
- Terminals with the kitty keyboard protocol (Ghostty, kitty) report every
  key press and release, so they never need the permission.

`./doomish --selftest DIR` runs headless: it renders every level to PPM
images and fuzzes the simulation.
