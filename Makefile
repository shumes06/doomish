CC     ?= cc
CFLAGS ?= -O2 -Wall -Wextra

doomish: doomish.c
	$(CC) $(CFLAGS) -o $@ $< -lm

run: doomish
	./doomish

clean:
	rm -f doomish

.PHONY: run clean
