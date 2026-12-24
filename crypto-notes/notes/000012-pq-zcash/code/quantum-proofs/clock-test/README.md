# Code for the clock test

These programs give the figures of [the page on the clock test](../../../notes/quantum-proofs/clock-test.md). Run the scripts from this folder with `python3 NAME.py`, and compare with `NAME.out`.

- `widths.py` evaluates Theorem 1 against three bounds for an ideal hash: the two-stage bound for a random function, the bound for a sponge of capacity 512, and a cube of the whole time. It gives the widths for one rewind, the short clock and the long clock, the capacity that a sponge needs for them, the term that one block of a chain adds, the room left for bad keys, the effect of the block proof's extraction error, the bound with no digest, the limits at 256 bits and at the two profiles, the estimates without quantum RAM, and the levels of Proposition 2 against classical attackers.
- `toy_bounds.py` compares Lemmas 3, 5 and 6 with exact values on small instances, and prints the largest ratios of value to bound. It needs numpy and takes a minute or two. For Lemmas 5 and 6 it uses two queries and the weights $p=0.4$ and $p_g=0.1$, with the constants recomputed. The ratio for Lemma 5 is only 0.02, so that instance tests little.
- `grind.c` runs the format of Section E with SHA-512, for $g=12$ and $g_h=g_s=10$. It makes 60 proofs, checks that the validator finds each digest again, and prints the mean counts and times. It needs OpenSSL and takes about 80 seconds. A run is saved in `grind_times.out`, under a line that names the machine.

      gcc -O2 grind.c -o grind -lcrypto && ./grind
