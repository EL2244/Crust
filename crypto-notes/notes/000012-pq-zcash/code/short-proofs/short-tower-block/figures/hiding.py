#!/usr/bin/env python3
"""The figures of Appendix C: distances, amounts of randomness, and the bound of Theorem C.5."""
from math import expm1, log, log2

COLUMNS, OPENED, SALT = 51_200, 25, 80                   # the salt of a column has 80 bytes
WALLET = {"V": (39, 1296, 176), "S": (36, 1392, 186)}    # groups of 16 rows, dimension, degree of multipliers


def show(name, value):
    print(f"  {name:64}{value}")


def mask_bytes(groups, k, r):
    """Masks and column key, as counted in zero-knowledge/masked-proof-hiding/digits.py."""
    cells = 2 * groups + 3
    key = (2 * cells + 11) & ~3
    return 8 * (64 * cells + 6 * (k + r - 32) + key)


def tree_salt_bytes():
    """Lemma C.4 with the three levels of Lean's nlT, in 64-bit words: one seed per opened column,
    and for each level a Hankel key and a shift."""
    levels = ((160, 40), (640, 64), (512, 80))           # words made from one seed, words in the seed
    return 8 * (OPENED * levels[-1][1] + sum((made + seed - 1) + made for made, seed in levels))


def weak_source(size, deficit=2.0**-32):
    """A source with 1 - deficit bits of min-entropy per bit is within 2^(bits * deficit) - 1 of uniform."""
    return log2(expm1(8 * size * deficit * log(2)))


print("True randomness, wallet proofs: log2 of the distance between two witnesses, one attempt")
show("independent salts, 2 sqrt(n 2^-385)", f"{1 + (log2(COLUMNS) - 385) / 2:.2f}")
show("tree salts, 8 sqrt((n + 1) 2^-385)", f"{3 + (log2(COLUMNS + 1) - 385) / 2:.2f}")
show("independent salts, bytes", SALT * COLUMNS)
show("tree salts, bytes", tree_salt_bytes())
for name, shape in WALLET.items():
    total = mask_bytes(*shape) + tree_salt_bytes()
    show(f"{name}: masks; masks and tree salts, bytes", f"{mask_bytes(*shape)}; {total}")
    show(f"{name}: added by a weak source, both witnesses", f"{1 + weak_source(total):.2f}")

print("Theorem C.5 with N = u = 2^40 and no repeats")
N = 40
show("C' u p reaches 1 at log2 C'", 256 - N)
show("2 sqrt(d T' u p) reaches 1 at log2 T', d = T'", (256 - N) / 2 - 1)
show("log2 of the last term at T = 2^64, 2 sqrt(2 N T 2^-384)", 1 + (1 + N + 64 - 384) / 2)
show("the same with inverse queries, 8 sqrt(d T N 2^-384), d = T", 3 + 64 + (N - 384) / 2)
