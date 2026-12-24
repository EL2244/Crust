#!/usr/bin/env python3
"""The line step of Proposition 1, exhaustively over GF(8) for a random table with three variables.

Soundness: a false value y, with any polynomial g of degree at most 3 and g(0) = y, survives at most 3 challenges.
Hiding: for every t other than 0 and every secret point p, the published point p + t d takes each value once as d varies.
"""

import random
from itertools import product

MUL = [[0] * 8 for _ in range(8)]
for a, b in product(range(8), repeat=2):
    x = 0
    for i in range(3):
        x ^= (a << i) * (b >> i & 1)
    for i in (4, 3):
        x ^= (0b1011 << i - 3) * (x >> i & 1)
    MUL[a][b] = x


def extension(table, point):
    for r in point:
        table = [u ^ MUL[r][u ^ v] for u, v in zip(table[::2], table[1::2])]
    return table[0]


def value(g, t):
    y = 0
    for c in reversed(g):
        y = MUL[y][t] ^ c
    return y


random.seed(1)
worst, honest, uniform = 0, True, True
for _ in range(20):
    table = [random.randrange(8) for _ in range(8)]
    p, d = ([random.randrange(8) for _ in range(3)] for _ in range(2))
    true = [extension(table, [a ^ MUL[t][b] for a, b in zip(p, d)]) for t in range(8)]
    fits = [sum(value(g, t) == true[t] for t in range(8)) for g in product(range(8), repeat=4) if g[0] != true[0]]
    worst = max(worst, max(fits))
    honest &= any(all(value(g, t) == true[t] for t in range(8)) for g in product(range(8), repeat=4))
    uniform &= all(
        len({tuple(a ^ MUL[t][b] for a, b in zip(p, e)) for e in product(range(8), repeat=3)}) == 512
        for t in range(1, 8)
    )
print("an honest polynomial of degree at most 3 exists:", honest)
print("most challenges, of 8, that a false value survives:", worst)
print("the published point is uniform for every nonzero challenge:", uniform)
