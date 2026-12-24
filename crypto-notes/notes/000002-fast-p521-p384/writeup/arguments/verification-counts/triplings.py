#!/usr/bin/env python3
"""A joint chain for two half-size scalars in bases 2 and 3, against the chain of doublings with joint digits to 3.
The recoder works from the low end: it takes off a digit pair, divides both numbers by the largest 2^a 3^b, and keeps the best W states."""
import math, random
from common import *


def points(*kinds):
    return sorted({(s * i, t * j) for a, b in kinds for i, j in ((a, b), (b, a)) for s in (1, -1) for t in (1, -1)})


SMALL = points((1, 0), (1, 1), (1, 2), (1, 3), (2, 3))
LARGE = points((1, 0), (1, 1), (1, 2), (1, 3), (2, 3), (1, 4), (3, 4))
# Against the table of 20 points: one sum and difference fewer; or three more, and 4A and 4R.
SETS = [(SMALL, -BOTH), (LARGE, 3 * BOTH + 2 * TWICE)]


def strip(u, v):
    g = math.gcd(u, v)
    a, b = (g & -g).bit_length() - 1, 0
    while g % 3 == 0: g //= 3; b += 1
    f = 3 ** b << a
    return u // f, v // f, a, b


def recode(u0, v0, digits, W, D):
    """(doublings, triplings, columns) of the cheapest chain found."""
    per_bit = D + CHAIN / 3.6
    u, v, a, b = strip(u0, v0)
    beam, done = [(D * a + TRIPLE * b, u, v, [(0, 0, a, b)])], None
    while beam:
        new = {}
        for spent, u, v, steps in beam:
            if (u, v) in digits:
                if done is None or spent < done[0]: done = spent, steps + [(u, v, 0, 0)]
                continue
            for i, j in digits:
                x, y, a, b = strip(u - i, v - j)
                s = spent + D * a + TRIPLE * b + CHAIN
                if a + b and new.get((x, y), (s + 1,))[0] > s: new[x, y] = s, x, y, steps + [(i, j, a, b)]
        rank = lambda t: t[0] + per_bit * math.log2(max(abs(t[1]), abs(t[2])))
        beam = [t for t in sorted(new.values(), key=rank)[:W] if done is None or t[0] < done[0]]
    x = y = 0
    for i, j, a, b in reversed(done[1]):
        x, y = (x * 3 ** b << a) + i, (y * 3 ** b << a) + j
    assert (x, y) == (u0, v0)
    return sum(s[2] for s in done[1]), sum(s[3] for s in done[1]), len(done[1]) - 1


N = 200
print(f"Means over {N} pairs (u, v). A tripling costs {TRIPLE} and an addition {CHAIN}; the digits of G are left out, the change of the table is counted.")
print("curve  doubling  points  states   doublings  triplings  columns  multiplications  saved")
for c in CURVES.values():
    rnd = random.Random(6)
    pairs = [half_size(c, rnd)[:2] for _ in range(N)]
    top, cols = mean([(max(J), len(J)) for J in (joint(u, v) for u, v in pairs)])
    for D in (8, 7):
        base = D * top + CHAIN * (cols - 1)
        print(f"{c.name} {D:9} {20:7} {'':7} {top:11.1f} {0:10.1f} {cols:8.1f} {base:16.0f}")
        for digits, table in SETS:
            for W in (1, 2, 4):
                d, t, k = mean([recode(u, v, set(digits), W, D) for u, v in pairs])
                m = D * d + TRIPLE * t + CHAIN * (k - 1) + table
                print(f"{c.name} {D:9} {len(digits) // 2:7} {W:7} {d:11.1f} {t:10.1f} {k:8.1f} {m:16.0f} {base - m:6.0f}")
