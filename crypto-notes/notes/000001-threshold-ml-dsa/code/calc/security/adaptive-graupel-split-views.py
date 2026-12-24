#!/usr/bin/env python3
"""Figures of Proposition D in proofs/adaptive-graupel.md (Graupel with no gate on the opening of w).

Run: python3 adaptive-graupel-split-views.py
It estimates the chance that a challenge passes the three filters, and from it the share of attempts that show z.
The control takes a rate of one half, at which the argument gives nothing.
"""
import cmath
import random
from math import comb, erfc, log, log2, sqrt

random.seed(1)
ROOTS = [[cmath.exp(1j * cmath.pi * (2 * j + 1) * i / 256) for i in range(256)] for j in range(128)]


def passes():
    c = {i: random.choice((-1, 1)) for i in random.sample(range(256), 49)}
    a = [0] * 256
    for i, x in c.items():
        for j, y in c.items():
            a[(i - j) % 256] += x * y * (1 if i >= j else -1)
    if sum(v * v for v in a[1:128]) > 1250 or max(abs(v) for v in a[1:128]) > 12:
        return False
    return all(abs(sum(x * r[i] for i, x in c.items())) ** 2 <= 392 for r in ROOTS)


n = 2000
p = sum(passes() for _ in range(n)) / n
low = p - 4 * sqrt(p * (1 - p) / n)
none = (1 - low) ** 16
print("a challenge passes the filters: %.2f (four deviations lower: %.2f); no pick among 16: under 2^%.0f" % (p, low, log2(none)))
for T, N in [(17, 25), (67, 100), (100, 128)]:
    sigma = sqrt(86354.6**2 + T * 7887.62**2)
    long_z = 1280 * erfc(524092 / sigma / sqrt(2))
    for name, rate in [("", 0.5048), ("control, rate one half: ", 0.5)]:
        eps = rate * (1 - none) * (1 - long_z) - 0.5
        if eps < 1e-4:
            print("%s%d of %d: no usable margin above one half" % (name, T, N))
            continue
        lam = 21
        tail = -2 * 2**lam * eps**2 / log(2)
        sets = min(log2(comb(N, T - 1)), 60 - lam - log2(N - T + 1))
        print("%d of %d: margin %.4f; tail 2^%.0f a group at 2^%d attempts; 2^%.1f sets with 2^%.1f attempts in all"
              % (T, N, eps, tail, lam, sets, sets + lam + log2(N - T + 1)))
        print("  with one attempt a block, the cap on blocks allows 2^%.1f sets" % min(sets, 64 - log2(T) - lam - log2(N - T + 1)))
