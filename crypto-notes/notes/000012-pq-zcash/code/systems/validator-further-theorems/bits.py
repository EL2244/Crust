#!/usr/bin/env python3
"""Values of the bounds of Theorems 1, 4 and 5 at chosen sizes. Collisions are priced as in the hypothesis Priced: mean work W finds
an n-bit collision with probability at most W / 2^((n-1)/2)."""

from fractions import Fraction as Q
from math import log2

N = 2**140
at = lambda bits: Q(2.0**bits)


def half(f):
    """log2 of the argument at which the increasing function f reaches 1/2."""
    lo, hi = 0.0, 140.0
    for _ in range(50):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(at(mid)) <= Q(1, 2) else (lo, mid)
    return lo


def pair(T):
    """Theorem 1: a collision on 255 bits, with the builder's 2^47 queries added to the work."""
    return (T + 2**47) / Q(2**127)


def planted(T):
    """Theorem 4, part 3: the bound on Broken with its second term doubled, under Priced."""
    wide = T * (1 + T / 4) / (Q(7071, 10000) * 2**240)
    return T / 2**130 + 64 * (T + 1) ** 2 / 2**256 + Q(1, 2**110) + T / (4 * N) + T / 2**127 + wide


def seal(T):
    """Theorem 4, part 4."""
    return T / 2**128 + T * T / 2**250 + Q(1, 2**110)


print('Theorem 1, collision term: 2^%.1f at T = 0, 2^%.1f at T = 2^114.2' % (log2(pair(0)), log2(pair(at(114.2)))))
print('Theorem 4, part 3: %.2f at T = 2^120.2' % planted(at(120.2)))
print('Theorem 4, first term of delta: 1/2 at T = 2^%.1f' % half(lambda T: (T + 1) ** 2 / 2**250))
print('Theorem 4, part 4: 1/2 at T = 2^%.1f, 2^%.1f at T = 2^54' % (half(seal), log2(seal(at(54)))))
print('guessing one of T keys of 256 bits: 2^%.1f at T = 2^114.2' % log2(at(114.2) ** 2 / 2**256))
print('Theorem 5, loads: 2^%.1f at L = 2^30, 1/2 at L = 2^%.1f' % (30 - 109, half(lambda L: L / 2**109)))
print('longest notice: %.1f days, for 2^15 blocks of 75 s' % (2**15 * 75 / 86400))
