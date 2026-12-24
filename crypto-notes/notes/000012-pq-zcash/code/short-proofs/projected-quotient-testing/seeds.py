#!/usr/bin/env python3
"""seeds.py: the Lemma (seeds) of section 9 on the projection round of the running example (one long sample, e = 354).
For a seed of sigma bits it finds the least u with u ln(u/u0) - u + u0 >= (S + 136) ln 2, where u0 = 2^sigma eps."""

from math import log, log2


def load(S, u0):
    """log2 of the least u >= u0 that meets the lemma's inequality, by bisection on log2 u, rounded up."""
    lo, hi = log2(u0), 200.0
    for _ in range(200):
        mid = (lo + hi) / 2
        u = 2.0**mid
        if u * log(u / u0) - u + u0 >= (S + 136) * log(2):
            hi = mid
        else:
            lo = mid
    return hi


n, w, L, e, ep, bits = 230685, 211, 32, 354, 72, 125
S = (n * w + (w + 2) * (e + ep)) * L
print('S = 2^%.2f bits; ideal challenge: %d bits' % (log2(S), bits))
for sigma in (130, 140, 150, 160, 170):
    b = sigma - load(S, 2.0 ** (sigma - bits))
    print('seed of %d bits: error %.2f bits, loss %.2f' % (sigma, b, bits - b))
