#!/usr/bin/env python3
"""The size of a field element under Theorem 24, in Appendix B. The output is in sum_field.out.

The field is F_{p^D}, and the SIS matrix A has D rows and m columns modulo p. For each batch size n we look
for the least D log2 p at which SIS at norm s sqrt(n m) < p has block size 638, that of ML-DSA-65."""

import os, sys
from math import exp, log2, pi, sqrt

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import sis_block_l2

TARGET = 638


def smoothing(bits, m):
    """A width at which at least half of the matrices A have a kernel lattice that is smooth to EPS.

    The dual lattice is Z^m together with the points A^T x / p + Z^m for x != 0. The first part must have
    mass at most EPS / 2 without the origin. The second has mean mass about p^D / width^m over A, since
    A^T x is uniform, and we ask for EPS / 4, so that Markov's inequality leaves half of the matrices."""
    lo, hi = 1.0, 64.0
    for _ in range(50):
        w = (lo + hi) / 2
        lo, hi = (lo, w) if 2 * m * exp(-pi * w * w) * 1.001 <= EPS / 2 else (w, hi)
    return max(hi, 2 ** ((bits - log2(EPS / 4)) / m))


def best_norm(bits, n):
    """(norm, m, s) for the number of columns m that makes the norm s sqrt(n m) least."""
    return min(
        (2 * smoothing(bits, m) * sqrt(n * m), m, 2 * smoothing(bits, m)) for m in range(int(bits / 4), int(bits), 8)
    )


def is_prime(p):
    return p > 1 and all(p % d for d in range(2, int(sqrt(p)) + 1))


def instance(D, n):
    """(p, norm, m, s) for degree D, with p the least prime above the norm that it leads to."""
    p = 3
    while True:
        norm, m, s = best_norm(D * log2(p), n)
        if norm < p:
            return p, norm, m, s
        p = next(x for x in range(int(norm) + 1, 2 * int(norm) + 2) if is_prime(x))


for EPS, n in (2.0**-128, 64), (2.0**-128, 4096), (2.0**-264, 64), (2.0**-264, 4096):
    lo, hi = 100, 2000
    while lo < hi:
        D = (lo + hi) // 2
        p, norm, m, s = instance(D, n)
        lo, hi = (lo, D) if sis_block_l2(D, m, p, norm) >= TARGET else (D + 1, hi)
    p, norm, m, s = instance(lo, n)
    print(
        'eps 2^%d, %d claims: D %d, p %d, m %d, s %.2f, log2 norm %.2f, SIS block size %d, field element %.2f kB'
        % (log2(EPS), n, lo, p, m, s, log2(norm), sis_block_l2(lo, m, p, norm), lo * log2(p) / 8000)
    )
    if (EPS, n) == (2.0**-264, 64):
        width = log2(lo * log2(p))

# Against quantum queries: the term 64 Q^2 eps, and 8 Q^2 multiplications at one bit operation for each bit.
print(
    '64 Q^2 eps: 1/2 at log2 Q %.1f for eps 2^-128, and 2^%d at Q = 2^128 for eps 2^-264'
    % ((128 - 7) / 2, 6 + 256 - 264)
)
core = 0.265 * TARGET
print(
    'log2 of the bit operations at Q = 2^64: %.1f; they pass 2^%.1f at log2 Q %.1f'
    % (3 + 128 + width, core, (core - 3 - width) / 2)
)
