#!/usr/bin/env python3
"""The holders' flow: the block size of its masks, its decoding noise and its byte counts."""
import os
import sys
from math import exp, log, log2, sinh, sqrt

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import lwe_block

q, d, N, B, ROUND = 15 * 2 ** 27 + 1, 2048, 64, 2 ** 19, 2 ** 15
gamma = (q - 1) // 32
print('Masks uniform on [-2^19, 2^19): deviation %.0f, block size %d' % (B / sqrt(3), lwe_block(384, 4096, q, B / sqrt(3))))

# Given keys and randomness, a coefficient of the error is a sum of independent uniform digits, the rounding of U,
# the digits of the weight against x = er - s e_1 + e_2, three masks and the rounding of y. The shift is a sum of
# three outputs of a fixed generator, so we take the worst case, |s + delta|^2 <= 16 d. The bounds on e_K + e' and
# on x are those of sign_then_finish.py, whose secret s + delta dominates the s here by Jensen's inequality.
GRID = [i / 500 for i in range(1, 500)]


def norms(weights, t):
    mgf = lambda a: d * log((6 + 8 * exp(a) + 2 * exp(4 * a)) / 16)
    top = max(weights)
    return min((t + sum(mgf(m * w / top) for w in weights)) * top / m for m in GRID)


def product(t):
    trace, worst, pieces = d * (norms([1], t) + d + 1), 0, 100
    t += log(pieces + 1)
    for i in range(pieces):
        t1, t2 = t * (i + 1) / pieces + log(d / 2), t * (pieces - i) / pieces
        top = 1 + min((t1 - log(1 - m) - log(1 - m / 2)) * d / m for m in GRID)
        worst = max(worst, min((t2 * top - trace / 2 * log(1 - m)) / m for m in GRID))
    return worst


t = (290 + 3) * log(2)      # four ways to be bad, for each of two keys
x = product(t)
proxy = norms([(N - 1) * 1536 ** 2 / 12, (N - 1) * 1280 ** 2 / 12], t) + 96 ** 2 / 12 * x
proxy += 16 * d * ((N - 1) * 1024 ** 2 + ROUND ** 2) / 12
mean = N / 2 * (2 * 2 * d + 4 * d) + 2 * d + sqrt((60 * 32 / 4 + 1) * x) + 3 * B + 2    # digits have mean -1/2
exponent = min(m * m * proxy / 2 + log(sinh(m * gamma / 2) / (m * gamma / 2)) - m * (gamma - mean)
               for m in (g * gamma / proxy for g in GRID))
print('Decoding: worst deviation %.0f, margin %d' % (sqrt(proxy), gamma // 2))
print('  off a share 2^-290 of keys and randomness: 2^%.1f per salt, for 2^15 slots' % (log2(2 * 64 * 2 ** 15) + exponent / log(2)))

word = log2(q) / 8
parts = {'share of U': 32 * (log2(q) - 15) / 8, 'y': 64 * 5 / 8, 'fingerprint': 5 * word, 'dx': 16, 'dg': 32, 'pointer': 2}
print('Delivery data:', ', '.join('%s %.1f' % p for p in parts.items()), '= %.0f bytes' % sum(parts.values()))
print('Entry of two keys %.1f kB; ring elements of an upload %.1f kB' % (6 * d * word / 1000, 7 * d * word / 1000))
