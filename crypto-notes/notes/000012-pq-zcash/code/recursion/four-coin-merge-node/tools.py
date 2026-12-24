#!/usr/bin/env python3
"""Figures for the shortness test, the pin and the payload (Sections A, B, F and H). The output is in tools.out."""
import sys
from contextlib import redirect_stdout
from fractions import Fraction
from math import floor, log2, sqrt

sys.dont_write_bytecode = True
with redirect_stdout(None):
    from layout import N, beta, bit_blocks, energy, eta, k, n2, q, rank, sis_block_l2


def c(u, j):
    """The sum of the coefficients of ((1 - Z) / (1 - 2Z))^u up to Z^j."""
    series = [1] + [0] * j
    for _ in range(u):
        series = [series[i] + sum(2**(t - 1) * series[i - t] for t in range(1, i + 1)) for i in range(j + 1)]
    return sum(series)


def error(degrees):
    p = Fraction(0)
    for D in degrees:
        p = Fraction(1, 2**D) + Fraction(3, 2)**D * p / 2
    return p


def lg(x):
    return log2(x.numerator) - log2(x.denominator)


print('Theorem 1(a): degrees, log2 of the error, slack at m0 = 1, 8, 16')
for degrees in (213, 134), (415, 262), (337, 213, 134):
    u = len(degrees)
    print('  %s: %.3f;' % (degrees, lg(error(degrees))), *(2**u * c(u, (m + 1) // 2 - 1) for m in (1, 8, 16)))
D, g = 134, 25
print('Theorem 1(b), degrees 134, 134 and g = 25: %.3f' % lg(Fraction(2, 2**D) + Fraction(3**(D - 2 * g), 2 * 4**D)))
print('In the merge proof: log2 of 80 eta %.2f, of the norm of all columns %.2f' % (log2(80 * eta), log2(sqrt(energy))))

print('Lemma 4(ii) at p = 2^255 and g = 3: field elements in a pin, for log2(4 Gamma B) = 28 and 39')
for d in 32, 64:
    print('  d = %d:' % d, *(floor(d * x / 255) + 3 for x in (28, 39)))

pinned = lambda work: (work - log2(4 * (k + 1))) / 3
plain = (186 - log2(4 * (12 * k + 11))) / 2
print('One merge at level 2^186: %.1f bits with a pin, %.1f without' % (pinned(186), plain))
print('With a pin, A at radius 2 beta: block size, bits, and bytes saved after ten pins of 640 bytes')
for r in 4, 5:
    block = sis_block_l2(128 * r, N, q, 2 * beta)
    print('  rank %d: %d, %.1f, %d' % (r, block, pinned(0.292 * block), 640 * k * (rank - r - 1)))

# A call of BLAKE3's G has two sums of three words (32 bits and 2 of carry), two sums of two words
# (32 and 1), and four XORs (32 bits and their 32 ANDs). A compression has 7 rounds of 8 calls.
print('Bits of the payload %d, of which in slice 0 %d; bits for the rounds of one BLAKE3 compression %d'
      % (bit_blocks[0], 128 * n2, 7 * 8 * (2 * 34 + 2 * 33 + 4 * 64)))
