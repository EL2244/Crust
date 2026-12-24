#!/usr/bin/env python3
"""The chance that a bounded loop reaches its bound on uniform bytes (exact tails): one call of each loop, and all streams of KeyGen (union bound).
Then the hash queries that recompute the streams for c and A of note 000003 (272 and 1,008 bytes, in blocks of 64)."""
from fractions import Fraction as F
from math import comb, log2
q = 8380417
def short(n, p): return sum(comb(n, j) * p**j * (1 - p)**(n - j) for j in range(256))   # fewer than 256 of n draws pass
def ball(n, tau):   # n bytes fill fewer than tau places; the byte for place i passes if it is at most i
    w = [1] + [0] * tau
    for _ in range(n): w = [w[j] * (tau - j - 1 if j < tau else 256) + (w[j - 1] * (256 - tau + j) if j else 0) for j in range(tau + 1)]
    return F(sum(w[:tau]), 256**n)
def lg(x): return log2(x.numerator) - log2(x.denominator)
blocks = lambda n: -(-n // 64)
for name, k, l, p, tau, n, mean, e in (('44', 4, 4, F(15, 16), 39, 256, '4.36', 18), ('65', 6, 5, F(9, 16), 49, 256, '5.14', 18), ('87', 8, 7, F(15, 16), 60, 384, '3.91', 19)):
    a, s = short(336, F(q, 2**23)), short(1024, p)
    print(f'{name}: log2, one call: RejNTTPoly (1,008 bytes) {lg(a):.2f}; RejBoundedPoly (512 bytes) {lg(s):.2f}; SampleInBall ({n} bytes) {lg(ball(n - 8, tau)):.2f}; '
          f'1,024 independent attempts, {mean} on average {lg((1 - 1 / F(mean))**1024):.2f}')
    print(f'{name}: log2, all streams: ExpandA {lg(k * l * a):.1f}; ExpandS {lg((k + l) * s):.1f}; KeyGen {lg(k * l * a + (k + l) * s):.1f}')
    print(f'{name}: log2, one stream of ExpandS needs more than three blocks (408 bytes) {lg(short(816, p)):.1f}')
    print(f'{name}: log2, SampleInBall needs more than 272 bytes {lg(ball(272 - 8, tau)):.1f}')
    sign, key = 1024 * blocks(272), k * l * blocks(1008)
    print(f'{name}: queries, {sign} for a call of Sign and {key} for a key; growth of q-hat at most {100 * max(sign, key) / 2**e:.2f}%')
