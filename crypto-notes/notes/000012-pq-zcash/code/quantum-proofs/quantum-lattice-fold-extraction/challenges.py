#!/usr/bin/env python3
"""Counts the challenges: 32 coefficients +-1 and 14 coefficients +-2, with operator norm at most 17."""

from math import comb, log2, sqrt
import numpy as np

d, ONES, TWOS, BOUND, BATCHES, SIZE = 64, 32, 14, 17, 64, 2**16
rng = np.random.default_rng(1)
# one root of each conjugate pair
roots = np.exp(1j * np.pi * np.outer(np.arange(d), 2 * np.arange(d // 2) + 1) / d)
sizes = np.array([1] * ONES + [2] * TWOS + [0] * (d - ONES - TWOS), dtype=float)

passed = 0
for _ in range(BATCHES):
    c = rng.permuted(np.tile(sizes, (SIZE, 1)), axis=1) * rng.choice((-1.0, 1.0), (SIZE, d))
    passed += int((np.abs(c @ roots).max(axis=1) <= BOUND).sum())

total, share = comb(d, ONES) * comb(d - ONES, TWOS) * 2 ** (ONES + TWOS), passed / (BATCHES * SIZE)
print('log2 candidates %.2f' % log2(total))
print(
    'share that passes %.4f +- %.4f, in %d samples'
    % (share, sqrt(share * (1 - share) / (BATCHES * SIZE)), BATCHES * SIZE)
)
print('log2 challenges %.2f' % log2(total * share))
