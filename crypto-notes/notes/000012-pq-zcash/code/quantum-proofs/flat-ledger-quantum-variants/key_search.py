#!/usr/bin/env python3
# Grover's search for one key as a yardstick: t queries find a key of k bits with probability sin^2(2t 2^(-k/2)).
from math import asin, log2, sin, sqrt

success = lambda log_t, k: sin(2.0 ** (1 + log_t - k / 2)) ** 2
queries = lambda p, k: log2(asin(sqrt(p))) + k / 2 - 1

levels = (1, 10, 20)
grover = [round(queries(2.0**-l, 128), 1) for l in levels]
print('128-bit key, log2 of the queries for 1/2, 2^-10, 2^-20:', *grover)
for name, row in (('row 1', (63.3, 56.0, 44.3)), ('row 2', (63.3, 58.5, 52.2))):  # from digits.out of set W
    print(name, 'less these:', *('%.1f' % (a - b) for a, b in zip(row, grover)))

# The forger has 2^26 steps for each transaction, and a call of SHAKE takes two steps.
for N, k in ((38, 128), (34, 128), (38, 192)):
    p = success(N + 26 - 1, k)
    print('2^%d transactions, 2^%d calls, seed of %d bits: success %.2g = 2^%.1f' % (N, N + 25, k, p, log2(p)))

kem = 2 * (63 + 1) - 164.8  # Section S8, with the rate that FIPS 203 estimates for ML-KEM-768
print('KEM term at 2^63 queries: 2^%.1f per address, 1/2 at 2^%.1f addresses' % (kem, -1 - kem))
