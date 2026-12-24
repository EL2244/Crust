#!/usr/bin/env python3
# Single terms that Sections 5 to 7 of the page value: two terms of epsilon_u, the collision in cm after the guess,
# the depths of the two key searches, and the queries that an exact simulation of the oracles leaves room for.
from math import log2, pi

q, N, units = 63, 38, 3  # logarithms: queries, transactions, and units of time for a step
T = log2(2.0**q + 2.0 ** (N + 26) + 2.0**37) + units
print('T at q = 2^%d: 2^%.1f units; steps for an idle attacker: 2^%d' % (q, T, N + 26))

kem = 2 * (q + 1) - 164.8  # Lambda_1^2 cor, with the rate that FIPS 203 estimates for ML-KEM-768
print(
    'KEM term: 2^%.1f per address, 1/2 at 2^%.1f addresses; 10^9 accounts of 64 are 2^%.1f'
    % (kem, -1 - kem, log2(64e9))
)

N_F = 1 + 15 + 14  # two epochs of 2^15 blocks, with 2^14 inputs in each
print('last term of epsilon_u at N_F = 2^%d: 2^%.1f' % (N_F, 2 * T + 2 * N_F - 245))

t = log2(pi) + 128 + units  # two searches
for j in (456, 480):
    c = log2(4 / 3) + 3 * t - j
    print('collision on %d bits: 2^%.1f, and 2^%.1f with the weight 2^%d of the guess' % (j, c, c + N + 2, N + 2))

print('depth in calls: Seek 2^%.2f, Seek\' 2^%.2f' % (log2(pi / 2) + 128, log2(2 * 2**127.5 - 1)))

j, T_flat = 128, 73
print(
    'exact simulation at T = 2^%d, for an assumption up to time 2^%d: Q up to 2^%d'
    % (T_flat, j, min(j - T_flat, j // 2))
)
