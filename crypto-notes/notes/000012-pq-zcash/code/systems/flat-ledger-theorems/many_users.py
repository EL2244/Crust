#!/usr/bin/env python3
"""The terms that count users (Section 9), and a wallet's work beside its bytes (Section 8).

Usage: python3 many_users.py"""

from math import log2 as lg

T = 112
COR = (138.8, 164.8, 174.8)  # failure rates of FIPS 203 for ML-KEM-512, -768 and -1024
print('lg del at T = 2^112:', *('%.1f' % (T - c) for c in COR))
print('UJ del with ML-KEM-512 and 2^26 addresses: %.2f' % 2 ** (26 + T - COR[0]))
print('U euf, at euf = T 2^-128 and U = 2^30, reaches 1/2 at lg T = %d' % (128 - 1 - 30))
tag = lg(8 * 5) - 106  # a Poly1305 tag on five blocks (S8)
print('lg forged tag a try: %.1f; N T times it, at N = 2^30, reaches 1/2 at lg T = %.1f' % (tag, -tag - 1 - 30))
print('lg T sp at T = 2^112, t_D = 128: %d' % (T - 128))

# 910 payments a block, 1,152 blocks a day, epochs of 2^15 blocks, one entry and two names a payment.
day, E, days = 910 * 1152, 2**15, 3652
print('entries a day: %d; years for 2^30 entries: %.1f' % (day, 2**30 / day / 365.25))
print('hash calls for an epoch tree, millions: %.1f' % (2 * (2 * 910 * E / 3) / 1e6))  # as in wallet_reads.py
print('restore in year 10: %.1f billion entries, %d trees' % (day * days / 1e9, days * 1152 // E))
# 0.282 ms a payment at K = 128 (shared/keccak-block-proof/times.out)
print('checking the proofs, days of one core: %.1f' % (day * days * 0.282e-3 / 86400))
