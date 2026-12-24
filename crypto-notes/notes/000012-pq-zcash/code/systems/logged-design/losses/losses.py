"""Single terms of the bounds, each set against the work T.  Usage: python3 losses.py > losses.out"""

import os, sys
from math import sqrt

sys.path.insert(1, os.path.dirname(os.path.abspath(__file__)) + '/../../../shared')
from lattice_size import core_svp, lwe_block

# (name, dimension, deviation of the key's secret and error, log2 of the failure rate in FIPS 203)
SETS = (('ML-KEM-512', 512, sqrt(1.5), -138.8), ('ML-KEM-768', 768, 1, -164.8), ('ML-KEM-1024', 1024, 1, -174.8))

print('2^30 keys times T/2^128 (16-byte seeds, or a forger of SLH-DSA-SHA2-128f): 1/2 at %d bits' % (128 - 30 - 1))

print('\nprivacy: 2^73 T over the core-SVP cost of the KEM')
for name, n, sigma, _ in SETS:
    b = lwe_block(n, n, 3329, sigma)
    cost = core_svp(b)
    print('  %-11s block size %d, cost 2^%.1f, 1/2 at %.1f bits' % (name, b, cost, cost - 73 - 1))

print('\nlost outputs of shared accounts: log2 of T^2 cor')
for t in (68, 78, 83):
    print('  T = 2^%d:' % t, ', '.join('%s %.1f' % (name, 2 * t + cor) for name, _, _, cor in SETS))
