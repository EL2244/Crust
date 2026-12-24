#!/usr/bin/env python3
"""BKZ block sizes of the Gaussian sets by the core-SVP estimate (primal attack).

The key instance has dimension n = 256 * (rank of s) and is given up to 3n scalar samples.
The sender instance has dimension 256 * (rank of r) and n + 256 scalar samples.
The estimate sees a distribution only through its standard deviation."""
import os
import sys
from math import sqrt

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import lwe_block

# name, q, rank of s, rank of r, deviation of s, deviation of r (sqrt(eta/2) for a binomial)
SETS = (('L34', 65537, 3, 4, 23, 1),
        ('L35', 65537, 3, 5, 23, sqrt(1.5)),
        ('L24', 65537, 2, 4, 29, 1),
        ('L25', 65537, 2, 5, 29, sqrt(0.5)),
        ('L24a', 32257, 2, 4, 19, sqrt(0.5)))

for name, q, ks, kr, dev_s, dev_r in SETS:
    n = 256 * ks
    print(name, 'key', lwe_block(n, 3 * n, q, dev_s), 'sender', lwe_block(256 * kr, n + 256, q, dev_r))
print('key of L34 and L35 with up to 6n samples:', lwe_block(768, 6 * 768, 65537, 23))
print('key of rank 2 at q = 65537 and deviation 19:', lwe_block(512, 3 * 512, 65537, 19))
for ratio in 65537 / 29, 32257 / 19:
    print(f'dimension 384 at q / deviation = {ratio:.0f}:',
          ', '.join(f'deviation 2^{i} gives {lwe_block(384, 6 * 384, round(ratio * 2 ** i), 2 ** i)}' for i in range(5, 14)))
print('ML-DSA-87', lwe_block(1792, 2048, 8380417, sqrt(2)))
for name, k in ('ML-KEM-768', 3), ('ML-KEM-1024', 4):
    n = 256 * k
    print(name, 'key', lwe_block(n, n, 3329, 1), 'sender', lwe_block(n, n + 256, 3329, 1))
