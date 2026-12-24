#!/usr/bin/env python3
"""Core-SVP block sizes of the three sets, by the formulas of ../../shared/lattice_size.py.

SelfTargetMSIS is sized as a short vector of norm beta in the kernel of (A, I, t).
The next two figures are for the Module-SIS instances of Theorem 3 and of the Corollary.
The last line gives the classical cost 0.292 b at beta, and the queries Q at which sqrt(Q * Q / 2^(0.292 b))
reaches 1 at the Corollary's block size, both as base-2 logarithms."""
import os
import sys
from math import sqrt

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import lwe_block, sis_block_l2

# set: d, l1, l2, k, q, B, B_s
SETS = {'I': (128, 9, 7, 31, 319733, 57750, 5415),
        'II': (128, 9, 8, 31, 288733, 91550, 9475),
        'III': (256, 5, 4, 60, 464413, 146000, 10925)}

print('ML-DSA-65, from the Dilithium specification: LWE 624, SIS 638, SIS for strong unforgeability 602')
for name, (d, l1, l2, k, q, B, Bs) in SETS.items():
    n, m, beta = l2 * d, (l1 + l2) * d, B + sqrt(k) * Bs
    print('set %s (beta/q = %.2f)' % (name, beta / q))
    print(' Module-LWE:', lwe_block(l1 * d, n, q, 1))
    st, cor = sis_block_l2(n, m + d, q, beta), sis_block_l2(n, m + d, q, 2 * sqrt(beta ** 2 + k))
    print(' short vector at beta (Theorem 2):', st)
    print(' Module-SIS at 2B (Theorem 3):', sis_block_l2(n, m, q, 2 * B))
    print(' Module-SIS at 2 sqrt(beta^2 + k) (Corollary):', cor)
    print(' classical cost at beta; queries that void the Corollary: %.1f; %.1f' % (0.292 * st, 0.146 * cor))
