#!/usr/bin/env python3
"""A core-SVP estimate for the Module-LWE instance behind the hiding assumption of Section F.

For one column the unknowns are 26 blinder rows and 11 error rows. A proof shows 11 noisy ring equations (the
commitment) and at most 960 exact equations in the blinder rows (U_0, ..., U_4). Solving the exact ones for 960
unknowns leaves an LWE instance. The response is a hint, which narrows the width as in Kim, Lee, Seo and Song."""
import os
import sys
from math import log2, sqrt

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import ANCHOR, core_svp, lwe_block

D, Q = 128, 2 ** 48 - 3663
WIDTH, MASK_WIDTH, CAP_C = 100, 11000, 2000  # SG_BLIND = SG_ERR, SG_BLIND0 = SG_ERR0 and CAP_C of leaf.h
EXACT = 5 * 3 * 64

n, m = 26 * D - EXACT, 11 * D + EXACT
sigma = 1 / sqrt(2 * (1 / WIDTH ** 2 + CAP_C / MASK_WIDTH ** 2))
b = lwe_block(n, m, Q, sigma)
print('dimension %d, samples %d, deviation %.1f: block size %d, core-SVP 2^%.0f (ML-DSA-65: %d)'
      % (n, m, sigma, b, core_svp(b), ANCHOR['lwe']['ML-DSA-65']))

leaves, tries, queries = 4096, 11, 2 ** 64
print('%d leaves: hybrid factor 2^%.0f; programming q_1 after 2^64 quantum queries, (3/2) 11 n sqrt(Q) 2^-84 = 2^%.1f'
      % (leaves, log2(4 * leaves), log2(1.5 * tries * leaves * sqrt(queries)) - 84))
