#!/usr/bin/env python3
"""Core-SVP block sizes of the six sets, by the formulas of ../../shared/lattice_size.py.

ML-DSA-65 has 624 (LWE) and 638 (SIS) by the same file."""
import sys
from math import sqrt
from sets import *

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import lwe_block, sis_block_l2

print('set; Module-LWE, and with l_k one smaller; short vector of norm beta, and with one ring row fewer;')
print('short vector of norm B; of norm 1.46 sqrt(beta^2 + k) (Proposition 15); of norm 2 sqrt(B^2 + k) (Theorem 4)')
for i in SETS:
    d, k, l1, lk, l2, q = SETS[i][:6]
    B, Bs = MORE[i][3:5]
    beta = B + sqrt(k) * Bs
    sis = lambda bound, rows=l2: sis_block_l2(d * rows, d * (l1 + rows + 1), q, bound)
    print(i, '|', lwe_block(d * lk, d * l2, q, 1.0), lwe_block(d * (lk - 1), d * l2, q, 1.0),
          '|', sis(beta), sis(beta, l2 - 1),
          '|', sis(B), '|', sis(1.46 * sqrt(beta ** 2 + k)), '|', sis(2 * sqrt(B ** 2 + k)))
