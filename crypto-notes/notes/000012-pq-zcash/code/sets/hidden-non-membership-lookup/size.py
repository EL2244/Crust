"""Primal block size of the Module-LWE instance (51-bit modulus, width 3.19) by the core-SVP estimate,
at total dimension 3072 and at one rank less, for degrees 256 and 1024.

The estimate takes the best number of samples up to twice the dimension. The best is close to the dimension itself,
so allowing more samples does not lower the result."""

import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../shared'))
from lattice_size import lwe_block, ANCHOR

for d, r in ((256, 12), (1024, 3), (256, 11), (1024, 2)):
    print('degree %d, rank %d: block size %d' % (d, r, lwe_block(d * r, 2 * d * r, 2**51, 3.19)))
print('ML-DSA-65: block size %d' % ANCHOR['lwe']['ML-DSA-65'])
