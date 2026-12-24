"""Core-SVP block sizes of the Module-LWE instances: degree 256, rank r, modulus about 2^(4.3r+2), width 3.19.

The estimate is for the primal attack, with up to twice as many samples as the secret's dimension,
and with the largest number of samples that Theorems 1 and 2 use at each rank."""

import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../shared'))
from lattice_size import lwe_block

# N' = (L + 7) r + B + 1 for the laconic sets and (L + 6) r + 14 w for the batch sets
for r, most in ((9, (4 + 6) * 9 + 28), (10, (29 + 7) * 10 + 2), (11, (29 + 7) * 11 + 31)):
    n, lq = 256 * r, 4.3 * r + 2
    print(
        'rank %d: log2 q %.1f, block size %d with %d ring samples and %d with %d (ML-DSA-65: 624)'
        % (r, lq, lwe_block(n, 2 * n, 2**lq, 3.19), 2 * r, lwe_block(n, 256 * most, 2**lq, 3.19), most)
    )
