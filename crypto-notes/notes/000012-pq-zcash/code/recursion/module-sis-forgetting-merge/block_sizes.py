#!/usr/bin/env python3
"""BKZ block sizes and core-SVP costs for the four Module-SIS instances of Section A.

Both measures use the root Hermite factor and ignore module structure. For A and A' the target is the
Euclidean norm bound. For the ternary instances B2 and B3 it is length sqrt(n) in some sub-dimension n.
That covers lattice reduction only, and a vector of that length need not be ternary.

Wagner's algorithm finds ternary vectors directly. Merging 2^a lists of 2^s entries clears (a+1)s bits. The first
count puts the lists on disjoint blocks of columns. The second is the count with Gaussian entries of
../../commitments/lattice-value-commitment/wagner.py, which favors the attacker."""

import os
import sys
from math import log2

sys.dont_write_bytecode = True
CODE = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..')
sys.path[:0] = [os.path.join(CODE, 'shared'), os.path.join(CODE, 'commitments', 'lattice-value-commitment')]
from lattice_size import ANCHOR, core_svp, delta, sis_rows
from wagner import fits_gaussian, least_list

D, Q = 128, 2**48 - 3663


def euclidean(rank, norm):
    return next(b for b in range(50, 4000) if sis_rows(Q, norm, b) >= rank * D)


def ternary(rank, width):
    h = rank * D
    best = max((log2(n) / 2 - h * log2(251) / n) / n for n in range(h, width * D + 1))
    return next(b for b in range(50, 4000) if log2(delta(b)) <= best)


for name, b in (
    ("A   rank 8, norm 2^30.0", euclidean(8, 2**30.0)),
    ("A'  rank 3, norm 2^18.4", euclidean(3, 2**18.4)),
    ("B2  rank 2, ternary", ternary(2, 576)),
    ("B3  rank 1, ternary", ternary(1, 16)),
    ("ML-DSA-65 (specification)", ANCHOR['sis']['ML-DSA-65']),
):
    print('%-26s block size %4d  core-SVP 2^%.0f' % (name, b, core_svp(b)))

levels, need = 9, 2 * D * log2(251)
block, size = 576 * D >> levels, need / (levels + 1)
assert block * log2(3) >= size  # a block has enough ternary vectors for its list
print(
    'Wagner on disjoint blocks, B2: %.0f bits, 2^%d lists of 2^%.1f entries on %d columns each, 2^%.1f in all'
    % (need, levels, size, block, size + levels)
)
for name, rank, width in (('B2', 2, 576), ('B3', 1, 16)):
    s, a = least_list(rank * D, width * D, 1, fits_gaussian, 0, 251)
    print('Wagner with Gaussian entries, %s: lists of 2^%d entries at %d levels' % (name, s, a))
