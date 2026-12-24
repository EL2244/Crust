#!/usr/bin/env python3
"""BKZ block sizes of Section F, for the commitment key A and the digest key B.

Each problem is read as plain SIS in the Euclidean norm: first at the modulus p, and then
as the instance that the modulus-switch reduction reaches, with six times the rows. The
reduction turns a solver for the first into one for the second. So the first block size is
our estimate, and the second is what that lossy reduction guarantees under the same formula."""

import os, sys
from math import log2, sqrt

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import delta

p = 2**254 + 45560315531419706090280762371685220353
N = 2**17


def block(rows, q, beta):
    """Least block size b with log^2 beta >= 4 rows log q log delta(b)."""
    b = 50
    while log2(beta) ** 2 < 4 * rows * log2(q) * log2(delta(b)):
        b += 1
    return b


beta, q = 652 * sqrt(3.11e12), p ** (1 / 6)
print('ML-DSA-44, -65 and -87 have 423, 638 and 909. The switched modulus is 2^%.1f.' % log2(q))
print('In each row the first block size is our estimate. The second is the lower bound that a lossy')
print('security reduction, by modulus switching, guarantees under the same formula.')
for name, rank, degree, norm in (
    ('A', 4, 64, beta),
    ('A at rank 3', 3, 64, beta),
    ('B', 1, 32, sqrt(N)),
    ('B at degree 16', 1, 16, sqrt(N)),
    ('B on one commitment at a time', 1, 32, sqrt(N / 2)),
):
    rows = rank * degree
    switched = 1.5 * sqrt(2 * 6 * rows) * norm
    print(
        '%-30s norm 2^%.2f, block size %d; switched: norm 2^%.1f, block size %d'
        % (name + ':', log2(norm), block(rows, p, norm), log2(switched), block(6 * rows, q, switched))
    )
