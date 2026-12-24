#!/usr/bin/env python3
"""Searches the dimensions of the two commitments for the fewest bits, at the target block size.

A choice is sized by all that the verifier reads, at k = K for the fresh commitment and at k = K = 2 for the early
one. Moduli are real numbers here. The search lists the shortest choices down to the one in use, which has a star,
and two more."""
from itertools import product
from math import exp, log2, sqrt
from scheme import SETS, Scheme, least_real
from sizes import totals
from lattice_size import shape


def resists(n, m, q, sigma, b):
    """True if the primal attack of lwe_block fails at block size b."""
    return n + m > b and not any(sigma * sqrt(b) <= exp(shape(q, k, n, b)[2][n + k - b])
                                 for k in range(m, max(b - n, 0), -max(1, m // 256)))


def show(title, schemes, which, used):
    print(' ', title)
    left = None
    for bits, dims, s in sorted((totals(s, s.K)[3], dims, s) for dims, s in schemes):
        if resists(*s.instance(which), s.target - 1):
            block = s.block(which)
            print('   %s %s: modulus of %.1f bits, block size %d, %.2f kB'
                  % ('*' if dims == used else ' ', dims, log2((s.q1, s.q2)[which]), block, bits / 8000), flush=True)
            left = 2 if dims == used else left and left - 1
            if left == 0:
                return


for name, P in SETS.items():
    print(name)
    show('early commitment (rank, rows, bits dropped)',
         [(x, Scheme(name, 2, early=x[:2], drop=x[2], modulus=least_real))
          for x in product(range(4, 13), range(6, 30), range(7, 13))],
         0, P['early'] + (9,))
    for K in (2, 5, 16):
        show('fresh commitment at K = %d (rank, rows, bits dropped)' % K,
             [(x, Scheme(name, K, fresh=x, modulus=least_real))
              for x in product(range(5, 14), range(6, 30), range(3, 10))],
             1, P['fresh'][K])
