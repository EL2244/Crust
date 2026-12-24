#!/usr/bin/env python3
"""Lower bounds on the cost of Theorem 18 with the scheme of Theorem 49 (Section 9 of the page).

One gate under encryption runs Boot three times. Each run fills q n_s entries, each with (lambda + 1) kappa additions
modulo q. Psi contains at least n_s such gates, which bounds M, and the verifier evaluates Psi under encryption.
The predicate, the decider and the batch argument are left out.
The block size is that of the primal attack on plain LWE with noise of deviation sqrt(lambda)."""

import os
import sys
from math import log2, sqrt

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import core_svp, lwe_block


def modulus_bits(lam):
    """The least w with 2^w > 4 B_out (Definition 40)."""
    w = 1
    while 2**w <= 4 * 2 * (lam * w) * ((lam + 1) * w) * w * (2 * lam):
        w += 1
    return w


print('All costs are logarithms to base 2. A block size of 50 means at most 50.')
print('lambda   w  key bytes    N_g      M  verify  block  classical  quantum')
for lam in 128, 2760, 3200, 3300, 3500, 3600:
    w = modulus_bits(lam)
    q, kappa, n_s = 2**w, (lam + 1) * w, lam * w
    key = n_s * (lam + 1) * kappa * w / 8
    gate = 3 * n_s * q * (lam + 1) * kappa
    b = lwe_block(lam, 4 * lam, q, sqrt(lam))
    print(
        '%6d %3d %10.2e %6.1f %6.1f %7.1f %6d %10.1f %8.1f'
        % (lam, w, key, log2(gate), log2(n_s * gate), log2(n_s * gate**2), b, core_svp(b), core_svp(b, True))
    )
