#!/usr/bin/env python3
"""Lower bounds on the proof length and the reduction's loss in Theorem A1 (Section 8 of the page).

An array has T = 2^delta positions, one for each wire of Sec and of Ver. Two groups of wires bound T from below:
  k  the wires that hold the secrets k, which list the cell secrets S_1, ..., S_L;
  W  the bits of the matrices W_j, which are constants of Ver.
Both groups grow with delta, so we take the least delta with 2^delta at least the group's size.
The batch argument and all other wires are left out, so every figure is a lower bound.

The last lines give the core-SVP block size of the primal attack on base LWE, for noise of deviation sqrt(lambda)."""
import os
import sys
from math import log2, sqrt

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import ANCHOR, lwe_block

FLOOR = 50  # the least block size that lwe_block reports


def modulus_bits(lam):
    """The least w with 2^w > 8 n_s kappa w B (Section 2)."""
    w = 1
    while 2 ** w <= 8 * (lam * w) * ((lam + 1) * w) * w * (2 * lam):
        w += 1
    return w


def ranks(lam, delta):
    """Bits in the secrets, in the matrices W_j, in one cell of each rank together, and in a cell of rank 1."""
    L = lam
    kappa = (lam + 1) * modulus_bits(lam)
    lam_a = L * delta * kappa
    lam_b = 25 * L * L * lam_a
    w_b = modulus_bits(lam_b)
    kappa_a = (lam_a + 1) * modulus_bits(lam_a)
    secrets = matrices = cells = 0
    n = 1  # n_{L+1}
    for _ in range(L):  # ranks L, ..., 1
        l = 1 + delta * kappa + n
        secrets += l * lam_b * w_b
        matrices += l * (lam_b + l) * kappa_a * w_b
        shifts = -(-l // (L * w_b))
        n = lam_b * w_b + shifts * w_b + l
        cells += n
    return {'k': secrets, 'W': matrices, 'cells': cells, 'n1': n}


def bounds(lam, group):
    delta = 1
    while 2 ** delta < ranks(lam, delta)[group]:
        delta += 1
    r = ranks(lam, delta)
    n_hash = 1 << r['n1'].bit_length()  # the least power of 2 above n_1
    return {'delta': delta,
            'n1': log2(r['n1']),
            'proof': 1 + delta + log2(r['cells']),  # two objects of T cells at each rank
            'loss': delta + log2(n_hash * (2 * log2(n_hash) + 1))}  # T n_H (2 log n_H + 1)


def block_size(lam):
    return lwe_block(lam, 4 * lam, 2 ** modulus_bits(lam), sqrt(lam))


def least_dimension(b):
    """The least multiple of 8 at which base LWE has block size at least b, found in steps of 64 and then of 8."""
    lam = 64
    while block_size(lam) < b:
        lam += 64
    while block_size(lam - 8) >= b:
        lam -= 8
    return lam


if __name__ == '__main__':
    target = ANCHOR['lwe']['ML-DSA-65']
    hard = least_dimension(target)
    print('lambda    w  group  delta  log2 n_1  log2 proof  log2 loss')
    for lam in 128, 256, hard:
        for group in 'k', 'W':
            r = bounds(lam, group)
            print(f"{lam:6} {modulus_bits(lam):4}  {group:5} {r['delta']:6} {r['n1']:9.2f} {r['proof']:11.2f} {r['loss']:10.2f}")
    print()
    for lam in 128, 256, hard:
        b = block_size(lam)
        print(f"base LWE at lambda = {lam}: block size {'at most ' if b == FLOOR else ''}{b}")
    print(f'lambda = {hard} is the least multiple of 8 with block size at least {target} (ML-DSA-65)')
