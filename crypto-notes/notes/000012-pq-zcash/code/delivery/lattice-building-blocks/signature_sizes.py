#!/usr/bin/env python3
"""Sizes of the tree and ladder signatures, from the radii of Appendix A, as base-2 logarithms of bits.

The PRF is SHAKE256 on the key, the path and a counter, which fit in one block: one Keccak-f[1600] call
for each 1,088 bits of a pad, all side by side. Depth counts two-input gates, and negation is free."""
import os
import sys
from math import ceil, log2

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import ANCHOR, delta

LAM, D, KAPPA = 128, 256, 256       # flooding parameter, bits in a tag, bits in a PRF key
BLOCK = ANCHOR['sis']['ML-DSA-65']
ROWS = 1 / (4 * log2(delta(BLOCK)))  # SIS at this block size has n = ROWS * log2(q), for a norm bound near q
PRF = 24 * (4 + 2)                  # a round: theta XORs 11 bits (4 levels), chi is an AND and an XOR


def modular_sum(log_terms, log_q):
    """Depth of adding 2^log_terms constants, each selected by a bit, and reducing modulo q."""
    def carry_save(log_count):      # 3 levels for each layer of full adders, down to two numbers
        return 3 * ceil((log_count - 1) / log2(1.5))
    add = 2 * ceil(log2(log_q + log_terms)) + 2             # parallel-prefix adder
    fold = carry_save(log2(log_terms + 1))                  # the bits above log2(q) again select constants
    pick = 3 + add + 2 + ceil(log2(log_terms + 1))          # subtract each small multiple of q, keep the right one
    return carry_save(log_terms) + add + fold + pick


def solve(depth, log_norm):
    """Find log2(q), log2(w) and the depth when q is about the norm of an opening."""
    log_q = 1000
    for _ in range(100):
        lw = log2(ROWS * log_q ** 2)
        d = depth(lw, log_q)
        log_q = log_norm(lw, d)
    return log_q, lw, d


print('SIS sized for block size %d; depth of the PRF %d' % (BLOCK, PRF))
la = log2(D + 2)                    # a is about (D+2) w
for name, depth in (('PRF alone', lambda lw, lq: PRF),
                    # an AND with the path bits, the images of two pads of a entries, then U_0 + A Z
                    ('whole circuit', lambda lw, lq: PRF + 1 + modular_sum(2 + la + lw + log2(lq), lq) + modular_sum(lw, lq))):
    # eta = w (2w)^depth, Gamma = kappa w eta, and b_1 = 2 (2^lambda a)^2 D Gamma
    log_q, lw, d = solve(depth, lambda lw, d: 1 + 2 * (LAM + la + lw) + log2(D * KAPPA) + 2 * lw + d * (lw + 1))
    signature = la + lw + log2(log_q)
    # D circuits, each of about w gates for every bit of a pad, at w^3 bit operations per gate
    work = log2(D) + signature + 4 * lw
    print('tree,   %-13s depth %4d: log2(q) %6d, signature %.1f, c %.1f, the E_j %.1f, operations to sign %.1f'
          % (name, d, log_q, signature, lw, log2((D - 1) * KAPPA) + 2 * lw, work))
for name, depth in (('PRF alone', lambda lw, lq: PRF),
                    # the images of pads of 2w entries, then the digest, a sum of 2 w^2 matrices
                    ('whole circuit', lambda lw, lq: PRF + modular_sum(1 + lw + log2(lq), lq) + modular_sum(1 + 2 * lw, lq))):
    # s = 2^lambda (2w) w (kappa w eta), and b_1 = 2 s w^D
    log_q, lw, d = solve(depth, lambda lw, d: 2 + LAM + log2(KAPPA) + (4 + D) * lw + d * (lw + 1))
    # D rungs of 4 w^3 columns; the key is dominated by the D - 1 matrices E_j
    aggregate, key = log2(4 * D) + 3 * lw + log2(log_q), log2((D - 1) * KAPPA) + 2 * lw
    print('ladder, %-13s depth %4d: log2(q) %6d, aggregate %.1f, key %.1f' % (name, d, log_q, aggregate, key))
print('flooding term 8TD 2^-lambda of the tree at T = 2^64 signatures: 2^%.0f' % (log2(8 * D) + 64 - LAM))
