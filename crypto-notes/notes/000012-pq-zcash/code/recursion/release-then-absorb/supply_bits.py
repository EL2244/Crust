#!/usr/bin/env python3
"""Bits under Theorems 27 and 28 and Proposition (independent reruns), and the size of the counters' ciphertext, in
Appendix B. The output is in supply_bits.out.

Bits are the x at which a term reaches 1/2 for an attacker of time T = 2^x."""

import os, sys
from math import ceil, log, log2, sqrt

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import lwe_block

V, h = 2**51, 30
N = 2**h

print('The term in kappa, at a = g = 1, V = 2^51, N = 2^30 and 32-byte commitments')
for name, factor in ('Theorem 27', V * N * N), ('Theorem 28', N * N):
    print(
        '  %s: bits %.1f at kappa = T^2 / 2^257, %.1f at (8/3) T^3 / 2^256'
        % (name, (256 - log2(factor)) / 2, (255 - log2(factor * 8 / 3)) / 3)
    )

print('Modes from two trees: log2 of the factor on eps_F, at a = g = 1, where eps holds 3 m eps_F')
pairs = 2 * N + 2 * N * N
first, second = 3 * V * pairs, 3 * (h + 1) * (2 * N + 2 * N * (h + 1) + 8 * N * N + pairs)
print('  Theorem 27 %.1f, Theorem 28 %.1f, saving %.1f' % (log2(first), log2(second), log2(first / second)))

print('Independent reruns: the last term at a = 2 and Adv_CR = (3T)^2 / 2^257')
bits = -1 - log2(3 * sqrt(2 * N / 2**257))
print('  bits %.1f, and %.1f with the factor Q = T' % (bits, bits / 2))

# The counters: Module-LWE of degree 256 with binomial entries in {0, 1, -1}, as in locator_size.py, and no rounding.
D, TARGET, COUNTERS = 256, 624, 51


def noise(k):
    """The bound on |e.r - s.e1 + e2| for every r, e1, e2. Each l1 bound fails with probability 2^-128."""
    l1 = k * D / 2 + sqrt(k * D * 128 * log(2) / 2)
    return ceil(2 * l1 + 1)


print('The counters of Theorem 28: least rank with LWE block size at least %d' % TARGET)
for height, low in (30, 18), (20, 13):
    for a in 2, 4:
        for k in range(low, low + 3):
            q = (2 * a * 2**height + 1) * (2 * 2**height * noise(k) + 1)
            b = lwe_block(k * D, (k + 1) * D, q, sqrt(0.5))
            if b >= TARGET:
                assert k > low
                print(
                    '  N = 2^%d, a = %d: rank %d, log2 q %.1f, block size %d, ciphertext %.1f kB'
                    % (height, a, k, log2(q), b, (k * D + COUNTERS) * ceil(log2(q)) / 8000)
                )
                break
