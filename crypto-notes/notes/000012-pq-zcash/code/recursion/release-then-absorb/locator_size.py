#!/usr/bin/env python3
"""The size of the encrypted nullifier key under Theorem 27, in Appendix B. The output is in locator_size.out.

The scheme is Module-LWE encryption of 256 bits over Z_q[X]/(X^256+1), of rank k, as in ML-KEM. The ciphertext
keeps du bits of each coefficient of its vector and dv bits of its last polynomial. Key, randomness and noise are
centered binomial with parameter eta. Decryption must be right for every randomness and noise with entries in
[-eta, eta], so the key's l1 norms enter in full. We ask for the LWE block size 624 of ML-DSA-65."""

import os, sys
from math import comb, log, sqrt

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import lwe_block

D, TARGET = 256, 624


def l1_bound(n, eta):
    """A bound on the l1 norm of n entries that fails with probability 2^-128, by Hoeffding's inequality."""
    mean = sum(abs(x - eta) * comb(2 * eta, x) for x in range(2 * eta + 1)) / 4**eta
    return n * mean + eta * sqrt(n * 128 * log(2) / 2)


def least_q(k, eta, du, dv):
    """The least q with |e.r - s.(e1 + rounding) + e2 + rounding| < q/4 - 1, or None."""
    l1 = l1_bound(k * D, eta)
    # rounding to d bits moves by q / 2^(d+1) + 1/2
    room = 0.25 - l1 / 2 ** (du + 1) - 1 / 2 ** (dv + 1)
    return None if room <= 0 else int((2 * l1 * eta + l1 / 2 + eta + 1.5) / room) + 1


best = []
for k in range(3, 8):
    for eta in (1, 2, 3):
        for du in range(8, 18):
            for dv in range(2, 8):
                q = least_q(k, eta, du, dv)
                if q and q > 2**du:
                    best.append((D * (k * du + dv) // 8, k, eta, du, dv, q))
for size, k, eta, du, dv, q in sorted(best):
    b = lwe_block(k * D, (k + 1) * D, q, sqrt(eta / 2))
    if b >= TARGET:
        print(
            'rank %d, eta %d, du %d, dv %d, q at least %d, LWE block size %d, ciphertext %d bytes'
            % (k, eta, du, dv, q, b, size)
        )
        break
