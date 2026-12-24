#!/usr/bin/env python3
"""The figures at the end of Section 2: the norm bound of Lemma 2 at the ranges that the tie proves,
the refusal bound of Theorem 1(c), and the core-SVP block size of the assumed Ring-LWE instance."""

import os, sys
from math import exp, log2, pi, sqrt

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'shared'))
from lattice_size import lwe_block

n, p, q = 2048, 257, 2**53 - 25255935
Delta, n_hat = (q - 1) // p, 2 * n / pi + 1
N_D, N_D_TREE = 5e10, 5.4e10  # nonzero entries of the largest coded table for K up to 512, and for K = 2048
B0, Bd, Br, Bc = 4224, 1.012 * 2**16, 1.012 * 2**18, 1.127 * 2**21  # the tie's ranges


def beta(K, k):
    rest = B0 * n**1.5 * sqrt(K) + 2 * n_hat * Br * sqrt(K) + n_hat * sqrt(K * Br**2 + (K / k + 16) * Bc**2)
    return sqrt(2**14 * ((N_D if K <= 512 else N_D_TREE) + 5 * n**3 * K) + 8 * K * (n_hat * Bd) ** 2 + rest**2)


def row_norm(k, per_slot=2**38):
    """A bound on the norm of a row of Gamma with Build's digits: D and U, the ring digits, E on s, and E on the other secrets."""
    b0, bd, br, bc = 2**12, 2**16, 2**18, 2**21
    return sqrt(
        2**14 * (per_slot + 5 * n**3)
        + (4 * k + 4) * n * bd**2
        + (b0 * n**1.5 + sqrt(n) * (2 * br + bc)) ** 2
        + n * k * br**2
    )


def main():
    for K, k, extra in (384, 4, 0), (512, 8, 0), (2048, 8, 1):
        b = beta(K, k)
        # R' 4^-u is at most 2^-37, or 2^-38 on an epoch tree
        rounding = 2**14 * 2 ** -(37 + extra) + 20 * n**3 * 2**-64 + (k + 1) * n * 2**-42
        z = (0.4965 * Delta - q / 2**10) / sqrt((18.67 * b) ** 2 / (2 * pi) + q**2 * rounding / 12)
        print(
            'K %d, k %d: log2 beta %.2f, z %.2f, log2 refusal %.1f'
            % (K, k, log2(b), z, log2(2**-40 + 2 * K * n * exp(-z * z / 2)))
        )
    print(
        'a row of Gamma at k = 16: norm %.2e, and 0.0035 Delta - 128 is %.2f standard deviations of an entry of Gamma x'
        % (row_norm(16), (0.0035 * Delta - 128) / (25.6 * row_norm(16)))
    )
    b = lwe_block(n, 3 * n // 2, q, 6.4)
    print(
        'Ring-LWE at deviation 6.4: block size %d, core-SVP %.0f bits classical, %.0f quantum'
        % (b, 0.292 * b, 0.265 * b)
    )


if __name__ == '__main__':
    main()
