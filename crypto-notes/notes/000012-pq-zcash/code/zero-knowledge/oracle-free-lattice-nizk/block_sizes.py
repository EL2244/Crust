#!/usr/bin/env python3
"""Core-SVP block sizes of the lattice instances in Theorems 1 and 2, at the prototype's parameters."""

import os
import sys
from math import log2, sqrt

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import core_svp, lwe_block, sis_block_l2

d, G, C, n4, beta = 8192, 256, 262139, 32256, 787
q, Q2, Q3 = 2**148.43, 2 ** (148.43 / 3), 2147483137
TERNARY = sqrt(2 / 3)


def lwe(n, m, modulus, secret, error):
    """A secret narrower than the error is rescaled, which amounts to dividing the modulus and the error by their ratio."""
    return lwe_block(n, m, modulus * secret / error, secret)


def show(name, n, modulus, b):
    print(
        '%-22s dimension %4d, modulus %5.1f bits: block size %d, core-SVP 2^%.0f classical, 2^%.0f quantum'
        % (name, n, log2(modulus), b, core_svp(b), core_svp(b, True)),
        flush=True,
    )


show('SIS', G, C, sis_block_l2(G, G + n4 + 1, C, beta))
# Instances with more than 2n samples are given 2n; the estimate's best choice is below that.
for name, n, m, modulus, secret, error in (
    ('eps_3', 6 * G, 12 * G, Q3, TERNARY, 3.2),
    ('eps_2', 11 * G, 22 * G, Q2, TERNARY, 3.2),
    ("eps'_v, eps_v, eps_1", d, 2 * d, q, TERNARY, 3.2),
    ('eps_T', d, d, q, TERNARY, 3.2),
    ('salt key', 12 * G, 12 * G, Q2, 3.2, 3.2),
    ('eps_R', d, 2 * d, q, 3.25, 3.25),
):
    show(name, n, modulus, lwe(n, m, modulus, secret, error))
