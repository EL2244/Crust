"""Theorem 4(b) and (c) in numbers (F.3), at h = 2^20 adverts and time T. Values are logarithms to base 2."""

import os
import sys
from math import log2, sqrt

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import core_svp, lwe_block

H = 20


def root(a, b):
    """log2 of the T at which a x^2 + b x = 1, for x = T / 2^128."""
    return 128 + log2((sqrt(b * b + 4 * a) - b) / (2 * a))


print('PRFs under 256-bit keys: T times %.1f' % (log2(2 * 2**H + 4**H) - 256))
print('generator, generic bound: (b) reaches 1 at %.1f' % (128 - H - 1))
# eps_0 = 2 x^2, eps_G = x, and eps_0 + eps_V adds 2 x^2 + 2.001 x in (c)
print('generator as a random function: (b) reaches 1 at %.1f, (c) at %.1f' % (root(6, 4), root(8, 6.001)))
for name, k, eta, failure in (('1024', 4, 2, -174.8), ('768', 3, 2, -164.8), ('512', 2, 3, -138.8)):
    b = lwe_block(256 * k, 256 * k, 3329, sqrt(eta / 2))
    print(
        'ML-KEM-%s: h^2 delta %.1f; block size %d; Module-LWE term reaches 1 at %.1f, failure term at %.1f'
        % (name, 2 * H + failure, b, core_svp(b) - 2 * H, -failure - 2 * H)
    )
