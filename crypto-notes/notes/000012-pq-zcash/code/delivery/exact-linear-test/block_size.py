# Core-SVP block size of the primal attack on the page's instance: n = 2048, q = 2^27, ternary secret, error deviation
# 3.19, and on the session instance of Appendix D, whose modulus is the prime 63 * 2^21 + 1.
import os, sys
from math import sqrt

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import lwe_block, ANCHOR

n, q, secret, error = 2048, 2**27, sqrt(2 / 3), 3.19
# The estimate takes one deviation for secret and error, so the modulus is scaled by their ratio.
print(
    'block size',
    lwe_block(n, 2 * n, q * secret / error, secret),
    'against',
    ANCHOR['lwe']['ML-DSA-87'],
    'for ML-DSA-87',
)
print('session instance: block size', lwe_block(n, 2 * n, (63 * 2**21 + 1) * secret / error, secret))
