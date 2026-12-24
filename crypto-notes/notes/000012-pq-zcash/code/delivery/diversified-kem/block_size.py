# core-SVP block sizes of the two Module-LWE instances, by the primal formula of shared/lattice_size.py; output in block_size.out
# That formula takes one standard deviation for secret and error. We scale the narrower secret up to the error
# (Bai and Galbraith, ePrint 2013/839), which is the same as dividing the modulus by the ratio of the two.
import os, sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from math import sqrt
from lattice_size import lwe_block

q, n, secret = 2 ** 32, 1024, 4
for name, error in (('the scheme (error width 2^17.503)', sqrt(2048 * (1 + 2 ** 8 + 2 ** 16 + 2 ** 24))),
                    ('key-shaped errors (error width 26)', 26)):
    for ring_samples in 5, 12:
        print('%s, %d ring samples: block size %d' % (name, ring_samples, lwe_block(n, 256 * ring_samples, q * secret / error, secret)))
