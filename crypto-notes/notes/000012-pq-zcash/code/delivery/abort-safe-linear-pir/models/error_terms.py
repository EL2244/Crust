# The terms of Theorem 1 at the prototype's parameters, as base-2 logarithms, and the size of its lattice instance.
import os, sys
from math import log2, sqrt
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../shared'))
from lattice_size import core_svp, lwe_block

p, q = 61441, 9007198348607489
lam, nu = p ** -2.5, 2 ** -40.3   # J = 5; nu bounds the values in sessions.out
print('lambda: uniform, J = 5 %.1f | tensors, J = 6 %.1f | cubics, J = 2 %.1f' % (log2(lam), 3 * log2(2 / p), -3 * log2(p)))
print('lambda + 2 nu %.2f' % log2(lam + 2 * nu))
b = lwe_block(2048, 4096, q, 6.4)
print('Ring-LWE instance: block size %d, core-SVP %.1f classical, %.1f quantum' % (b, core_svp(b), core_svp(b, True)))

# Hypothesis: work W gives advantage (or squared advantage) at most W / 2^level, and epsilon is a sum of 2 to 16 advantages.
# A classical reduction makes four runs and pays 8 epsilon under the root (Lemma 2); a quantum one makes two and pays 4 epsilon (Lemma 6).
for server, level, runs, factor in (('classical', core_svp(b), 4, 8), ('classical', 128, 4, 8), ('quantum', core_svp(b, True), 2, 4)):
    for work in (64, 48):
        ratio, row = runs * 2.0 ** (work - level), []
        for adv in (ratio, sqrt(ratio)):
            row += [log2(2 * t * adv + sqrt(lam ** 2 + factor * t * adv) + 2 * nu) for t in (2, 16)]
        print('%s server, level %.1f, run 2^%d: advantage %.1f to %.1f | squared advantage %.1f to %.1f' % (server, level, work, *row))

print('absent keyword, 36 units: false position %.2f, false membership %.2f' % (log2(36 * 2 ** 19 / p ** 3), log2(36 / p ** 3)))
