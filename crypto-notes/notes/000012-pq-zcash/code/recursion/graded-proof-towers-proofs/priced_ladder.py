# The tower's quantum bits with one price for each hash (BLAKE2b, BLAKE3, Keccak-f, in g0) and background calls at two
# or three passes of the in-place circuits
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../shared/tower-ladder'))
from tower_ladder import bits, amp, log2

SC = lambda x: dict(G=-log2(x[0]), B=-log2(x[1]), H=-log2(x[1]), K=-log2(x[2]))
N, Q4 = map(SC, ((0.75, 0.75, 0.9), (0.25,) * 3))
# E2: two passes of the circuits of cipher_circuits.py; E3: three passes, at the upper bounds of cipher_counts.py
E2 = dict(G=2 * 170304 + 1024, B=2 * 49168 + 512, K=2 * 208320 + 1600)
E3 = dict(G=522240, B=153600, K=634560)
E2['H'] = E2['B']
E3['H'] = E3['B']


def tab(**k):
    for h in (0, 1):
        for ci in (0, 1):
            print(' hist', h, 'cipher', ci, [[bits(d, h, ci, x, **k) for x in (N, Q4)] for d in (1, 2, 3)])
        print('  floor', [['%.2f' % log2(amp(30, d, h, 1, x, **k)) for x in (N, Q4)] for d in (1, 2, 3)])


print('depths 1, 2, 3; prices (.75,.75,.9) and 1/4')
tab()
print('two shapes')
tab(k2=1)
print('e = two passes')
tab(em=E2)
print('e = three passes')
tab(em=E3)
