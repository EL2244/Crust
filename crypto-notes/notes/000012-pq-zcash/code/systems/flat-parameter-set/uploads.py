# Size of a wallet proof in kB at K = 128, 256, 512 epochs, by set and signer. Then come the hash calls of Check and
# Tie, the 64-bit words ("places") that a block proof commits for them, the prover's encoded table in MB, and the
# tuple's mu.
# Two variants of set A are counted beside it. "six rounds" is a wallet proof with six challenges in place of seven:
# its sumcheck has two variables, the first over 256 points. "56-58 B" has digests of that length, fewer opened points
# and no encrypted witness. Set U with unkeyed trees uploads as much as set A.
import sys

sys.path[:0] = ['../../shared/flat-counts', '../../shared/ledger-readings']
from joint_set import *

opt.grid = whole
# inputs: blocks, masked signature bytes, key bytes
# fmt: off
SG = {
    '128f': (13, 17088, 64), '128s': (5, 7856, 64), 'ML-DSA-44': (1, 2464, 0), 'ML-DSA-44 +1': (2, 2464, 0),
    'ML-DSA-65': (2, 3440, 0), 'ML-DSA-65 +1': (3, 3440, 0), 'ML-DSA-87': (2, 4800, 0), 'ML-DSA-87 +1': (3, 4800, 0),
    'S0': (2, 18384, 80), 'A18': (2, 21680, 82), 'S18': (3, 23036, 82),
}
# fmt: on
# circuit positions per read, -log2 eps_7, port bytes, encrypted witness (1 or 0), options
RW = {
    'A': (23, 111.5, 1088, 1, {}),
    'A six rounds, first axis 256': (23, 111.5, 1088, 1, dict(two=1)),
    'A 56-58 B': (23, 108.7, 416, 0, dict(nb=62)),
    'U keyed': (16, 111.5, 1088, 1, {}),
    'C': (14, 111.5, 416, 0, dict(nb=62)),
}
for nm, (pr, E7, po, c6, kw) in RW.items():
    for g, (b, ct, ex) in SG.items():
        o = [lv(K, pr, b, ct, E7, po=po + ex * c6, E1=119.5, nx=32, **kw) for K in (128, 256, 512)]
        print(
            nm,
            g,
            [round(x['body'] / 1e3, 1) for x in o],
            'calls',
            [x['calls'] + ceil(x['t'] / 8) for x in o],
            'places',
            [x['places'] for x in o],
            'MB',
            [x['code'] for x in o],
            'mu',
            [x['mu'] for x in o],
            flush=True,
        )
