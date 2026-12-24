# Commitments of 61 bytes: classical cells with an early and a late fork, on 2^16 points and beside types on 2^17.
import sys

sys.path[:0] = ['../../shared/flat-counts', '../../shared/ledger-readings']
from joint_set import *

ep = [119.5, 125, 119.7, 120.7, 115.6, 116, 111.5]
T17 = T + [dict(ep=ep, A=16232, k=8 * 1614 - 68, l=131072)]
for nm, ty in (('2^16', T), ('+2^17', T17)):
    for r, d, K, kw in (
        ('A', [59] * 7, [1] * 7, {}),
        ('A 57 B', [57] * 7, [1] * 7, {}),
        ('U', [40] * 7, [3] * 7, {}),
        ('U keyed', [40] * 7, [3] * 7, dict(nf=341)),
        ('C', [30] + [29] * 5 + [31], [20] + [40] * 5 + [10], dict(nf=256, nb=496, kap=128)),
        ('C d_1 32', [32] + [29] * 5 + [31], [8] + [40] * 5 + [10], dict(nf=256, nb=496, kap=128)),
    ):
        S = dict(dict(ty=ty, b=B7, d=[8 * v for v in d], K=K, om=488, nb=512, kap=133, nm=255, sh=1), **kw)
        print(nm, r, 'early', two(dict(S, late=(0,))), 'late', two(dict(S, late=(1,))))
