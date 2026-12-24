# Classical bounds with ideal oracles. Each pair is log2 of the work at which a bound reaches 1/2 and 2^-20.
# cm: bytes of a note commitment. early, late: the extractor forks at the first or at the last challenge (Theorem 2 of
# ledger-theorem-no-oracle, Theorem 5 of ledger-theorem-extractor). shared queries, summed: with and without Lemma
# (budget).
# pairs: from collisions alone. six: all six safety events, with the signer S0. account tables: the signer SE.
# In the lines that start with seven digest lengths, P takes a work factor of 2^(n/2-1) on n bits, and C the whole
# birthday curve.
# levels read: log2 of the calls at which K+1 inputs with one digest are found with probability 1/2.
# Inputs: EW, the round errors of set W in bits; 126.9 and 127.9, the ideal bits of the signers S0 and SE.
import sys

sys.path[:0] = ['../../shared/flat-counts', '../../shared/ledger-readings']
from joint_set import *

print('types (A, k, bits at the points)', [(t['A'], t['k'], round(t['ep'][-1], 2)) for t in T + TI])
EW = [119.46, 125, 119.7, 120.7, 115.6, 113.2, 110.95]
W = dict(ty=[dict(ep=EW, l=63488)], b=B7, d=[472] * 7, K=[1] * 7, om=480, nb=512, kap=134, nm=254, late=(0,))
print(
    'W',
    two(W),
    'names 255',
    two(dict(W, nm=255)),
    'names 255, shared queries, cm 61',
    two(dict(W, nm=255, om=488, sh=1)),
)
A = dict(ty=T, b=B7, d=[472] * 7, K=[1] * 7, om=480, nb=512, kap=133, nm=255, sh=0, late=(0,))
cut = dict(d=[8 * v for v in [30] + [29] * 5 + [31]], K=[20] + [40] * 5 + [10], nb=496, kap=128, nf=256)
for om in (61, 60):
    for r, kw in (
        ('A', {}),
        ('U', dict(d=[320] * 7, K=[3] * 7)),
        ('U keyed', dict(d=[320] * 7, K=[3] * 7, nf=341)),
        ('U 36 B', dict(d=[288] * 7, K=[4] * 7)),
        ('C', cut),
    ):
        S = dict(A, om=8 * om, sh=1, **kw)
        p = dict(S, K=[1] * 7, nf=0, om=min(8 * om, S.get('nf', 512)))
        print(
            'cm',
            om,
            r,
            'early',
            two(S),
            'late',
            two(dict(S, late=(1,))),
            'late, nodes at 62 B',
            two(dict(S, late=(1,), nb=496)),
            'late, summed',
            two(dict(S, late=(1,), sh=0)),
            'pairs',
            two(p),
            two(dict(p, late=(1,))),
            'six',
            two(dict(S, late=(1,)), lambda x, S: six(x, S, 126.9)),
        )
for d in ([59] * 7, [58] + [57] * 6, [57] * 7, [56] * 7):
    S = dict(A, d=[8 * v for v in d])
    print(
        d,
        'early',
        two(S),
        'P',
        rdg(S, 'P'),
        'C',
        rdg(S, 'C'),
        'six',
        two(S, lambda x, S: six(x, S, 126.9)),
        'late',
        two(dict(S, late=(1,))),
    )
print('56 B, b_1..6 = 19, late', two(dict(A, d=[448] * 7, b=[19] * 6 + [20], sh=1, late=(1,))))
print(
    'levels read (bytes, K, lg)',
    [(d, K, round(Wm(8 * d, K) + 0.5, 1)) for d, K in ((40, 3), (36, 4), (30, 20), (29, 40), (31, 10))],
)
C = dict(A, sh=1, late=(1,), **cut)
print('C with account tables', two(dict(C, se=1), lambda x, S: six(x, S, 127.9)))
priv = (
    lambda x, S: pool(x, S)
    + 2 * P(x - Wp(S['nm']))
    + P(2 * x - 252)
    + P(2 * x - 255)
    + P(x - 128)
    + S.get('stale', 0) * P(2 * x - 255)
)
print(
    'privacy at 2^-20: W, A, U, C',
    [bits(S, 2**-20, priv) for S in (W, A, dict(A, d=[320] * 7, K=[3] * 7, nb=496, sh=1, late=(1,)), dict(C, stale=1))],
)
TW = [dict(ep=EW, A=18190, k=12960 + 2 * 1669 - 97, l=65536)]
print(
    'W at 40 B',
    [
        two(dict(ty=TW, b=B7, d=[320] * 7, K=[3] * 7, om=480, nb=nb, kap=134, nm=255, sh=1, late=(l,)))
        for l, nb in ((0, 512), (1, 512), (1, 496))
    ],
)
