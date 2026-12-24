# Graded bits and floors. t2 = 1: tables with binary search; 0: sorted buckets
from loads import *

for t2 in (1, 0):
    print(
        '== tables:',
        ('sorted buckets', 'binary search')[t2],
        '; hash, e=g, e counted; ranges: e=g low-high (floor) counted low',
    )
    for nm, b in (('500 x8', L(8)), ('500 x32', L(32)), ('6000 x2', F(2))):
        for e in (S(), A(), dict(S(), top=0), dict(A(), top=0)):
            print(nm, r3(**e, **b, t2=t2))
    for n in (2, 8, 32, 64):
        four('500 x%d' % n, dict(L(n), t2=t2))
    for n in (2, 4, 8, 32):
        four('6000 x%d' % n, dict(F(n), t2=t2))
    b = dict(L(8), t2=t2)
    for w in (35, 36, 37, 38):
        four('worked headers %d' % w, dict(b, W=w))
        four('worked headers, 32 closes, %d' % w, dict(L(32), t2=t2, W=w))
    print(
        'bound at 2^30,46,52,56',
        [
            [round(G.flo(2, T=x, **e, **k), 1) for x in (30, 46, 52, 56)]
            for k in (b, dict(L(32), t2=t2), dict(F(2), t2=t2))
            for e in (S(), dict(S(), top=0))
        ],
    )
    for nm, k in (
        ('mined', dict(b, W=None)),
        ('mined 32', dict(L(32), t2=t2, W=None)),
        ('leaf tickets', dict(b, **CT)),
        ('no relay', dict(b, Pt=None)),
        ('nonce search cap', dict(b, ln=256)),
        ('2^10 remakes', dict(b, rp=1024)),
        ('success 1/2', dict(b, tgt=0.5)),
    ):
        four(nm, k)
    four('leaf 138', b, 138)
    four('leaf 140', b, 140)
    four('history 140, signer 127', b, 136, 140, 127)
    four('history 160, signer 127', b, 136, 160, 127)
    four('history 152, signer 148', b, 136, 152, 148)
    four('history 156, signer 160', b, 136, 156, 160)
    for c, s, m in ((0, 0.152, 1), (1, 2, 1), (1, 2, 0)):
        for e in (S(), A(), dict(S(), top=0)):
            i = []
            G.bits(c, s, m, info=i, **e, **b)
            print(i)
