"""Compressions in the segment relation with binary trees, by claim slots, outputs and class, without and with the signature check."""

from common import *

for nm, C, mp in (('P1', CNT, (22, 9, 8)), ('P2', prim.CNT2, (38, 10, 7))):
    setup([2, 4, 8], 1, 1, 2)
    P.DJ, P.DMAX = [33] * 3, 40
    P.MK, P.MA, P.MH = mp
    P.FAST = True
    P.KAPPA = 3
    L = Ledger()
    a = W(L)
    fund(L, a)

    def one(w_, m, k, v=0):
        g = w_.draft([(rb(), rb(), 1)] * m, v)
        w_.sign(g, sighash([g]))
        x, w = w_.witness(g, sighash([g]), 1, cls=k)
        C.clear()
        prove_seg(x, w)
        return dict(C)

    # a genesis costs the same as a later state
    assert one(a, 1, 0) == one(W(L), 1, 0, -2)
    print(nm, 'class 1, 3 claims, 1 output', one(a, 1, 1))
    print('| profile | claims | outputs | signature | class 0 / 1 / 2 / 3 |')
    for P.KAPPA in (2, 3):
        for m in (1, 2):
            for s in ('no', 'yes'):
                print(
                    f"| {nm} | {P.KAPPA} | {m} | {s} |",
                    ' / '.join(
                        str(sum(v for t, v in one(a, m, k).items() if s == 'yes' or t != 'signature'))
                        for k in (0, 1, 2, 3)
                    ),
                    '|',
                )
