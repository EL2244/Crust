# The loads that the nested bound charges, as log2 of (hash calls, other gates), and the printers of graded_bits.py and
# graded_variants.py.
# ../graded-proof-towers-proofs/load_counts.py counts each load from the sizes of the protocols, and prints the counts
# beside these charges.
# L(n), F(n): n closes of 500 or 6,000 payments a block. S: supply integrity, A: theft (round errors of the wallet
# proofs, and of the history proof or the signer).
# rg prints low-high at e = g over g0/4 and g0/2, (the idle bound), and the value with counted circuits; four prints
# tower supply; theft | seal supply; theft.
import ladder as G
from ladder import CHARGE, NAMES
from math import ceil, sqrt, log2 as lg

fm = G.fm
E = G.E
A = lambda lf=136, x=152: dict(ev='A', e=(132, 136, lf, x))
S = lambda lf=136, x=160: dict(e=(132, 136, lf, x))


def r3(**k):
    return ' | '.join(
        ', '.join(fm(G.bits(c, s, m, **k)) for c, m in ((0, 1), (1, 1), (1, 0))) + ' (%d)' % ceil(G.flo(s, **k))
        for s in G.PR
    )


def rg(**k):
    v = [G.bits(c, s, 1, **k) for c in (0, 1) for s in G.PR[1:]]
    w = [x for x in v if x]
    return '%s-%s (%d) %s' % (
        fm(None if None in v else min(v)),
        fm(max(w) if w else None),
        ceil(G.flo(2, **k)),
        fm(G.bits(1, 2, 0, **k)),
    )


def four(nm, k, lf=136, h=160, x=152):
    print(
        nm,
        '|',
        rg(**S(lf, h), **k),
        ';',
        rg(**A(lf, x), **k),
        '|',
        rg(top=0, **S(lf, h), **k),
        ';',
        rg(top=0, **A(lf, x), **k),
        flush=True,
    )


L = lambda n: dict(closes=n, size=500)
F = lambda n: dict(closes=n, size=6000)
# tickets on wallet proofs: a payment's test is charged to two pairs of type (27)
CT = dict(Pc=1 + 27 / 3 - 1, L=19.2)
if __name__ == '__main__':
    print('log2 of the calls and gates charged')
    for k, v in NAMES.items():
        print('  %-52s %6s %6s' % (v, *(x or '' for x in CHARGE[k])))
