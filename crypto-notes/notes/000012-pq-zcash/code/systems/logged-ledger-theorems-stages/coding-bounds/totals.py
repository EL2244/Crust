"""Uploads, bytes kept a payment and bits of the design on each pair of coding bounds of proofs.py."""

import sys
import os

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../bits'))
from math import ceil
from multiprocessing import Pool
from proofs import leaf, merge, block, tree, show, RG, JOBS
import merging_bound as M

# approval proofs from proofs.py: bytes, calls, openings, length, round errors
AP = {'unique': (64768, 965, 177, 1280, (133.7, 127, 125.5)), 'subset': (30988, 356, 37, 1024, (131.9, 125.4, 125.8))}
PR = [('unique', 'unique')] + [(r, 'subset') for r in RG]


def leaf4(K, r):
    """Group proof with rows of at least 4 k."""
    return leaf(K, r, mus=(4, 8, 16))


def sh(x):
    """A merge proof's printed keys."""
    return x and ' '.join('%s %s' % (k, x[k]) for k in 'k1 j room mu N t s C B b'.split()).replace(', ', ',')


def bn(r, cb, ch, sf, key):
    """Best merge proof over the grinding bits of round 1 and the last round."""
    o = [x for x in (merge(r, cb, ch, bl, sf, key, b1=b1) for bl in (17, 20, 22) for b1 in (16, 21)) if x]
    return min(o, key=lambda x: (x[key], x['tot'])) if o else None


def bits(a):
    """Theorem M's bound, bridged, on the sets for 512 epochs. cap: all wide collisions cost 2^240,
    the generic cost of a 60-byte digest."""
    nm, cap, x, y, n4, n1 = a
    M.W = M.wf(60 if cap else 64)
    P = M.mk(ct=4, om=60 if cap else 62)
    P['io'] = range(6)
    if x:
        P['L'] = [
            M.leaf(
                'group',
                x['k'],
                x['t'],
                x['A'],
                x['e'],
                (20, 18, 18, 18, 18, 20),
                60,
                xs=(100, 200, 400, 800, 1600, 3200),
            ),
            M.leaf('approval', 0, y[2], 2, y[4], (0, 0, 0), 60, l=y[3], head=0),
        ]

        def f(nm, n):
            return dict(nm=nm, cb=n['cb'], r=8, l=n['N'], t=n['t'], k1=n['k1'], k2=13 * n['j'], e=n['e'], b=n['b'])

        P['nodes'] = [f('merge, four slots', n4), f('merge, one slot', n1)]
    u, v = M.best(P)
    return nm, 'capped, bridged' if cap else 'full, bridged', round(u[0], 2), round(v[0], 2)


if __name__ == '__main__':
    KS = (128, 256, 512)
    F = 787  # bytes of a bundle with six digests a stub
    with Pool(JOBS) as p:
        ks = [(K, r) for r in RG for K in KS]
        LF = dict(zip(ks, p.starmap(leaf4, ks)))
        for (K, r), x in LF.items():
            print('group proof', K, r, show(x))

        def ch(r, a, K=256):
            """Calls of Check on a group proof and its approval proof."""
            return LF[K, r]['C'] + AP[a][1]

        J = [(r, cb, 1, 1, 'room') for r in RG for cb in (2, 4)] + [
            (r, 4, ch(r, a, K), 1, 'tot') for r, a in PR for K in KS
        ]
        ND = dict(zip(J, p.starmap(bn, J)))
        for a, x in ND.items():
            print('merge proof', *a, sh(x), flush=True)
        O = {(r, a): bn(r, 1, ND[r, 4, ch(r, a), 1, 'tot']['room'], 0, 'C') for r, a in PR}
        for a, x in O.items():
            print('one-slot merge proof', *a, sh(x))

        def full(r, a, n):
            return r, n * 64 * ceil((ch(r, a) + 6) / 64), 133, 1

        def top(r, c, n):
            return r, c + 13 * n, 133, 0

        S = (
            {(r, ch(r, a) + 6, 133, 0) for r, a in PR}
            | {full(r, a, n) for r, a in PR for n in (75, 910)}
            | {top(r, O[r, a]['C'], n) for r, a in PR for n in (1, 75, 910)}
        )
        SE = {}
        for x in p.imap(block, sorted(S), 3):
            SE[x[0]] = x[1]
            print('block proof', *x, flush=True)
        for r, a in PR:
            x = ND[r, 4, ch(r, a), 1, 'tot']
            nb = 20 + (sum(x['b']) - 36) / 8
            c = O[r, a]['C']
            print(
                '==',
                r,
                a,
                'upload kB',
                [round((LF[K, r]['B'] + AP[a][0]) / 1e3) for K in KS],
                'lone payment kB direct',
                round((F + SE[r, ch(r, a) + 6, 133, 0]) / 1e3, 1),
                'merged',
                round((F + 413 + SE[top(r, c, 1)]) / 1e3, 1),
            )
            print(
                'direct (payments, bytes each, sites)',
                [(n, round(F + SE[full(r, a, n)] / n), full(r, a, n)[1]) for n in (75, 910)],
            )
            print(
                'merged, one-slot top (payments, bytes each)',
                [
                    (n, round(F + (u * nb + 513 * v + 413 + SE[top(r, c, n)]) / n))
                    for n in (75, 910)
                    for u, v in [tree(n, 4)]
                ],
            )
        B = [('design', c, 0, 0, 0, 0) for c in (0, 1)] + [
            (r + '/' + a, c, LF[512, r], AP[a], ND[r, 4, ch(r, a, 512), 1, 'tot'], O[r, a])
            for r, a in PR
            for c in (0, 1)
        ]
        for x in p.imap(bits, B):
            print('bits', *x, flush=True)
