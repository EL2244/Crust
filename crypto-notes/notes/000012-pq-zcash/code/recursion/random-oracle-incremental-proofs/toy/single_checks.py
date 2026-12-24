# checks: flag 1 in the last claim of Base, syndrome mix on unwinding, final syndrome: cheaters aimed at one check each,
# with the check on and off
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../shared/stream-proof'))
from batch import *
import random, collections

GA = [(1, 2), (3, 2), (4, 1)]
P = Par(1, 6, 4, 4, 4, 4, GA, [1, 2])
l = m = 6
s = 3
random.seed(9)


class Cx(Ctx):
    off = None

    def chk(s, c, why):
        super().chk(c or why == s.off, why)

    def coin(s, n, tag=''):
        v = super().coin(n, tag)
        return [0] if s.off == 'mix' and tag == 'mu' and s.un else v


class Ch(TabP):
    def table(s, tb):
        o, w = super().table(dict(tb, folds=()))
        o = list(o)
        a, maps = tb['a'], tb['maps']
        cx.un = tb['ph'] == 'un'
        if tb['kind'] == 'xt':
            u = tb['upto']
            ai = a + sum(mp[0] == 'q' for mp in maps[u:])
            for y in range(1 << ai):
                if o[y * w] and push(maps[:u], ai, y, 1) == bad:
                    if mode == 'one':
                        o[y * w] = 5
                    if mode == 'mix':
                        o[y * w + 4 : y * w + 7] = P.step(tr[bad])
        if tb['kind'] == 'M' and tb['j'] == 1 and mode == 'mix':
            for y in range(1 << a):
                if push(maps, a, y, 1) == bad // 2:
                    o[y * w + 6 : y * w + 9] = P.step(tr[bad])
        if tb['folds']:
            A = H(o)
            n = 1 << a
            for c in tb['folds']:
                lib.fold(A, ct.c_long(n), w, c)
                n //= 2
            o = A[: n * w]
        return o, w

    def __call__(s, d):
        m = super().__call__(d)
        if d.get('fix') and mode != 'one':
            m = d['fix'](m)
        if 'final' in d and mode == 'finchi':
            ((r, z),) = d['final'][1]
            w = len(z)
            E = tens(eqt(r))
            m[:w] = vadd(m[:w], vs(inv(E[0]), vadd(comb(E, m, w), z)))
        return m


for mode in ('one', 'mix', 'finchi'):
    for off in (None, mode):
        why = collections.Counter()
        for it in range(300):
            c = [random.randrange(65536) for _ in range(3)]
            tr = P.run(c, 64)
            bad = random.randrange(32) * 2 + 1
            Gam = None
            if mode == 'one':
                row = list(tr[bad])
                for a, b in GA:
                    row.append(5 ^ mul(inv(5), mul(row[a], row[b])))
                tr = tr[: bad + 1] + P.run(row[3:], 63 - bad)
            if mode == 'mix':
                tr = tr[: bad + 1] + P.run([v ^ 1 for v in tr[bad + 1]], 63 - bad)
            if mode == 'finchi':
                th = [(random.randrange(65536), random.randrange(65536)) for _ in range(m)]
                z = comb(tens(th), sum((tr[t] + tr[t + 1] for t in range(64)), []), 6)
                z[0] ^= 1
                Gam = (th, z)
            cx = Cx(P, b'%d' % it + mode.encode())
            cx.off = off
            cx.un = False
            ok, ms = drive(Root(cx, l, c, tr[-1], Gam), Ch(P, tr))
            why[cx.why or 'ACCEPT'] += 1
        print(mode, 'check off' if off else 'check on', dict(why), flush=True)
