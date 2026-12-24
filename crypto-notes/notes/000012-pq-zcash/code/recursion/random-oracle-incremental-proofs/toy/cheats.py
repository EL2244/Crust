# naive and patching cheaters against predicted rates; arguments: configuration, trials
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../shared/stream-proof'))
from batch import *
from ast import literal_eval
import random, sys, collections

GA = [(1, 2), (3, 2), (4, 1)]
OUT = [1, 2]


def solve(A, B):  # A n x n, B n x w over K
    n = len(A)
    A = [A[i] + B[i] for i in range(n)]
    for c in range(n):
        p = next(i for i in range(c, n) if A[i][c])
        A[c], A[p] = A[p], A[c]
        A[c] = vs(inv(A[c][c]), A[c])
        for i in range(n):
            if i != c and A[i][c]:
                A[i] = vadd(A[i], vs(A[i][c], A[c]))
    return [r[n:] for r in A]


# delta on rows with f+delta meeting (chi,Psi); force: one more row, set nonzero
def patch(P, f, w, chi, Psi, rows, force):
    n = P.Del + len(Psi)
    E = [tens(eqt(p[0])) for p in Psi]
    f = list(f)
    dl = {}
    if force:
        x = rows[n]
        dl[x] = [1] * w
        f[x * w : (x + 1) * w] = vadd(f[x * w : (x + 1) * w], dl[x])
    sy = vadd(syn(f, w, P.Del), chi)
    B = [sy[b * w : (b + 1) * w] for b in range(P.Del)] + [vadd(comb(e, f, w), p[1]) for e, p in zip(E, Psi)]
    if not any(map(any, B)):
        return {}
    for x, v in zip(
        rows, solve([[pw(x, b) for x in rows[:n]] for b in range(P.Del)] + [[e[x] for x in rows[:n]] for e in E], B)
    ):
        dl[x] = v
    return dl


class Cheat(TabP):
    def __init__(s, P, tr, mode, bad=None):
        super().__init__(P, tr)
        s.mode, s.bad, s.used = mode, bad, 0
        s.err = []

    def __call__(s, d):
        P = s.P
        lam = P.lam
        tb = d['tab']
        # wrong chi_j: a word whose rows collide under kap
        if s.mode in ('pair', 'pairdev') and d.get('stage') == 0 and tb['a'] == P.astar + lam and not s.used:
            a = tb['a']
            f, w = s.table(T('M', tb['j'], a, tb['maps'][:-1], cid=tb['cid'], ph='pre'))
            rows = [
                fwd(tb['maps'][-1], a, j | y << (2 * lam), lam)[1]
                for y in range(1 << (a - 2 * lam))
                for j in range(P.L)
            ]
            dl = patch(P, f, w, d['chi'], d['Psi'], rows, s.mode == 'pairdev')
            s.used = 1
            s.delta[tb['cid']] = {push(tb['maps'][:-1], a, x, lam): v for x, v in dl.items()}
        m = super().__call__(d)
        if s.mode == 'naive':
            return m
        if d.get('fix'):
            m = d['fix'](m)
        if 'final' in d:
            n = P.astar
            w = len(m) >> n
            rows = [d0 | y << lam for d0 in range(P.L) for y in range(1 << (n - lam))]
            if s.bad is not None and tb['j'] == 1:
                hit = [y >> len(tb['folds']) for y in range(1 << tb['a']) if push(tb['maps'], tb['a'], y, lam) == s.bad]
                if hit:
                    rows = (
                        hit
                        + [x for x in rows if x >> lam != hit[0] >> lam]
                        + [x for x in rows if x >> lam == hit[0] >> lam and x != hit[0]]
                    )
            fo = s.mode == 'findev' and not s.used
            s.used |= fo
            for x, v in patch(P, m, w, *d['final'], rows, fo).items():
                m[x * w : (x + 1) * w] = vadd(m[x * w : (x + 1) * w], v)
            f, _ = TabP(P, s.ref).table(tb)
            E = collections.Counter(x >> lam for x in range(1 << n) if f[x * w : (x + 1) * w] != m[x * w : (x + 1) * w])
            s.err.append((sum(E.values()), math.prod(1 - v / P.L for v in E.values())))
        return m


cfg = literal_eval(sys.argv[1])
n = int(sys.argv[2])
P = Par(*cfg, GA, OUT)
l = P.l
m = l * P.lam
L = P.L
random.seed(3)
for name, mode in [
    ('falseEnd', 'naive'),
    ('falseGam', 'naive'),
    ('wrongMid', 'naive'),
    ('falseEnd', 'patch'),
    ('falseGam', 'patch'),
    ('falseGam', 'pair'),
    ('wrongMid', 'patch'),
    ('true', 'pairdev'),
    ('true', 'findev'),
]:
    acc = 0
    ex = 0
    esc = 0
    rows = collections.Counter()
    why = collections.Counter()
    nn = n if mode != 'naive' else n // 10
    for it in range(nn):
        c = [random.randrange(65536) for _ in range(3)]
        tr = P.run(c, 1 << m)
        use = tr
        bad = None
        if name == 'falseEnd':
            cut = random.randrange(1 << m)
            tr = tr[: cut + 1] + P.run([v ^ 1 for v in tr[cut + 1]], (1 << m) - cut - 1)
            use = tr
            bad = cut // L
        th = [(random.randrange(65536), random.randrange(65536)) for _ in range(m)]
        z = comb(tens(th), sum((tr[t] + tr[t + 1] for t in range(1 << m)), []), 6)
        if name == 'falseGam':
            z[random.randrange(6)] ^= 1
        if name == 'wrongMid':
            bad = random.randrange(1 << (m - P.lam))
            t2 = [list(v) for v in tr]
            t2[bad * L + 1][0] ^= 7
            # first level-1 call and its base
            use = lambda tb: t2 if (tb['cid'] == l and tb['ph'] != 'un') or tb['cid'] == l + 1 else tr
        cx = Ctx(P, b'%d' % it + name.encode() + mode.encode())
        ch = Cheat(P, use, mode, bad)
        ch.ref = tr
        try:
            ok, ms = drive(Root(cx, l, c, tr[-1], (th, z)), ch)
        except RuntimeError:
            ok = False
            cx.why = 'singular'
        acc += ok
        why[cx.why] += 1
        ne = [e for e in ch.err if e[0]]
        if ch.err and not ne:
            esc += 1
        for e in ne:
            ex += e[1]
            rows[e[0]] += 1
    print(
        cfg,
        name,
        mode,
        'accepted',
        acc,
        '/',
        nn,
        round(acc / nn, 4),
        '| sum of prod(1-n_y/L)',
        round(ex, 1),
        'field escapes',
        esc,
        'wrong rows at the final check',
        dict(rows),
        dict(why),
        flush=True,
    )
