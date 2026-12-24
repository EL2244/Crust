# child record with a false end forged inside a stack; true degree of LIN messages; each element of one micro-state
# changed once
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../shared/stream-proof'))
from stack import *
import random

GA = [(0, 0), (1, 2), (2, 3), (3, 5)]
P = Par(1, 1, 2, 4, 4, 4, GA, [0, 1, 2, 3])
S = Sys(P)
z0 = (0, 1, 0, 0)
F = lambda z: out(S, P.step(c0(S, z)))
random.seed(2)
Pi = EMPTY
z = z0
snap = {}
mic = []
for t in range(9):
    snap[t] = (z, Pi)
    Pi = U(S, z0, z, t, Pi, see=mic.append if t < 8 else None)
    z = F(z)
for skip in (0, 1, 2, 3, 9):  # empty-query children of job 2: 0,1 = pass 0; later ones = padding passes
    st = {'n': skip, 'done': 0}

    def forge(inp, rec):
        J, j, p, c, q = inp
        if st['done'] or J != 2 or j != 1 or q:
            return rec
        if st['n']:
            st['n'] -= 1
            return rec
        Pj = S.P(J)
        tr = Pj.run(c, 2)
        tr[-1][0] ^= 1
        cx = Ctx(
            Pj,
            Xenc(Pj, j, p, c, None, tr[-1], []),
            hook=lambda d, k, tag: RIG.__setitem__(d, [0] * k) if tag == 'rho' else None,
        )
        ok, ms = drive(Pf(cx, j, p, c, None, tr[-1], []), TabP(Pj, tr))
        assert ok
        st['done'] = 1
        return (tuple(tr[-1]), (), tuple(map(tuple, ms)) + ((),) * (S.R(J, j) - len(ms)))

    LIVE.clear()
    z, Pi = snap[4]
    for t in range(4, 8):
        Pi = U(S, z0, z, t, Pi, forge)
        z = F(z)
        assert V(S, z0, z, t + 1, Pi, 0)
    print(
        'false end: skip',
        skip,
        'forged',
        st['done'],
        'waiver' if Pi[0] == 'waiver' else 'healed: equals honest Pi_8' if Pi == snap[8][1] else 'other',
    )
# every micro-state up to t=8 from scratch; in the largest one, every element of every record changed once
assert all(V0(S, z0, g, 0) for g in mic)
print('scratch V0 on all', len(mic))
g = max(mic, key=lambda g: sum(len(x) for j in g[3] if g[3][j][0] == 'fr' for x in g[3][j][1]))
n = a = 0


def muts(r):
    c, y, ms = r
    for i in range(len(c)):
        yield (c[:i] + (c[i] ^ 1,) + c[i + 1 :], y, ms)
    for i in range(len(y)):
        yield (c, y[:i] + (y[i] ^ random.randrange(1, 65536),) + y[i + 1 :], ms)
    for k, u in enumerate(ms):
        for i in range(len(u)):
            yield (c, y, ms[:k] + (u[:i] + (u[i] ^ random.randrange(1, 65536),) + u[i + 1 :],) + ms[k + 1 :])


for j in g[2]:
    for i, r in enumerate(g[2][j]):
        for r2 in muts(r):
            LIVE.clear()
            n += 1
            a += V0(S, z0, g[:2] + ({**g[2], j: g[2][j][:i] + (r2,) + g[2][j][i + 1 :]}, g[3]), 1)
for j in g[3]:
    if g[3][j][0] == 'rec':
        for r2 in muts(g[3][j][1]):
            LIVE.clear()
            n += 1
            a += V0(S, z0, g[:3] + ({**g[3], j: ('rec', r2)},), 1)
        continue
    x = g[3][j][1]
    for f in range(len(x)):
        for i, r in enumerate(x[f]):
            for r2 in muts(r):
                LIVE.clear()
                n += 1
                a += V0(
                    S, z0, g[:3] + ({**g[3], j: ('fr', x[:f] + (x[f][:i] + (r2,) + x[f][i + 1 :],) + x[f + 1 :])},), 1
                )
print('state', g[:2], 'single-element changes', n, 'accepted', a)
for cfg in [(1, 6, 2, 4, 4, 4), (1, 6, 3, 4, 8, 8), (2, 5, 4, 8, 8, 8)]:
    Q_ = Par(*cfg, [(1, 2), (3, 2), (4, 1)], [1, 2])
    c = [5, 77, 900]
    tr = Q_.run(c, 1 << cfg[0] * cfg[1])
    tp = TabP(Q_, tr)
    mx = [0]

    def pr(d):
        m = tp(d)
        if d['t'] == 'lin' and d['w'][0] == 'round':
            w = len(m) // (Q_.D + 2)
            col = m[w - 1 :: w]
            while mx[0] < Q_.D + 1 and any(comb(lag(mx[0] + 1, X), col, 1)[0] != col[X] for X in (mx[0] + 1, Q_.D + 1)):
                mx[0] += 1
        return m

    print(cfg, drive(Root(Ctx(Q_, b'd'), cfg[1], c, tr[-1], None), pr)[0], 'max degree of p_i', mx[0], 'D+1', Q_.D + 1)
