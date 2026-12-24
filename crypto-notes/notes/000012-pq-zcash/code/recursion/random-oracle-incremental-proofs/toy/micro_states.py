# honest run through all micro-states, tampering, forged records; arguments: lam, steps, sampling period, independence
# of the hashes
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../shared/stream-proof'))
from stack import *
import random, collections

GA = [(0, 0), (1, 2), (2, 3), (3, 5)]
OUT = [0, 1, 2, 3]  # Boolean, period 10
lam, Tm, every, kap = map(int, sys.argv[1:5])
P = Par(lam, 1, 2 * lam, 4 * lam, kap, kap, GA, OUT)
S = Sys(P)
random.seed(11)
z0 = (0, 1, 0, 0)
F = lambda z: out(S, P.step(c0(S, z)))
ct_ = collections.Counter()
mx = [0]


def recs(g):
    return (
        [('c', j, 0, i) for j in g[2] for i in range(len(g[2][j]))]
        + [('j', j, f, i) for j in g[3] if g[3][j][0] == 'fr' for f, x in enumerate(g[3][j][1]) for i in range(len(x))]
        + [('r', j, 0, 0) for j in g[3] if g[3][j][0] == 'rec']
    )


def put(g, w, fn):
    k, j, f, i = w
    cov, jobs = dict(g[2]), dict(g[3])
    if k == 'c':
        cov[j] = cov[j][:i] + fn(cov[j][i]) + cov[j][i + 1 :]
    elif k == 'r':
        jobs[j] = ('rec',) + fn(jobs[j][1])[:1] + ((),)
    else:
        x = jobs[j][1]
        jobs[j] = ('fr', x[:f] + (x[f][:i] + fn(x[f][i]) + x[f][i + 1 :],) + x[f + 1 :])
    return g[:2] + (cov, jobs)


def fl(v):
    i = random.randrange(len(v))
    return v[:i] + (v[i] ^ random.randrange(1, 65536),) + v[i + 1 :]


def tam(r):
    c, y, ms = r
    ne = [i for i, u in enumerate(ms) if u]
    k = random.choice(['c'] + ['y'] * bool(y) + ['m', 'm', 'pad', 'cut'] * bool(ne))
    ct_['tam-' + k] += 1
    if k == 'c':
        i = random.randrange(len(c))
        return ((c[:i] + (c[i] ^ 1,) + c[i + 1 :], y, ms),)
    if k == 'y':
        return ((c, fl(y), ms),)
    if k == 'pad':
        return ((c, y, ms[:-1] + (ms[-1] + (0,),)),)
    if k == 'cut':
        return ((c, y, ms[:-1]),)
    i = random.choice(ne)
    return ((c, y, ms[:i] + (fl(ms[i]),) + ms[i + 1 :]),)


def see(g):
    ct_['micro'] += 1
    if random.randrange(every) == 0:
        sv = dict(LIVE)
        rs = recs(g)
        mx[0] = max(mx[0], len(rs))
        ct_['scratch'] += 1
        assert V0(S, z0, g, 0)
        big = [w for w in rs if w[0] != 'j' or w[2] < len(g[3][w[1]][1]) - 1] or rs
        for fn, pool in ((tam, rs), (tam, big), (tam, big), (lambda r: (), rs), (lambda r: (r, r), rs)):
            w = random.choice(pool)
            if w[0] == 'r' and fn is not tam:
                continue
            LIVE.clear()
            ct_['tampered'] += 1
            ct_['ACCEPTED'] += V0(S, z0, put(g, w, fn), 1)
        ct_['tampered'] += 1
        LIVE.clear()
        ct_['ACCEPTED'] += V0(S, z0, (g[0], g[1] + 1) + g[2:], 1)
        LIVE.clear()
        LIVE.update(sv)


def sub(inp, rec):  # every popped record equals the honest record proved by direct passes (sampled)
    if inp[1] and random.randrange(max(1, every // 20)) == 0:
        ct_['eqdirect'] += 1
        assert rec == S.honest(inp)
    return rec


Pi = EMPTY
z = z0
assert V(S, z0, z0, 0, Pi)
snap = {}
for t in range(Tm):
    snap[t] = (z, Pi)
    Pi = U(S, z0, z, t, Pi, sub, see)
    z = F(z)
    assert Pi[0] != 'waiver' and V(S, z0, z, t + 1, Pi, 2) and not V(S, z0, (z[0] ^ 1,) + z[1:], t + 1, Pi, 2)
    ct_['maxcover'] = max([ct_['maxcover']] + [len(x) for x in Pi[2].values()])
J = max(j for j in S.Rs if S.L**j * 2 <= Tm)
print(
    'honest run ok: lam',
    lam,
    'T',
    Tm,
    'R',
    {j: S.Rs[j] for j in S.Rs},
    'W',
    {j: S.W(j) for j in range(1, J + 1)},
    dict(ct_),
    'max records',
    mx[0],
    flush=True,
)
# an honest state is no waiver
g = snap[Tm - 1][1]
assert not V(S, z0, z, Tm, ('waiver', g))


# false child record accepted under a rigged line coin
def cont(t, z, Pi, end, sub=None):
    tp = None
    while t < end:
        Pi = U(S, z0, z, t, Pi, sub)
        z = F(z)
        t += 1
        assert V(S, z0, z, t, Pi, 1), 'dead end'
        if Pi[0] == 'waiver' and tp is None:
            tp = (t, Pi[1][:2])
            assert V(S, z0, z, t, Pi, 0)
            end = min(end, t + 2)
    return tp


for lev in range(1, J):
    for skip in (0, 3):
        st = {'n': skip, 'done': None}

        def forge(inp, rec):
            q = inp[4]
            if st['done'] or inp[0] != J or inp[1] != lev or not q or not q.line:
                return rec
            if st['n']:
                st['n'] -= 1
                return rec
            n = q.len // 3
            r0 = 40000
            y = list(rec[1])
            for X in range(3):
                y[X * n] ^= mul(9, X ^ r0)
            r = S.honest(
                inp, claim=(rec[0], y), hook=lambda d, k, tag: RIG.__setitem__(d, [r0]) if tag == 'line' else None
            )
            st['done'] = 1
            assert r[1] != rec[1] and S.ver(inp, r, 0)
            return r

        LIVE.clear()
        t = S.L**J
        print(
            'false child record: level',
            lev,
            'skip',
            skip,
            'first waiver at',
            cont(t, *snap[t], 2 * t + 1, forge),
            'forged',
            st['done'],
            flush=True,
        )
# false cover record (wrong end) under a rigged rho; later records and jobs rebuilt on it
for lev in range(1, J):
    if (lev - 1) * lam > P.astar:
        continue
    t = 2 * S.L**lev
    b, N, _ = shape(S, t, 0)
    c = c0(S, z0)
    cov = {}
    jobs = {}
    LIVE.clear()
    Pj = S.P(lev)
    for j in range(max(b), -1, -1):
        cov[j] = ()
        for i in range((b[j] - b.get(j + 1, 0)) // S.L**j):
            r = S.honest((j, j, (), c, None))
            if j == lev and i == 0:
                tr = Pj.run(c, S.L**j)
                tr[-1][0] ^= 1
                cx = Ctx(
                    Pj,
                    Xenc(Pj, j, [], c, None, tr[-1], []),
                    hook=lambda d, k, tag: RIG.__setitem__(d, [0] * k) if tag == 'rho' else None,
                )
                ok, ms = drive(Pf(cx, j, [], c, None, tr[-1], []), TabP(Pj, tr))
                assert ok
                r = (tuple(tr[-1]), (), tuple(map(tuple, ms)) + ((),) * (S.R(j, j) - len(ms)))
            cov[j] += (r,)
            c = r[0]
        if j in N:
            jobs[j] = ('fr', ((),) * j)
            for _ in range(N[j]):
                jobs[j] = jobstep(S, j, c, jobs[j])
    g = (t, 0, cov, jobs)
    zz = out(S, c)
    assert V(S, z0, zz, t, g, 0) and zz != snap[t][0]
    print(
        'false cover record: level',
        lev,
        'false state accepted at',
        t,
        'first waiver at',
        cont(t, zz, g, 2 * S.L ** (lev + 1) + 1),
        flush=True,
    )
