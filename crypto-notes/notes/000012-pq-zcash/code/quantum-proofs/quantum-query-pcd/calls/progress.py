# Recorded calls on a plain oracle, bad challenges (Theorem 20): cells 0,1 class A; 2 class B; round cells 3+j with
# slots (A,j),(B,j). Exact identity, groups, potential.
# usage: seed schedule (q query, c call)
import numpy as np, itertools, sys

Y = 3
BOT = 3
NC = 5
seed = int(sys.argv[1])
sched = sys.argv[2]
Ds = np.array(list(itertools.product(range(4), repeat=NC)))
sh = (4,) * NC
av = np.array([1 / np.sqrt(Y)] * Y + [-1.0])
S = np.eye(4) - np.outer(av, av)


def Sx(v, X):
    t = v.reshape((-1,) + sh)
    return np.moveaxis(np.tensordot(S, t, axes=(1, X + 1)), 0, X + 1).reshape(v.shape)


tapes = [(a, b) for a in (0, 1, None) for b in (2, None)]


def P(xi, t):
    m = np.ones(len(Ds), bool)
    for X in (0, 1, 2):
        m &= b(xi, t, X)
    return m


def b(xi, t, X):
    j = xi - 3
    if X in t:
        return Ds[:, X] == j
    if X == 1 and t[0] == 0:
        return np.ones(len(Ds), bool)
    return Ds[:, X] != j


rng = np.random.default_rng(seed)
Bad = {(xi, t): int(rng.integers(Y)) for xi in (3, 4) for t in tapes}


def G(v, xi, t, rec):
    val = np.where(Ds[:, xi] == BOT, 0, Ds[:, xi]) == Bad[(xi, t)]
    return v * val if xi in rec else Sx(Sx(v, xi) * val, xi)


NA = NC * Y
w = np.exp(2j * np.pi / Y)


def U(h):
    r = np.random.default_rng(abs(hash(h)) % 2**32 + seed)
    return np.linalg.qr(r.normal(size=(NA, NA)) + 1j * r.normal(size=(NA, NA)))[0]


def query(v, rec):
    o = np.zeros_like(v)
    for X in range(NC):
        val = np.where(Ds[:, X] == BOT, 0, Ds[:, X])
        u = v[X * Y : X * Y + Y]
        if X not in rec:
            u = Sx(u, X)
        u = u * w ** (np.arange(Y)[:, None] * val[None, :])
        if X not in rec:
            u = Sx(u, X)
        o[X * Y : X * Y + Y] = u
    return o


n2 = lambda v: np.vdot(v, v).real
R = dict(iderr=0, maxin=0, sqin=0, sqout=0, birth=0, birthw=0, fall=0)
K = [(xi, t) for xi in (3, 4) for t in tapes]


def y(v, xi, rec):
    return v if xi in rec else v * (Ds[:, xi] != BOT)


def go(v, es, h, rec, i):
    if n2(v) < 1e-22 and not any(es.values()):
        return
    if i == len(sched):
        R['maxin'] = max([R['maxin']] + [len(e) for e in es.values()])
        return
    Uh = U(h + (i,))
    v = Uh @ v
    es = {k: [Uh @ e for e in l] for k, l in es.items()}
    if sched[i] == 'q':
        return go(query(v, rec), {k: [query(e, rec) for e in l] for k, l in es.items()}, h, rec, i + 1)
    for X in range(NC):

        def cut(z):
            u = np.zeros_like(z)
            u[X * Y : X * Y + Y] = z[X * Y : X * Y + Y]
            return u

        u = cut(v)
        ee = {k: [cut(e) for e in l] for k, l in es.items()}
        if X in rec:
            go(u, ee, h + ((X, 9),), rec, i + 1)
            continue
        r2 = rec | {X}
        su = Sx(u, X)
        new = {}
        for xi, t in K:
            yy = y(u, xi, rec)
            if X == xi:
                q = u - yy
                R['birth'] += n2(G(q * P(xi, t), xi, t, rec))
                R['birthw'] += n2(q * P(xi, t))
                new[(xi, t)] = [Sx(e, X) for e in ee[(xi, t)]]
                continue
            if t == tapes[0]:
                R['fall'] += n2(yy * (Ds[:, X] != BOT))
            bb = b(xi, t, X) if X < 3 else np.ones(len(Ds), bool)
            err = G(Sx(yy * ~bb, X) * P(xi, t), xi, t, rec)
            R['iderr'] = max(
                R['iderr'], n2(G(y(su, xi, r2) * P(xi, t), xi, t, rec) - Sx(G(yy * P(xi, t), xi, t, rec), X) * bb - err)
            )
            R['sqin' if X in t else 'sqout'] += n2(Sx(yy * ~bb, X) * P(xi, t))
            new[(xi, t)] = [Sx(e, X) * bb for e in ee[(xi, t)]] + ([err] if X in t else [])
        for a in range(4):
            k = Ds[:, X] == a
            go(
                su * k,
                {q: [z for z in (e * k for e in l) if n2(z) > 1e-20] for q, l in new.items()},
                h + ((X, a),),
                r2,
                i + 1,
            )


v = np.zeros((NA, len(Ds)), complex)
v[0, -1] = 1
go(v, {k: [] for k in K}, (), frozenset(), 0)
T = sched.count('q')
print(
    sched,
    {k: round(float(x), 5) for k, x in R.items()},
    'birth/eps w',
    round(R['birth'] * Y / max(R['birthw'], 1e-30), 4),
    'sqout/(2 eta fall)',
    round(R['sqout'] / max(2 / Y * R['fall'], 1e-30), 3),
    'z',
    T + 1,
)
