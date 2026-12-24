import random, math, zlib

# toy check of completeness of oracle removal (failure <= v/K + m/(eN)): schemes chosen to make it fail, with gam = 0;
# state remembers (point, answer) pairs, later steps and V re-ask and compare
L = 1 << 20


class Orc:
    # layers: list of (dict, lazy?)
    def __init__(s, layers, rng, log=None):
        s.layers = layers
        s.rng = rng
        s.log = log

    def __call__(s, q):
        if s.log is not None:
            s.log.add(q)
        for d, lazy in s.layers:
            if q in d:
                return d[q]
            if lazy:
                d[q] = s.rng.randrange(L)
                return d[q]


def H(*a):
    return zlib.crc32(repr(a).encode())


class Script:
    def __init__(s, K, m, v, d, space, ent, keep, mode, salt):
        s.K, s.m, s.v, s.d, s.space, s.ent, s.keep, s.mode, s.salt = K, m, v, d, space, ent, keep, mode, salt

    def inp(s, rng):
        return (rng.randrange(s.ent), rng.getrandbits(30))  # (u_j, glue coins)

    def part(s, O, j, z, u):
        ok, acc, mem = z
        out = []
        last = 0
        for a in range(s.m):
            if s.mode in ('fresh', 'slow'):
                q = ('p', j, u, a)
            # unstructured: collides with old points
            elif s.mode == 'small':
                q = ('s', H(s.salt, acc, u, a, last) % s.space)
            elif s.mode == 'chain':
                q = ('c', H(s.salt, acc, u, last) % s.space)
            last = O(q)
            out.append((q, last))
        return (u, tuple(out))

    def glue(s, O, j, z, mu, g):
        ok, acc, mem = z
        u, out = mu
        r = random.Random(g)
        mem = list(mem)
        for q, y in out:
            if r.random() < s.d and O(q) != y:
                ok = False  # light re-check by the next glue
        acc = H(s.salt, acc, u, out[-1][1] if s.mode in ('small', 'chain') else 0)
        mem.append(out[r.randrange(len(out))])
        if s.mode in ('small', 'chain'):
            q = (out[0][0][0], H(s.salt, acc, 'g') % s.space)
            mem.append((q, O(q)))  # glue point fixed by mu
            q2, y2 = mem[r.randrange(len(mem))]
            if r.random() < s.d and O(q2) != y2:
                ok = False  # late re-check of an old point
        if len(mem) > s.keep:
            del mem[r.randrange(len(mem))]
        if j == s.K:
            # common late point / slowly fixed late point
            q = ('fin',) if s.mode == 'fresh' else ('fin', acc)
            mem.append((q, O(q)))
        return (ok, acc, tuple(mem))

    def cont(s, O, j, z, mu, om):
        z = s.glue(O, j, z, mu, om[0][1])
        for i in range(j + 1, s.K + 1):
            u, g = om[i - j]
            z = s.glue(O, i, z, s.part(O, i, z, u), g)
        return z

    def V(s, O, z, rng):
        ok, acc, mem = z
        if not ok:
            return False
        pts = [mem[-1]] + rng.sample(mem[:-1], min(s.v - 1, len(mem) - 1))
        return all(O(q) == y for q, y in pts)


def run(S, N, j, rng, pub=True, priv=True):
    tab = {}
    O = Orc([(tab, True)], rng)
    z = (True, 0, ())
    om = lambda i: [S.inp(rng) for _ in range(S.K - i + 1)]
    for i in range(1, j):
        u, g = S.inp(rng)
        mu = S.part(O, i, z, u)
        if pub:
            for _ in range(N):
                S.cont(O, i, z, mu, om(i))
        z = S.glue(O, i, z, mu, g)
    f = {}
    mu = S.part(Orc([(tab, False), (f, True)], rng), j, z, S.inp(rng)[0])
    D = set()
    Of = Orc([(tab, False), (f, True)], rng, D)
    if priv:
        for _ in range(N):
            S.cont(Of, j, z, mu, om(j))
    fD = {q: f[q] for q in D if q in f}
    G = {}
    zK = S.cont(Orc([(tab, False), (fD, False), (G, True)], rng), j, z, mu, om(j))
    return S.V(Orc([(tab, False), (G, True)], rng), zK, rng)


def est(S, N, T, rng, **k):
    bad = sum(not run(S, N, 1 + t % S.K, rng, **k) for t in range(T))
    p = bad / T
    return p, 2 * math.sqrt(p * (1 - p) / T + 1e-9)


rng = random.Random(1)
print('mode K m v N d space ent | fail +-2sd | bound v/K+m/(eN) | no public decoys | no private decoys')
cases = [
    ('fresh', 8, 2, 2, 6, 1 / 7, 0, 1 << 20, 99),
    ('fresh', 8, 3, 1, 9, 1 / 10, 0, 1 << 20, 99),
    ('fresh', 10, 1, 3, 4, 0.0, 0, 1 << 20, 99),
    ('slow', 8, 2, 1, 8, 0.0, 0, 2, 99),
    ('slow', 8, 2, 2, 8, 1 / 9, 0, 2, 99),
    ('small', 8, 2, 2, 6, 1 / 7, 400, 1 << 10, 6),
    ('small', 8, 2, 2, 6, 1.0, 4000, 4, 6),
    ('chain', 8, 3, 2, 9, 0.1, 3000, 3, 6),
    ('chain', 8, 2, 1, 6, 0.5, 100000, 2, 4),
]
for mode, K, m, v, N, d, space, ent, keep in cases:
    S = Script(K, m, v, d, space, ent, keep, mode, 7)
    T = 4000
    p, e = est(S, N, T, rng)
    a, _ = est(S, N, 1200, rng, pub=False)
    b, _ = est(S, N, 400, rng, priv=False)
    print(
        mode,
        K,
        m,
        v,
        N,
        round(d, 3),
        space,
        ent,
        '| %.3f +-%.3f | %.3f | %.3f | %.3f' % (p, e, v / K + m / (math.e * N), a, b),
        flush=True,
    )
# fuzz
worst = -9
for it in range(10):
    mode = rng.choice(['small', 'chain', 'slow', 'fresh'])
    K = rng.choice([4, 6, 8])
    m = rng.choice([1, 2, 3])
    v = rng.choice([1, 2])
    N = rng.choice([2, 4, 6])
    S = Script(
        K,
        m,
        v,
        rng.choice([1 / (N + 1), 0.05, 0.3, 1.0]),
        rng.choice([30, 300, 3000, 10**6]),
        rng.choice([1, 2, 3, 16, 1 << 20]),
        rng.choice([2, 4, 99]),
        mode,
        it,
    )
    p, e = est(S, N, K * 150, rng)
    gap = p - (v / K + m / (math.e * N))
    worst = max(worst, gap)
    if gap > 0:
        print(
            'OVER',
            mode,
            K,
            m,
            v,
            N,
            S.d,
            S.space,
            S.ent,
            S.keep,
            round(p, 3),
            round(e, 3),
            round(v / K + m / (math.e * N), 3),
            flush=True,
        )
print('fuzz worst gap (fail - bound)', round(worst, 3))
# slowly fixed late point: failure at the first two parts against the exact value
rng = random.Random(11)
S = Script(8, 1, 1, 0.0, 0, 2, 99, 'slow', 3)
for j, n, ex in ((1, 6000, 1 - (1 - 1 / 128) ** 8), (2, 3000, (1 - (1 - 1 / 64) ** 8) * (1 - 1 / 128) ** 8)):
    print('j =', j, round(sum(not run(S, 8, j, rng) for _ in range(n)) / n, 4), 'exact', round(ex, 4))
