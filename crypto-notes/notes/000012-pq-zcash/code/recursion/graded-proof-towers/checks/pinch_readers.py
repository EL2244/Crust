# pinching on random rank-free readers: telescoping, hit count <= q, orthogonality of the groups (i,j); mode a: repeats,
# mode b: walks
import numpy as np, itertools, random, collections as co
from scipy.stats import unitary_group as ug


def go(mode, plan, seed, n=3, V=3):
    R = random.Random(seed)
    rs = np.random.RandomState(seed)
    A = n * V
    cl = [R.randrange(2) for _ in range(n)]
    N = [{(R.randrange(2), R.randrange(V)) for _ in range(R.randint(0, 2))} for _ in range(n)]
    B = list(itertools.product(range(V + 1), repeat=n))
    a = np.ones(V + 1) / np.sqrt(V)
    a[V] = -1
    S = np.eye(V + 1) - np.outer(a, a)

    def walk(root, Z):
        av = [root]
        w = []
        for _ in range(3):
            nm = random.Random(str((seed, root, w))).choice(av)
            m = [u for u in range(n) if Z[u] < V and (cl[u], Z[u]) == nm]
            w.append((nm, (m[0], Z[m[0]]) if m else None))
            if m:
                av = sorted(set(av) | N[m[0]])
        return w

    Hs = lambda h: {e[1] for e in h if e[0] == 'r'}
    C = {}

    def L(x, h, part='all'):
        k = (x, tuple(e for e in h if e[0] == 'l'), frozenset(Hs(h)), part)
        if k not in C:
            M = np.zeros([V + 1] * n)
            for Z in B:
                Zp = Z[:x] + (V,) + Z[x + 1 :]
                if mode == 'b':
                    bar = {nm[1] for e in k[1] for nm, _ in walk(e[1], Zp) if nm[0] == cl[x]}
                else:
                    U = [u for u in range(n) if Zp[u] < V and (part == 'all' or u in Hs(h))]
                    bar = {Zp[u] for u in U if cl[u] == cl[x]} | {v for u in U + [x] for c, v in N[u] if c == cl[x]}
                M[Z] = Z[x] < V and Z[x] in bar
            C[k] = M[..., None]
        return C[k]

    Sx = lambda v, x: np.moveaxis(np.tensordot(S, v, (1, x)), 0, x)

    def Ox(v, x):
        w = v.copy()
        for y in range(V):
            i = (slice(None),) * x + (y,)
            w[i] = np.roll(v[i], y, -1)
        return w

    Us = {}

    def U(h, v):
        if h not in Us:
            Us[h] = ug.rvs(A, random_state=rs)
        return v @ Us[h].T

    def query(v, h, pin):
        w = np.zeros_like(v)
        for x in range(n):
            u = v[..., x * V : (x + 1) * V]
            l = L(x, h)
            w[..., x * V : (x + 1) * V] = (
                Ox(u, x)
                if x in Hs(h)
                else l * Ox(u, x) + (1 - l) * Sx(Ox(Sx((1 - l) * u, x), x), x) if pin else Sx(Ox(Sx(u, x), x), x)
            )
        return w

    def rec(v, h, x):
        for y in range(V):
            w = np.zeros_like(v)
            i = (slice(None),) * x + (y,)
            w[i] = v[i]
            if abs(w).max() > 1e-13:
                yield h + (('r', x, y),), w

    pick = lambda h: random.Random(str((seed, h))).choice([x for x in range(n) if x not in Hs(h)])
    rt = lambda h: h + (('l', (lambda r: (r.randrange(2), r.randrange(V)))(random.Random(str((seed, h, 'l'))))),)

    def pin(v, h, k, j, out):
        if abs(v).max() < 1e-13:
            return
        if k == len(plan):
            out[h, j] = out.get((h, j), 0) + v
            return
        s = plan[k]
        if s == 'q':
            pin(query(U(h + (k,), v), h, 1), h, k + 1, j, out)
        elif s == 'l':
            pin(v, rt(h), k + 1, j, out)
        else:
            x = pick(h)
            l = L(x, h)
            lh = L(x, h, 'H')
            for t, w in ((1, lh * v), (0, (l - lh) * v + (1 - l) * Sx((1 - l) * v, x))):
                for h2, u in rec(w, h, x):
                    pin(u, h2, k + 1, j + t, out)

    G = co.defaultdict(list)
    rest = co.defaultdict(lambda: 0)
    fin = {}

    def plain(v, h, k):
        if abs(v).max() < 1e-13:
            return
        if k == len(plan):
            fin[h] = v
            return
        s = plan[k]
        if s == 'q':
            u = U(h + (k,), v)
            o = {}
            pin(query(u, h, 0) - query(u, h, 1), h, k + 1, 0, o)
            for (hh, j), w in o.items():
                rest[hh] = rest[hh] + w
            plain(query(u, h, 0), h, k + 1)
        elif s == 'l':
            plain(v, rt(h), k + 1)
        else:
            x = pick(h)
            l = L(x, h)
            lh = L(x, h, 'H')
            e = Sx(v, x) - v
            for t, w in ((1, lh * e), (0, (l - lh) * e + (1 - l) * Sx(l * v, x))):
                o = {}
                for h2, u in rec(w, h, x):
                    pin(u, h2, k + 1, 0, o)
                for (hh, j), u in o.items():
                    if t:
                        G[hh].append((k, j, u))
                    else:
                        rest[hh] = rest[hh] + u
            for h2, u in rec(Sx(v, x), h, x):
                plain(u, h2, k + 1)

    v = np.zeros([V + 1] * n + [A], complex)
    v[(V,) * n + (0,)] = 1
    plain(v, (), 0)
    o = {}
    pin(v, (), 0, 0, o)
    pe = co.defaultdict(lambda: 0)
    for (h, j), w in o.items():
        pe[h] = pe[h] + w
    tele = max(
        np.abs(fin.get(h, 0) - pe[h] - rest[h] - sum(u for *_, u in G[h])).max()
        for h in set(fin) | set(pe) | set(G) | set(rest)
    )
    ip = lambda f: max(
        [abs(np.vdot(a[2], b[2])) for l in G.values() for a, b in itertools.combinations(l, 2) if f(a, b)] + [0]
    )
    return (
        tele,
        ip(lambda a, b: a[1] == b[1]),
        ip(lambda a, b: a[0] == b[0]),
        ip(lambda a, b: 1),
        max([e[1] for l in G.values() for e in l] + [0]),
    )


for mode, plan in [
    ('a', 'qccc'),
    ('a', 'qcqcc'),
    ('b', 'lqclcc'),
    ('b', 'qlcqlcc'),
    ('b', 'llqqccc'),
    ('b', 'lcqlqcc'),
]:
    r = [go(mode, plan, s) for s in range(25)]
    print(
        mode,
        plan,
        'telescope %.0e same j %.0e same i %.0e ungrouped %.0e hits<= %d q %d'
        % (tuple(max(x[i] for x in r) for i in range(5)) + (plan.count('q'),)),
    )
# four cells: one stays in D to the end
for mode, plan in [('a', 'qcqcc'), ('b', 'lqqclcc'), ('b', 'qlcqlcc')]:
    r = [go(mode, plan, s, 4, 3) for s in range(12)]
    print(
        'n=4',
        mode,
        plan,
        'telescope %.0e same j %.0e same i %.0e ungrouped %.0e hits<= %d q %d'
        % (tuple(max(x[i] for x in r) for i in range(5)) + (plan.count('q'),)),
    )
