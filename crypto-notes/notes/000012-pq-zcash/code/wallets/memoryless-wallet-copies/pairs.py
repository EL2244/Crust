# toy-size checks of the pair bound, the tournament and the bound on undated lists
import random, itertools, math

R = random.Random(1)


# pair bound (Theorem 2) and its stagewise form (Theorem 3(a)): random lone-run systems. vertex: cells c[0..r], watch
# sets w[0..r-1]; all succeed; final cell among q.
def bad(u, v, r):
    for j in range(r + 1):
        if u[0][j] == v[0][j]:
            return j
        if j < r and (v[0][j] in u[1][j] or u[0][j] in v[1][j]):
            return None
    return None


def share_unseen(u, v, j):
    for i in range(j):
        if v[0][i] in u[1][i] or u[0][i] in v[1][i]:
            return False
    return u[0][j] == v[0][j]


worst_pair = 9
worst_stage = 9
for it in range(4000):
    r = R.choice([1, 2])
    q = R.choice([1, 2, 3])
    t = [R.choice([1, 2]) for _ in range(r)]
    n = R.randint(3, 40)
    sz = [R.randint(2, 30) for _ in range(r)] + [q]
    V = []
    for _ in range(n):
        c = [R.randrange(s) for s in sz]
        w = [set(R.sample([x for x in range(sz[i]) if x != c[i]], min(t[i], sz[i] - 1))) for i in range(r)]
        V.append((c, w))
    B = [[bad(u, v, r) is not None for v in V] for u in V]
    mu = [R.random() for _ in V]
    s = sum(mu)
    mu = [x / s for x in mu]
    for _ in range(200):  # replicator descent on Pr[bad]
        d = [sum(mu[b] for b in range(n) if not B[a][b]) + 1e-9 for a in range(n)]
        mu = [m * x for m, x in zip(mu, d)]
        s = sum(mu)
        mu = [x / s for x in mu]
    pb = sum(mu[a] * mu[b] for a in range(n) for b in range(n) if B[a][b])
    W = math.prod(1 + 2 * x for x in t)
    worst_pair = min(worst_pair, pb * q * W)
    e = [sum(mu[a] * mu[b] for a in range(n) for b in range(n) if share_unseen(V[a], V[b], j)) for j in range(r + 1)]
    Vj = [2 * t[j] * math.prod(1 + 2 * x for x in t[j + 1 :]) for j in range(r)] + [1]
    worst_stage = min(worst_stage, 2 * sum(math.sqrt(q * a * b) for a, b in zip(Vj, e)))
print('pair law: min Pr[bad] qW =', round(worst_pair, 4), ' stagewise form: min right side =', round(worst_stage, 4))
# the cyclic tournament meets 1/(qW)
for q, t in [(1, [1]), (2, [1, 2]), (3, [2, 1])]:
    r = len(t)
    L = list(itertools.product(range(q), *[range(2 * x + 1) for x in t[::-1]]))

    def mk(l):
        c = [l[: len(l) - i] for i in range(r + 1)]
        w = [{c[i][:-1] + ((c[i][-1] + d) % (2 * t[i] + 1),) for d in range(1, t[i] + 1)} for i in range(r)]
        return (c, w)

    V = [mk(l) for l in L]
    pb = sum(bad(u, v, r) is not None for u in V for v in V) / len(V) ** 2
    print('tournament', q, t, pb * q * math.prod(1 + 2 * x for x in t))


# tournament (Theorem 4(a)) under false tables, drops and forks; mut names the rule left out
def tournament(mut, trials=20000):
    hits = 0
    for _ in range(trials):
        r = 2
        k = R.randint(2, 5)
        leaves = R.sample(list(itertools.product(range(3), range(3))), k)
        runs = [dict(l=l, z=('g',), alive=True) for l in leaves]
        names = []
        for i in range(r):
            nm = lambda u, d=0, i=i: (
                u['z'] if mut != 'noz' else None,
                i,
                u['l'][: 2 - i - 1] + ((u['l'][2 - i - 1] + d) % 3,),
            )
            posted = [nm(u) for u in runs if u['alive']]
            names += posted
            tabs = [frozenset(x for x in posted if R.random() < 0.7) for _ in range(2)]
            for u in runs:
                if not u['alive']:
                    continue
                T = R.choice(tabs)
                if (mut != 'noown' and nm(u) not in T) or nm(u, 1) in T:
                    u['alive'] = False
                    continue
                u['z'] = (T,) if mut == 'nochain' else (u['z'], T)
        names += [(u['z'] if mut != 'noz' else None, 'item') for u in runs if u['alive']]
        hits += len(names) != len(set(names))
    return hits


print({m: tournament(m) for m in ['none', 'noz', 'noown', 'nochain']})
# undated lists (Theorem 7(c)): M=3,n=2,alpha=1 game value: most sends survived with q names
from functools import lru_cache


def surv(q):
    # state: each channel's potential and lock. The wallet picks the locks; moving a channel costs a name. It loses when
    # a potential must fall below 1.
    @lru_cache(None)
    def f(st, depth):
        if depth == 0:
            return True
        ph, gr = st
        for ng in itertools.product(range(2), repeat=3):
            p = [x - (g is not None and g != h) for x, g, h in zip(ph, gr, ng)]
            if min(p) < 1:
                continue
            ok = True
            for c in range(3):
                p2 = [q if i == c else p[i] - (ng[i] == ng[c]) for i in range(3)]
                g2 = [None if ng[i] == ng[c] else ng[i] for i in range(3)]
                if not f((tuple(p2), tuple(g2)), depth - 1):
                    ok = False
                    break
            if ok:
                return True
        return False

    d = 0
    while d < 200 and f(((q,) * 3, (None,) * 3), d + 1):
        d += 1
    return d


print(
    'sends survived, q=1..7:',
    [surv(q) for q in range(1, 8)],
    'bound binom(q+1,2):',
    [math.comb(q + 1, 2) for q in range(1, 8)],
)
