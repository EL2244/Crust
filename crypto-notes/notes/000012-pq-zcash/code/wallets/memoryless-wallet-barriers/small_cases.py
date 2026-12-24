# Exact small-case checks of the kernel, span, colour, download and star steps; standard library only
import math, random, itertools
from fractions import Fraction as Fr

lg = math.log2


def d(a, b):
    s = 0
    if a > 0:
        s += a * lg(a / b)
    if a < 1:
        s += (1 - a) * lg((1 - a) / (1 - b))
    return s


R = random.Random(1)


def dist(n):
    w = [R.randint(0, 6) for _ in range(n)]
    if sum(w) == 0:
        w[0] = 1
    return [Fr(x, sum(w)) for x in w]


# the advantage of the kernel test equals E|mu-m|^2/2
bad = 0
for _ in range(200):
    A, C = 3, 4
    pa = dist(A)
    S = [dist(C) for _ in range(A)]
    f = [(Fr(R.randint(-7, 7), 10), Fr(R.randint(-7, 7), 10)) for _ in range(C)]
    ip = lambda x, y: x[0] * y[0] + x[1] * y[1]
    adv = 0
    for a0 in range(A):
        for a1 in range(A):
            for c in range(C):
                for x0 in range(C):
                    for x1 in range(C):
                        p = Fr(1, 2) + (ip(f[c], f[x0]) - ip(f[c], f[x1])) / 4
                        adv += pa[a0] * pa[a1] * S[a0][x0] * S[a1][x1] * (S[a0][c] - S[a1][c]) * p
    mu = [tuple(sum(S[a][c] * f[c][i] for c in range(C)) for i in (0, 1)) for a in range(A)]
    m = tuple(sum(pa[a] * mu[a][i] for a in range(A)) for i in (0, 1))
    var = sum(pa[a] * ((mu[a][0] - m[0]) ** 2 + (mu[a][1] - m[1]) ** 2) for a in range(A))
    bad += adv != var / 2
print('kernel identity mismatches', bad, 'of 200')


# at most d of J+1 vectors lie outside the span of the others (GF(2), exhaustive)
def span(vs):
    s = {0}
    for v in vs:
        s |= {x ^ v for x in s}
    return s


mx = 0
for vs in itertools.product(range(8), repeat=5):
    mx = max(mx, sum(vs[i] not in span(vs[:i] + vs[i + 1 :]) for i in range(5)))
print('span count max (d=3,J+1=5)', mx)
# colour pairs
bad = 0
for g, q in ((5, 2), (6, 3), (7, 3)):
    for col in itertools.product(range(q), repeat=g):
        eq = sum(col[i] == col[j] for i in range(g) for j in range(g) if i != j)
        bad += Fr(eq, g * (g - 1)) < (Fr(g, q) - 1) / (g - 1)
print('colour violations', bad)
# download bounds (spent note; key shown): one query, one reply, static keys in [U], n entries; exact
viol = 0
tested = 0
for it in range(400):
    U, n, Q = R.choice([5, 6, 7]), 2, 2
    lam = R.choice([0, 0.05, 0.2])
    a = [[(1 - lam) / Q + (lam if (k % Q) == q else 0) for q in range(Q)] for k in range(U)]
    B = R.choice([2, 3, 4])
    cell = [[R.randrange(B) for _ in range(U)] for _ in range(Q)]
    rep = lambda q, M: frozenset(cell[q][x] for x in M)
    rej = lambda q, k, y: cell[q][k] in y
    Ms = list(itertools.product(range(U), repeat=n))
    pM = 1 / len(Ms)
    eps = sum(pM / U * a[k][q] * rej(q, k, rep(q, M)) for M in Ms for k in range(U) for q in range(Q))
    dl = sum(pM * max(0, a[M[0]][q] - a[M[1]][q]) for M in Ms for q in range(Q))
    ab = [sum(a[k][q] for k in range(U)) / U for q in range(Q)]
    dp = sum(max(0, a[k][q] - ab[q]) / U for k in range(U) for q in range(Q))

    def Hrep(world):
        t = 0
        for k in range(U):
            for q in range(Q):
                c = {}
                L = [M for M in Ms if world == 0 or M[0] == k]
                for M in L:
                    c[rep(q, M)] = c.get(rep(q, M), 0) + 1 / len(L)
                t += a[k][q] / U * sum(-p * lg(p) for p in c.values())
        return t

    if 0 < eps < 1 - dl:
        tested += 1
        viol += Hrep(1) < (n - 1) * d(1 - dl, eps) - 1e-9
    if 0 < eps + dp < 1:
        tested += 1
        viol += Hrep(0) < n * d(1, eps + dp) - 1e-9
print('download checks', tested, 'violations', viol)
# star step on all graphs up to 6 vertices
bad = 0
cases = 0
for m in (3, 4, 5, 6):
    P = list(itertools.combinations(range(m), 2))
    for mask in range(1, 1 << len(P)):
        E = [P[i] for i in range(len(P)) if mask >> i & 1]
        nb = [set() for _ in range(m)]
        for x, y in E:
            nb[x].add(y)
            nb[y].add(x)
        for a_ in range(m):
            if nb[a_] and all(nb[c] <= {a_} or nb[c] <= {b} for b in nb[a_] for c in range(m) if c not in (a_, b)):
                cases += 1
                bad += not any(all(z in e for e in E) for z in range(m))
print('star cases', cases, 'non-stars', bad)
