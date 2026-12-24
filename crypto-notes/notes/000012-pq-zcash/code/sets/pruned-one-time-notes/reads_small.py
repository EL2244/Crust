# Small exact or sampled cases of the read bounds and of their escapes.
import random, itertools
from math import log2, log, e
from collections import Counter, defaultdict

R = random.Random(5)
c = lambda th: (th * log(th) - th + 1) / log(2)


def H(d):
    return -sum(p * log2(p) for p in d.values() if p > 0)


def I(P, a, b, cn):
    m = [defaultdict(float) for _ in range(4)]
    for w, p in P:
        x, y, z = a(w), b(w), cn(w)
        m[0][x, z] += p
        m[1][y, z] += p
        m[2][x, y, z] += p
        m[3][z] += p
    return H(m[0]) + H(m[1]) - H(m[2]) - H(m[3])


# planted-version inequality: T=2, n=2, alphabet 4; the key side sends s(K), the data side answers the verdict;
# a=I(pi;K), b=I(pi;M)
viol = 0
A = range(4)
Ks = list(itertools.product(A, A))
Ms = list(itertools.product(A, repeat=4))
for it in range(300):
    g = R.choice((1, 2, 4, 16))
    s = {K: (K if g == 16 else (K[0] * g // 4, K[1] * g // 4) if it % 2 else R.randrange(g)) for K in Ks}
    pre = defaultdict(list)
    for K in Ks:
        pre[s[K]].append(K)
    tol = R.random()
    acc = {(x, M): sum(K[0] in M[:2] or K[1] in M[2:] for K in L) / len(L) <= tol for x, L in pre.items() for M in Ms}
    P = [((K, M), 1 / 4096) for K in Ks for M in Ms]
    pi = lambda w: (s[w[0]], acc[s[w[0]], w[1]])
    a = I(P, pi, lambda w: w[0], lambda w: 0)
    b = I(P, pi, lambda w: w[1], lambda w: 0)
    eps = 1 - sum(acc[s[K], M] for K in Ks for M in Ms) / 4096
    eta = sum(acc[s[K], M[:p] + (K[p // 2],) + M[p + 1 :]] for K in Ks for M in Ms for p in range(4)) / 16384
    for th in (0.01, 0.2, 0.5, 0.8, 0.95):
        r = 1 - eps - eta / th
        if r > 0 and b > 0:
            rhs = 2 * (r * log2(c(th) * r * 4 / b) - min(1, r * log2(e)))
            viol += a < rhs - 1e-9
print("planted-version violations", viol, "of 300 protocols")


# pivot censor, exact, iid hidden pivot law p; kap exposures before loss
def censor(p, kap, Tp):
    d = 4 * kap
    P = 0
    j = None
    for i, x in enumerate(p):
        if x >= d * max(P, 1 / Tp):
            j = i
            break
        P += x
    if j is None:
        return None
    s = [1] + [0] * kap
    for t in range(Tp):
        n = [0] * (kap + 1)
        n[kap] = s[kap]
        for u in range(kap):
            n[u] += s[u] * (1 - P - p[j])
            n[u + 1] += s[u] * p[j]
        s = n
    return s[kap]


w = 1
for _ in range(400):
    r = R.choice((1, 2, 3))
    kap = R.choice((1, 2))
    Tp = (4 * kap + 1) ** r + 1
    x = [R.random() ** R.choice((1, 4, 9)) for _ in range(r)]
    x.sort()
    p = [y / sum(x) for y in x]
    w = min(w, censor(p, kap, Tp))
print(
    "pivot censor: min Pr[kap exposures]",
    round(w, 3),
    ">= 0.5; ladder beyond the threshold: pivot found?",
    censor([9**j * 8 / (9**4 - 1) * 1 for j in range(4)], 3, 100),
)
# back-off: attempts that fit into 1540 slots when the mean wait doubles after each attempt
a = []
for _ in range(20000):
    t = u = 0
    while t < 1540:
        t += 1
        u += 1
        while R.random() > 1 / (2 * 2**u) and t < 1540:
            t += 1
        t += 1
    a.append(u)
print("back-off: most attempts in 1540 slots", max(a), "against slots/r", 1540 // 2)
# sumcheck reader: one proved probe; forgetful wallet rejected after a foreign plant
P = 2**31 - 1
m = 6


def fold(v, r):
    h = len(v) // 2
    return [(v[i] + r * (v[i + h] - v[i])) % P for i in range(h)]


def sc(u, Dp, Dv):
    cl = 0
    U = u
    for _ in range(m):
        g = [sum(x * y for x, y in zip(fold(U, t), fold(Dp, t))) % P for t in (0, 1, 2)]
        g[1] = (cl - g[0]) % P
        r = R.randrange(P)
        i2 = pow(2, -1, P)
        cl = (g[0] * (r - 1) * (r - 2) * i2 - g[1] * r * (r - 2) + g[2] * r * (r - 1) * i2) % P
        U = fold(U, r)
        Dp = fold(Dp, r)
        Dv = fold(Dv, r)
    return cl == U[0] * Dv[0] % P


res = Counter()
for _ in range(50):
    ix = R.sample(range(64), 26)
    u = [int(i in ix[:8]) for i in range(64)]
    D = [int(i in ix[8:24]) for i in range(64)]
    o = D[:]
    o[ix[0]] = 1
    f = D[:]
    f[ix[25]] = 1
    res['world0'] += sc(u, D, D)
    res['own'] += sc(u, o, o)
    res['forgetful,foreign'] += sc(u, D, f)
print("sumcheck reader accept counts /50", dict(res))
