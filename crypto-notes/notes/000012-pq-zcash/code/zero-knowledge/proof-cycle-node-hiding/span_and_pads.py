# Exact toy tests: spans of eq values, the salted digest and the padded fold. Fields GF(2^k) by tables.
import itertools, random, math
from collections import Counter


def field(k, poly):
    def mul(a, b):
        r = 0
        while b:
            if b & 1:
                r ^= a
            a <<= 1
            b >>= 1
            if a >> k:
                a ^= poly
        return r

    return [[mul(a, b) for b in range(1 << k)] for a in range(1 << k)]


def rank2(v):
    p = {}
    for x in v:
        while x:
            t = x.bit_length()
            if t in p:
                x ^= p[t]
            else:
                p[t] = x
                break
    return len(p)


def eqt(M, r):
    t = [1]
    for x in r:
        t = [M[e][1 ^ x] for e in t] + [M[e][x] for e in t]
    return t


# Span over K: K=GF(2),GF(4) in F=GF(8),GF(64); span over K of 2^n values iff two coins outside K
for kk, k, poly, n in ((1, 3, 0b1011, 4), (2, 6, 0b1000011, 3)):
    M = field(k, poly)
    pw = lambda a, e: a if e == 0 else pw(M[a][a], e - 1)
    K = [a for a in range(1 << k) if pw(a, kk) == a]
    bad = 0
    for r in itertools.product(range(1 << k), repeat=n):
        full = rank2([M[c][e] for e in eqt(M, r) for c in K]) == k
        bad += full != (sum(x not in K for x in r) >= 2)
    print('span over K, |K|', len(K), 'coins', n, 'all points, exceptions', bad)
# Span over F_2, scaled: F=GF(64): stages 1->2->4->6, fail 4/64,16/64,16/64; exact chance by recursion on subspaces
M = field(6, 0b1000011)
from functools import lru_cache
from fractions import Fraction as Fr


def span(b):
    s = {0}
    for x in b:
        if x not in s:
            s |= {x ^ y for y in s}
    return frozenset(s)


@lru_cache(None)
def miss(U, c):
    if len(U) == 64:
        return Fr(0)
    if c == 0:
        return Fr(1)
    return sum(miss(span(list(U) + [M[r][u] for u in U]), c - 1) for r in range(64)) / 64


f = [Fr(4, 64), Fr(16, 64), Fr(16, 64)]


@lru_cache(None)
def bd(s, c):
    return Fr(0) if s == 3 else Fr(1) if c == 0 else f[s] * bd(s, c - 1) + bd(s + 1, c - 1)


for c in (3, 4, 5, 6):
    print('span over F_2, scaled, coins', c, 'exact', float(miss(span([1]), c)), 'bound', float(bd(0, c)))
# Salted digest and padded fold: K=F=GF(4); digest 1 word (2 bits), salt e words, delta=4^(1-e); m=2 padded rounds
M = field(2, 0b111)
R = range(4)


def KLu(c, n):
    t = sum(c.values())
    return sum(v / t * math.log(v / t * n) for v in c.values())


def run(e, H1, H2, C, mode, Mt, cl):
    out = Counter()
    ok = True
    for pi in itertools.product(R, repeat=2):
        for kap in itertools.product(R, repeat=e):
            for k in R:
                for s in itertools.product(R, repeat=e):
                    if mode == 'T0':
                        kap_ = (0,) * e
                    else:
                        kap_ = kap
                    y = H1(pi) ^ k
                    for a, b in zip(kap_, s):
                        y ^= M[a][b]
                    d = H2(y, s, kap_ if mode == 'readsT' else None, k)
                    st = (kap_, k, d)
                    mu = C(st, 'mu')
                    w = [cl[0][i] ^ M[mu][cl[1][i]] for i in range(4)]
                    t = list(Mt)
                    c = 0
                    for a, b in zip(w, t):
                        c ^= M[a][b]
                    p = []
                    for r in range(2):
                        h0 = h2 = 0
                        for i in range(0, len(w), 2):
                            h0 ^= M[w[i]][t[i]]
                            h2 ^= M[w[i] ^ w[i + 1]][t[i] ^ t[i + 1]]
                        st = (st, h0, h2)
                        x = C(st, r) ^ (0 if mode == 'nopad' else pi[r])
                        p.append(x)
                        c = h0 ^ M[x][c ^ h2] ^ M[M[x][x]][h2]
                        w = [w[i] ^ M[x][w[i] ^ w[i + 1]] for i in range(0, len(w), 2)]
                        t = [t[i] ^ M[x][t[i] ^ t[i + 1]] for i in range(0, len(t), 2)]
                    ok &= M[w[0]][t[0]] == c
                    out[tuple(p)] += 1
    return KLu(out, 16), ok


random.seed(1)


def rnd():
    T = {}
    return lambda *a: T.setdefault(a, random.randrange(4))


def base(st):
    while len(st) == 3 and isinstance(st[0][0], tuple):
        st = st[0]
    return st


def undo(y, s, kap, k):
    for a, b in zip(kap, s):
        y ^= M[a][b]
    return y


for e in (2, 3):
    worst = 0
    allok = True
    for tr in range(12 if e == 2 else 4):
        Mt = [random.randrange(4) for _ in R]
        cl = [[random.randrange(4) for _ in R] for _ in range(2)]
        g = rnd()
        h = rnd()
        u = rnd()
        for H1 in (lambda p: p[0], lambda p: g(p), lambda p: 0):
            for H2 in (
                lambda y, s, a, k: y,
                lambda y, s, a, k: h(y, s),
                lambda y, s, a, k: y if not any(s) else 0,
                lambda y, s, a, k: M[y][s[0]],
            ):
                for C in (lambda st, r: u(st, r), lambda st, r: base(st)[2] ^ base(st)[1], lambda st, r: 0):
                    kl, ok = run(e, H1, H2, C, '', Mt, cl)
                    worst = max(worst, kl)
                    allok &= ok
    print('padded fold, salt words', e, 'worst KL', round(worst, 5), 'bound', 4.0 ** (1 - e), 'last row holds', allok)
C = lambda st, r: base(st)[2] ^ base(st)[1]
Mt = [1, 2, 3, 1]
cl = [[1, 0, 2, 3], [2, 2, 1, 0]]
print(
    'controls, e=3, bound',
    1 / 16,
    ': T=0',
    round(run(3, lambda p: p[0], lambda y, s, a, k: y, C, 'T0', Mt, cl)[0], 3),
    ' hash reads T',
    round(run(3, lambda p: p[0], lambda y, s, a, k: undo(y, s, a, k), C, 'readsT', Mt, cl)[0], 3),
    ' no pad',
    round(run(3, lambda p: p[0], lambda y, s, a, k: y, lambda st, r: 0, 'nopad', Mt, cl)[0], 3),
)
