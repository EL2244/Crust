# toy_lemmas.py : borrow rows, bad coins of the round forms on GF(16), the basis of B, the load test on random advice,
# fractions at the last level, the decoder
import random, itertools as it
from fractions import Fraction as Q
from math import isqrt
from collections import Counter

R = random.Random(3)


def fld(n, p):
    def m(a, b):
        r = 0
        while b:
            r ^= a * (b & 1)
            b >>= 1
            a <<= 1
            a ^= (a >> n) * p
        return r

    return m


c = Counter()
for j, u, h in it.product(range(32), range(32), range(16)):
    h *= 2
    c[j <= u, all((h >> d ^ h >> d + 1 ^ ((u ^ j) >> d) & ((h ^ j) >> d)) & 1 == 0 for d in range(5))] += 1
print('borrow rows, 5 bits: (j<=u, rows hold)', dict(c))
m = fld(4, 19)
T = [[m(a, b) for b in range(16)] for a in range(16)]
F = range(16)
w = Counter()
for e, a, b in it.product(range(1, 16), F, F):  # incoming defect e, errors a, b of the two read words
    for r in F:
        w['eq'] = max(w['eq'], sum(e ^ T[r ^ y][a] ^ T[r ^ T[y][y]][b] == 0 for y in F))
    w['sum'] = max(w['sum'], sum(a ^ T[y][e] ^ T[y ^ T[y][y]][b] == 0 for y in F))
    w['cross'] = max(w['cross'], sum(a ^ T[y][e] ^ T[T[y][y]][b] == 0 for y in F))
    w['factor'] = max(w['factor'], sum(e ^ T[a][b ^ y] == 0 for y in F))
print('most bad coins of 16', dict(w))
M = fld(128, 2**128 + 0x87)
piv = {}
B = [1]


def red(t, u):
    while t and t.bit_length() in piv:
        a, b = piv[t.bit_length()]
        t ^= a
        u ^= b
    return t, u


for i in range(1, 128):
    t, u = red(M(1 << i, 1 << i) ^ 1 << i, 1 << i)
    piv[t.bit_length()] = t, u
for i in range(31):
    t, u = red(B[-1], 0)
    assert not t
    B.append(u)
E = [M(M(B[i & 7], B[8] if i & 8 else 1), B[16] if i & 16 else 1) for i in range(32)]
G = E + B
for _ in range(32):
    G = [M(x, x) for x in G]
piv = {}
k = 0
for x in [M(e, 1 << d) for e in E for d in range(4)]:
    t, _ = red(x, 0)
    k += t > 0
    piv[t.bit_length()] = t, 0
print('e_c, beta_i in B:', G == E + B, ' rank of e_c x^d:', k)


def root(x, i):
    lo, hi = 0, 1 << 200
    while hi - lo > 1:
        a = lo + hi >> 1
        lo, hi = (lo, a) if Q(a, 1 << 200) ** i >= x else (a, hi)
    return Q(lo, 1 << 200)


c = Counter()
q = 2**128
# tightest advice that passes the test, or a test with one term cut; 2^g replaced by the left side itself
for _ in range(6000):
    Rr = R.choice([2, 4, 5, 8])
    nu = R.randrange(6, 23)
    k = R.randrange(2, 2**nu + 1)
    N = k * R.randrange(3, 3000)
    a = isqrt(N * (k - 1)) + 1 + R.randrange(1 + isqrt(N * k) // R.choice([3, 50, 5000]))
    j = R.randrange((a - k) // (Rr + 1) + 1) if a >= k else -1
    if j < 0 or a > N:
        continue
    J = N * (a - k + 1) // (a * a - N * (k - 1))
    D = R.randrange(1, 3000)
    x = J**3 * (Rr + nu - 1) ** (Rr + 3)
    u = 1
    if x >= q:
        continue
    u = int((x / D**3) ** (1 / Rr))
    while u**Rr * D**3 < x or u < 1:
        u += 1
    assert N * a + J * N * (k - 1) < (J + 1) * a * a and not N * a + (J - 1) * N * (k - 1) < J * a * a
    ex = D + 3 + (N - a) // (j + 1) + q * sum(root(Q(x, D**3 * q**Rr), i) for i in range(1, Rr + 1))
    g = Q(N, j + 1) + D + 1 + u + Rr
    c['holds', ex <= g] += 1
    c['u cut', ex <= g - u] += 1
    c['D cut', ex <= g - D] += 1
print('advice test', dict(c))
m = fld(5, 37)
T = [[m(a, b) for b in range(32)] for a in range(32)]
I = [0] + [T[a].index(1) for a in range(1, 32)]
ev = lambda p, x: p[0] ^ T[x][ev(p[1:], x)] if p else 0
c = Counter()
k, r, A = 2, 1, 6
Dm = range(14)
H = [*it.product(range(32), repeat=k)]
HV = {h: [ev(h, x) for x in Dm] for h in H}
# rows P_i / Delta on S (junk at a root of Delta): poles on or off the domain, degree k, or polynomials
for _ in range(400):
    kind = R.choice(['pole off', 'pole on', 'degree', 'poly', 'poly, junk'])
    th = R.randrange(14, 32) if kind == 'pole off' else R.randrange(14)
    f = [[R.randrange(32) for _ in range(k)] for _ in (0, 1)]
    n = [R.randrange(32), R.randrange(1, 32)]
    R.shuffle(n)
    U = [
        [
            (
                ev(f[i], x) ^ (T[n[i]][I[x ^ th]] if 'pole' in kind else T[n[i]][T[x][x]] if kind == 'degree' else 0)
                if x != th or kind in ('poly', 'degree')
                else R.randrange(32)
            )
            for x in Dm
        ]
        for i in (0, 1)
    ]
    for a_ in A, k + r - 1:
        ys = [
            y
            for y in range(32)
            if any(
                sum(s == U[0][x] ^ T[y][U[0][x] ^ U[1][x]] for x, s in enumerate(v)) >= a_
                and ('poly' not in kind or h != tuple(a ^ T[y][a ^ b] for a, b in zip(*f)))
                for h, v in HV.items()
            )
        ]
        c[kind, 'A' if a_ == A else 'k+r-1'] = max(c[kind, 'A' if a_ == A else 'k+r-1'], len(ys))
print('last level, most coins of 32 with a wrong h on the threshold', dict(c))
m = fld(8, 0x11B)
T = [[m(a, b) for b in range(256)] for a in range(256)]
I = [0] + [T[a].index(1) for a in range(1, 256)]
B = [1]
for i in range(7):
    B.append(next(x for x in range(256) if T[x][x] ^ x == B[-1]))


def X(l):
    r = 0
    for a in l:
        r ^= a
    return r


def P(l):
    r = 1
    for a in l:
        r = T[r][a]
    return r


om = [X(B[i] for i in range(8) if x >> i & 1) for x in range(256)]
c = Counter()
for _ in range(3000):
    k = R.randrange(2, 9)
    e = R.randrange(1, 5)
    o = 32 * R.randrange(4)
    Wn = om[o : o + 32]
    Y = R.sample([x for x in Wn if x], k + 2 * e)
    f = [[R.randrange(256) for _ in range(k)] for _ in range(3)]
    U = {x: [ev(g, x) for g in f] for x in Y}
    for x in Y[: R.randrange(e + 1)]:
        U[x] = [a ^ R.choice([0, R.randrange(256)]) for a in U[x]]
    mx = [R.randrange(256) for _ in f]
    z = {x: T[X(T[a][b] for a, b in zip(mx, U[x]))][P(x ^ y for y in Wn if y not in Y)] for x in Y}
    s = [X(T[z[x]][P([x] * i)] for x in Y) for i in range(2 * e)]
    C = [1]
    Bm = [1]
    L = 0
    sh = 1
    bb = 1
    for i in range(2 * e):
        d = X(T[C[j]][s[i - j]] for j in range(min(L, len(C) - 1) + 1))
        if not d:
            sh += 1
            continue
        t = C[:]
        C += [0] * (len(Bm) + sh - len(C))
        cf = T[d][I[bb]]
        for j, b in enumerate(Bm):
            C[j + sh] ^= T[cf][b]
        if 2 * L <= i:
            L = i + 1 - L
            Bm = t
            bb = d
            sh = 1
        else:
            sh += 1
    Z = [x for x in Y if ev(C, I[x])]
    ip = lambda i, x: X(T[U[a][i]][P(T[x ^ b][I[a ^ b]] for b in Z[:k] if b != a)] for a in Z[:k])
    ok = all(ip(i, x) == U[x][i] for i in range(3) for x in Z[k:])
    c[
        (
            'refused'
            if not ok
            else 'right' if all(ip(i, x) == ev(f[i], x) for i in range(3) for x in om[200 : 200 + k]) else 'WRONG'
        )
    ] += 1
print('decoder', dict(c))
