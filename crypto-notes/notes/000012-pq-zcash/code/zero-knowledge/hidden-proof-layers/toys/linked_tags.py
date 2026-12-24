#!/usr/bin/env python3
# A variant that the prototypes do not use: tag levels that are linked, so that one level's opened points fix the next
# one's.
# Over GF(2^16), tests the verifier's weights, the reader on logs with junk, and the masks.
import random

random.seed(2)
M = 16
P = 0x1100B
Q = 1 << M
EX = [0] * (2 * Q)
LG = [0] * Q
x = 1
for i in range(Q - 1):
    EX[i] = EX[i + Q - 1] = x
    LG[x] = i
    x <<= 1
    if x & Q:
        x ^= P
mu = lambda a, b: EX[LG[a] + LG[b]] if a and b else 0
iv = lambda a: EX[Q - 1 - LG[a]]
s1 = lambda a: mu(a, a) ^ a


def sc(a, c):
    for _ in range(c):
        a = s1(a)
    return a


B = [1]
for i in range(M - 1):
    B.append(next(b for b in range(2, Q) if s1(b) == B[-1]))  # Cantor basis


def om(i):
    r = 0
    b = 0
    while i:
        r ^= B[b] * (i & 1)
        i >>= 1
        b += 1
    return r


def ev(f, y):  # novel basis
    f = list(f)
    while len(f) > 1:
        if len(f) & 1:
            f.append(0)
        f = [f[2 * i] ^ mu(y, f[2 * i + 1]) for i in range(len(f) // 2)]
        y = s1(y)
    return f[0] if f else 0


def solve(A, n):
    A = [r[:] for r in A]
    piv = []
    r = 0
    for c in range(n):
        j = next((j for j in range(r, len(A)) if A[j][c]), None)
        if j is None:
            continue
        A[r], A[j] = A[j], A[r]
        k = iv(A[r][c])
        A[r] = [mu(k, t) for t in A[r]]
        for j in range(len(A)):
            if j != r and A[j][c]:
                k = A[j][c]
                A[j] = [s ^ mu(k, t) for s, t in zip(A[j], A[r])]
        piv.append(c)
        r += 1
    return A, piv


bas = lambda y, k: [ev([0] * i + [1], y) for i in range(k)]


def interp(pts, k):
    A, p = solve([bas(y, k) + [v] for y, v in pts[:k]], k)
    return [A[i][k] for i in range(k)]


def pmul(u, f):
    k = len(u) + len(f) - 1
    return interp([(om(i), mu(ev(u, om(i)), ev(f, om(i)))) for i in range(k)], k)


def split(f, c):
    A = 1 << c
    f = f + [0] * (-len(f) % A)
    return [f[a::A] for a in range(A)]


def fold(Ps, us):
    o = Ps[0] + [0] * (len(us[0]) - 1)
    for u, p in zip(us, Ps[1:]):
        o = [a ^ b for a, b in zip(o, pmul(u, p))]
    return o


def decode(pts, k, A):  # errors and erasures (Berlekamp-Welch, component by component, monomial locator)
    e = (len(pts) - k) // 2
    if e < 0:
        return None
    out = []
    for a in range(A):
        pw = lambda y, n: [EX[(LG[y] * i) % (Q - 1)] if y else int(i == 0) for i in range(n)]
        R, p = solve([pw(y, k + e) + [mu(s[a], t) for t in pw(y, e + 1)] for y, s in pts], k + 2 * e)
        E = [0] * e + [1]
        for i, c in enumerate(p):
            if c >= k + e:
                E[c - k - e] = R[i][-1]
        good = [(y, s[a]) for y, s in pts if __import__('functools').reduce(lambda r, c: mu(r, y) ^ c, reversed(E), 0)]
        if len(good) < k:
            return None
        out.append(interp(good, k))
    return out


LV = [(2, 256, 0), (1, 128, 1), (1, 256, 0), (1, 128, 1)]  # (c, N, linked)
J = 3
K1 = 64


def run(keep, junk, fb):
    f = [random.randrange(Q) for _ in range(K1)]
    f1 = f[:]
    lv = []
    for c, N, l in LV:
        Ps = split(f, c)
        D = [om(i) for i in range(N)]
        sym = {y: tuple(ev(p, y) for p in Ps) for y in D}
        k = len(Ps[0])
        log = [(y, sym[y]) for y in random.sample(D, keep(k))]
        dirs = [random.randrange(Q) for _ in Ps]
        for _ in range(junk):
            y = random.choice(D)
            t = random.randrange(1, Q)
            log.append((y, tuple(a ^ mu(t, b) for a, b in zip(sym[y], dirs))))
        us = [[random.randrange(Q) for _ in range(J)] for _ in Ps[1:]]
        f = fold(Ps, us)
        lv.append((c, D, sym, set(log), us, k))
    # reader
    g = f
    hits = 0
    for c, D, sym, log, us, k in reversed(lv):
        sv = {}
        for y, s in log:
            t = s[0]
            for u, b in zip(us, s[1:]):
                t ^= mu(ev(u, y), b)
            if (t ^ ev(g, y)) >> fb == 0:
                sv.setdefault(y, set()).add(s)
        hits = max(hits, sum(1 for y, S in sv.items() if S != {sym[y]}))
        Ps = decode([(y, next(iter(S))) for y, S in sv.items() if len(S) == 1], k, 1 << c)
        if Ps is None:
            return 0, hits
        g = [Ps[i % (1 << c)][i >> c] for i in range(k << c)]
    return int(g[:K1] == f1), hits


# rebuild and forward weights
ok = 0
for _ in range(5):
    f = [random.randrange(Q) for _ in range(K1)]
    r = [random.randrange(Q) for _ in range(6)]
    us = [[[random.randrange(Q) for _ in range(J)] for _ in range((1 << c) - 1)] for c, _, _ in LV]
    pos = []
    for i, (c, N, l) in enumerate(LV):
        pos.append([sc(y, c) for y in pos[-1]] if l else [om(random.randrange(N)) for _ in range(3)])
    ze = [[[random.randrange(Q) for _ in range(1 << c)] for _ in range(3)] for c, _, _ in LV]
    xi = random.randrange(Q)

    def fun(f):
        v = 0
        S = []
        for i, (c, N, l) in enumerate(LV):
            Ps = split(f, c)
            S.append([[ev(p, y) for p in Ps] for y in pos[i]])
            for q in range(3):
                for a in range(1 << c):
                    v ^= mu(ze[i][q][a], S[-1][q][a])
            f = fold(Ps, us[i])
        return v ^ ev(f, xi), S

    v, S = fun(f)
    good = all(y in {om(i) for i in range(LV[i2][1])} for i2 in range(4) for y in pos[i2])
    for i in (0, 2):
        for q in range(3):
            y = pos[i][q]
            t = ev(S[i + 1][q], y)
            for u, b in zip(us[i], S[i][q][1:]):
                t ^= mu(ev(u, y), b)
            good &= t == S[i][q][0]
    eq = [1]
    for rb in r:
        eq = [mu(e, 1 ^ rb) for e in eq] + [mu(e, rb) for e in eq]
    want = fun(eq)[0]
    Bp = [1]
    b = 0
    got = 0
    T = lambda y, b0: __import__('functools').reduce(mu, [1 ^ r[j] ^ mu(r[j], sc(y, j - b0)) for j in range(b0, 6)], 1)
    for i, (c, N, l) in enumerate(LV):
        lo = [1]
        for rb in r[b : b + c]:
            lo = [mu(e, 1 ^ rb) for e in lo] + [mu(e, rb) for e in lo]
        C = split(pmul(Bp, lo), c)
        b += c
        for q in range(3):
            for a in range(1 << c):
                got ^= mu(ze[i][q][a], mu(ev(C[a], pos[i][q]), T(pos[i][q], b)))
        Bp = fold(C, us[i])
    got ^= mu(ev(Bp, xi), T(xi, b))
    ok += good and got == want
print('rebuild and forward weights', ok, '/5')
e = 3
for nm, keep, junk, fb in (
    ('k+e, no junk', lambda k: k + e, 0, 0),
    ('k, no junk', lambda k: k, 0, 0),
    ('k-1', lambda k: k - 1, 0, 0),
    ('k+e, junk 300, filter 8 bits', lambda k: k + e, 300, 8),
    ('k+e, junk 1500, filter 8 bits', lambda k: k + e, 1500, 8),
):
    R = [run(keep, junk, fb) for _ in range(30)]
    print(
        nm,
        'read',
        sum(a for a, h in R),
        '/30; runs with hits <= e',
        sum(h <= e for a, h in R),
        'read among them',
        sum(a for a, h in R if h <= e),
    )


# masks: rank of the opened symbols as a function of the mask block alone, and of the whole vector. The block hides the
# rest exactly when the two ranks are equal, so (15, 15) passes and (15, 16) fails. The block of 32 is a control that is
# too short.
def rank_view(Ml):
    us = [[[random.randrange(Q) for _ in range(J)] for _ in range((1 << c) - 1)] for c, _, _ in LV]
    pos = []
    for i, (c, N, l) in enumerate(LV):
        pos.append([sc(y, c) for y in pos[-1]] if l else [om(i) for i in random.sample(range(0, N, 2), 2)])

    def view(f):
        o = []
        for i, (c, N, l) in enumerate(LV):
            Ps = split(f, c)
            o += [ev(p, y) for p in Ps for y in pos[i]]
            f = fold(Ps, us[i])
        return o

    K = 160
    cols = [view([0] * i + [1] + [0] * (K - 1 - i)) for i in range(K)]
    rk = lambda C: len(solve(C, len(C[0]))[1])
    return rk(cols[:Ml]), rk(cols)


for Ml in (128, 96, 32):
    print('mask block', Ml, '(rule: 32 x 4 = 128) rank on block, on all', [rank_view(Ml) for _ in range(3)])
