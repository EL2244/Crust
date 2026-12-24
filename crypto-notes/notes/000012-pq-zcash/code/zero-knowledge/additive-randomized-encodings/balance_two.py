# packed two-party balance test over GF(2^11)[x]/Z, deg Z=5 irreducible
import random, sys, time

R = random.Random(1)
q = 2048
EX = [0] * (2 * q)
LG = [0] * q
x = 1
for i in range(q - 1):
    EX[i] = EX[i + q - 1] = x
    LG[x] = i
    x <<= 1
    if x & q:
        x ^= 0x805
assert len(set(EX[: q - 1])) == q - 1
mul = lambda a, b: EX[LG[a] + LG[b]] if a and b else 0
inv = lambda a: EX[q - 1 - LG[a]]


def pmul(a, b, n=None):
    o = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        if u:
            for j, v in enumerate(b):
                o[i + j] ^= mul(u, v)
    return o[:n]


def padd(a, b):
    if len(a) < len(b):
        a, b = b, a
    return [u ^ (b[i] if i < len(b) else 0) for i, u in enumerate(a)]


def pmod(a, Z):
    a = a[:]
    m = len(Z) - 1
    while len(a) > m:
        t = a.pop()
        for j in range(m):
            a[len(a) - m + j] ^= mul(t, Z[j])
    return a + [0] * (m - len(a))


def ev(a, x):
    o = 0
    for u in reversed(a):
        o = mul(o, x) ^ u
    return o


rv = lambda n: [R.randrange(q) for _ in range(n)]
while True:  # prime degree 5: no root and x^(q^5)=x
    Z = rv(5) + [1]
    if any(ev(Z, x) == 0 for x in range(q)):
        continue
    h = [0, 1, 0, 0, 0]
    for _ in range(55):
        h = pmod(pmul(h, h), Z)
    if h == [0, 1, 0, 0, 0]:
        break
io = lambda v: [((v + 2**51 if abs(v) < 2**51 else 0) >> (11 * i)) & 2047 for i in range(5)]


def st(A, D):
    g = [1]
    U = [0] * (D + 1)
    for e in A:
        g = pmul(g, [1, e])
        w = R.randrange(q)
        for j in range(D + 1):
            U[j] ^= w
            w = mul(w, e)
    return g, U


for D, N, t, s in ((10, 101, 39, 53), (10, 188, 78, 101)):
    xs = range(N)
    P = [1]
    for x in xs:
        P = pmul(P, [x, 1])
    Lg = []
    for x in xs:  # Lagrange basis mod Z, precomputed once
        b = [0] * N
        c = 0
        for i in range(N, 0, -1):
            c = P[i] ^ mul(c, x)
            b[i - 1] = c
        Lg.append(pmod([mul(u, inv(ev(b, x))) for u in b], Z))
    ok = 0
    T = 200
    t1 = t2 = t3 = 0
    for it in range(T):
        v1, v2 = (R.randrange(-(2**51) + 1, 2**51) for _ in range(2))
        V = v1 + v2 + (it % 2) * R.choice([1, -1, 2**52])
        a = time.time()
        G = [0]
        while not any(G):
            G = rv(5)
        X = pmod(pmul(G, io(V - v1)), Z)
        Xh = padd(X, pmul(Z, rv(N - 5)))
        Gh = padd(G, pmul(Z, rv(t)))
        y1 = []
        for x in xs:
            g, U = st(rv(D // 2), D)
            c = ev(Gh, x)
            U[D - 1] ^= c
            U[D] ^= ev(Xh, x) ^ mul(g[1], c)
            y1.append((g, U))
        b = time.time()
        bh = padd(io(v2), pmul(Z, rv(s)))
        y2 = []
        for x in xs:
            B = rv(D // 2 - 1)
            u = ev(bh, x)
            for e in B:
                u ^= e
            y2.append(st(B + [u], D))
        c = time.time()
        z = [0] * 5
        for (g, U), (h, W), l in zip(y1, y2, Lg):
            o = 0
            for p, u, w in zip(reversed(pmul(g, h)), U, W):
                o ^= mul(p, u ^ w)
            z = padd(z, [mul(o, u) for u in l])
        d = time.time()
        t1 += b - a
        t2 += c - b
        t3 += d - c
        ok += (not any(z)) == (it % 2 == 0)
    print('N', N, 'bytes', N * 21 * 11 / 8, 'correct', ok, '/', T)
    print(
        'two-party test, N %d: encode %.1f ms (party 1), %.1f ms (party 2), sum and decode %.1f ms'
        % (N, t1 / T * 1e3, t2 / T * 1e3, t3 / T * 1e3),
        file=sys.stderr,
    )
