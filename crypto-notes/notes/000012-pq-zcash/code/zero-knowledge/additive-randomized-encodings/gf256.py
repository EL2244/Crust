# GF(256) and polynomial arithmetic; st(A,D) is the multiset polynomial of A with noise along (1,e,...,e^D)
import random

rnd = random.Random(1)
q = 256
EX = [0] * (2 * q)
LG = [0] * q
x = 1
for i in range(q - 1):
    EX[i] = EX[i + q - 1] = x
    LG[x] = i
    x <<= 1
    if x & q:
        x ^= 0x11D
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


R = lambda n: [rnd.randrange(q) for _ in range(n)]


def st(A, D):
    g = [1]
    U = [0] * (D + 1)
    for e in A:
        g = pmul(g, [1, e])
        w = rnd.randrange(q)
        for j in range(D + 1):
            U[j] ^= w
            w = mul(w, e)
    return g, U


def interp(xs, ys):
    P = [1]
    N = len(xs)
    o = [0] * N
    for x in xs:
        P = pmul(P, [x, 1])
    for x, y in zip(xs, ys):
        b = [0] * N
        c = 0
        for i in range(N, 0, -1):
            c = P[i] ^ mul(c, x)
            b[i - 1] = c
        w = mul(y, inv(ev(b, x)))
        o = [u ^ mul(w, v) for u, v in zip(o, b)]
    return o
