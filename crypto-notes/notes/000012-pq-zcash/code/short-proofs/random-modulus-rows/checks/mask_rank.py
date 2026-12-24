# Rank of the masks' map to the residue, the quotient of the response and the openings. K = GF(2^16); B = subfield
# GF(2^b), e = 16/b.
import random, sys

P = 0x1100B
EX = [0] * 131070
LG = [0] * 65536
x = 1
for i in range(65535):
    EX[i] = EX[i + 65535] = x
    LG[x] = i
    x <<= 1
    if x >> 16:
        x ^= P
mul = lambda a, b: 0 if a == 0 or b == 0 else EX[LG[a] + LG[b]]
inv = lambda a: EX[65535 - LG[a]]
pw = lambda a, n: (1 if n == 0 else 0) if a == 0 else EX[LG[a] * n % 65535]


def trim(a):
    a = a[:]
    while a and a[-1] == 0:
        a.pop()
    return a


def padd(a, b):
    if len(a) < len(b):
        a, b = b, a
    return [u ^ (b[i] if i < len(b) else 0) for i, u in enumerate(a)]


def pmul(a, b):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        if u:
            for j, v in enumerate(b):
                r[i + j] ^= mul(u, v)
    return r


def pdm(a, m):
    a = a[:]
    m = trim(m)
    n = len(m) - 1
    c = inv(m[-1])
    q = [0] * max(0, len(a) - n)
    for i in range(len(a) - 1, n - 1, -1):
        u = mul(a[i], c)
        q[i - n] = u
        if u:
            for j, v in enumerate(m):
                a[i - n + j] ^= mul(u, v)
    return q, (a + [0] * n)[:n]


def pgcd(a, b):
    a, b = trim(a), trim(b)
    while b:
        a, b = b, trim(pdm(a, b)[1])
    return a


def ev(a, x):
    r = 0
    for u in reversed(a):
        r = mul(r, x) ^ u
    return r


class Tw:
    def __init__(s, b):
        s.b = b
        s.e = 16 // b
        s.Q = 1 << b
        g = 65535 // (s.Q - 1)
        s.B = [0] + [EX[g * i] for i in range(s.Q - 1)]
        s.c = random.randrange(1, 65536)  # tau(y)=Tr_{K/B}(c y): any nonzero form
        s.k = [EX[i] for i in range(s.e)]
        # dual basis by solving the Gram system
        e = s.e
        G = [[s.tau(mul(s.k[i], s.k[j])) for j in range(e)] + [int(i == j) for j in range(e)] for i in range(e)]
        for i in range(e):
            p = next(r for r in range(i, e) if G[r][i])
            G[i], G[p] = G[p], G[i]
            c = inv(G[i][i])
            G[i] = [mul(c, u) for u in G[i]]
            for r in range(e):
                if r != i and G[r][i]:
                    c = G[r][i]
                    G[r] = [u ^ mul(c, v) for u, v in zip(G[r], G[i])]
        s.d = []
        for i in range(e):
            y = 0
            for j in range(e):
                y ^= mul(G[i][e + j], s.k[j])
            s.d.append(y)
        assert all(s.tau(mul(s.k[i], s.d[j])) == int(i == j) for i in range(e) for j in range(e))

    def tau(s, y):
        y = mul(y, s.c)
        r = 0
        for i in range(s.e):
            r ^= y
            y = pw(y, s.Q)
        return r


def rank(v):
    piv = {}
    r = 0
    for y in v:
        while y:
            h = y.bit_length()
            if h in piv:
                y ^= piv[h]
            else:
                piv[h] = y
                r += 1
                break
    return r


def pack(l):
    y = 0
    for u in l:
        y = y << 16 | u
    return y


def quot(W, U, M, p0, k):
    # first mask row + pi qu from the definition: coefficient of x^i in (U(x)-U(X))/(x-X) is sum_j U_(i+1+j) X^j; pi =
    # tau top(p0 .)
    s = len(M) - 1
    o = []
    for i in range(k):
        t = pdm(pmul(p0, U[i + 1 :]), M)[1] if any(U[i + 1 :]) else [0] * s
        o.append(W.tau(mul(W.d[0], U[i])) ^ W.tau(t[s - 1]))
    return o


def run(b, k, s, t, mode):
    W = Tw(b)
    R = lambda: random.randrange(65536)
    T = random.sample(W.B, t)
    off = [y for y in W.B if y not in T]
    while 1:
        M = [R() for _ in range(s)] + [1]
        p0 = [R() for _ in range(s)]
        if mode == 'rootT':
            M = pmul([T[0], 1], M[1:])
        if mode == 'rootOff':
            M = pmul([off[0], 1], M[1:])
        if mode in ('gcdT', 'gcdOff', 'gcd2'):
            f = [T[0], 1] if mode == 'gcdT' else [off[0], 1] if mode == 'gcdOff' else pmul([off[0], 1], [off[0], 1])
            Pi = pmul(f, [R() for _ in range(s + 1 - len(f))] + [W.d[0]])
            p0 = padd(Pi, [mul(W.d[0], u) for u in M])[:s]
        Pi = padd([mul(W.d[0], u) for u in M], p0)
        g = []
        for l in range(W.e):
            g = pgcd(g, [W.tau(mul(W.k[l], u)) for u in Pi])
        nr = sum(ev(M, y) == 0 for y in W.B)
        dg = len(g) - 1
        want = {'plain': (0, 0), 'rootT': (1, 0), 'rootOff': (1, 0), 'gcdT': (0, 1), 'gcdOff': (0, 1), 'gcd2': (0, 2)}[
            mode
        ]
        if (nr, dg) == want:
            break
    v = []
    for i in range(k):
        for bit in range(16):
            U = [0] * k
            U[i] = 1 << bit
            q = quot(W, U, M, p0, k)
            if bit == 0:  # closed form pp tau(U Pi / M)
                c = pdm(pmul(U, Pi), M)[0]
                assert q == [W.tau(u) for u in (c + [0] * k)[:k]]
            v.append(pack(pdm(U, M)[1] + [ev(U, y) for y in T] + q))
    return (W.e * s + W.e * t + k) - rank(v) // b - t  # forms that kill the image, beyond the t tests


if __name__ == '__main__':
    random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    from collections import Counter

    for b, s, t in ((8, 4, 3), (4, 4, 3), (2, 4, 3), (2, 5, 2), (4, 6, 5)):
        k = 2 * s + t
        for mode in ('plain', 'rootOff', 'rootT', 'gcdOff', 'gcdT', 'gcd2'):
            print(
                'b',
                b,
                'e',
                16 // b,
                's',
                s,
                't',
                t,
                'k',
                k,
                mode,
                'extra forms',
                dict(Counter(run(b, k, s, t, mode) for _ in range(40 if mode == 'plain' else 8))),
                flush=True,
            )
        for kk in range(k - 1, s + t - 1, -1):
            print(
                '   plain, k =',
                kk,
                '(2s+t > k)',
                dict(Counter(run(b, kk, s, t, 'plain') for _ in range(20))),
                flush=True,
            )
