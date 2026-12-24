# toy of the IOP with linear coins (padded zerocheck, extra-point mask, logarithmic ring switch, open word)
import random, itertools, sys


class Fd:
    def __init__(s, k, poly):
        s.k = k
        s.q = 1 << k
        s.T = [[0] * s.q for _ in range(s.q)]
        for a in range(s.q):
            for b in range(s.q):
                x, y, r = a, b, 0
                while y:
                    if y & 1:
                        r ^= x
                    y >>= 1
                    x <<= 1
                    if x >> k:
                        x ^= poly
                s.T[a][b] = r
        s.fr = [list(range(s.q))]
        for j in range(1, k):
            s.fr.append([s.T[x][x] for x in s.fr[-1]])
        tr = lambda x: __import__('functools').reduce(lambda u, v: u ^ v, [s.fr[j][x] for j in range(k)])
        s.d = [next(y for y in range(s.q) if all(tr(s.T[y][1 << i]) == (i == b) for i in range(k))) for b in range(k)]

    def m(s, *a):
        r = 1
        for x in a:
            r = s.T[r][x]
        return r

    def F(s, x, j):
        return s.fr[j % s.k][x]

    def inv(s, x):
        return next(y for y in range(s.q) if s.T[x][y] == 1)

    def ip(s, a, b):
        r = 0
        for x, y in zip(a, b):
            r ^= s.T[x][y]
        return r


def pm(K, a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] ^= K.T[x][y]
    return r


def eq(K, r):
    e = [1]
    for x in r:
        e = [K.T[y][c] for y in e for c in (1 ^ x, x)]
    return e


class Pi:
    def __init__(s, K, nu, D, b, A, B, C, one=False):
        s.K, s.nu, s.D, s.b, s.M = K, nu, D, b, (A, B, C)
        s.a = K.k.bit_length() - 1
        s.one = one
        s.np = 2 * nu + 2
        s.iA = D
        s.iB = D + 1
        s.iP = D + 2
        s.iR = s.iP + s.np
        s.k = s.iR + 2 * s.a
        s.len = s.k + b

    def coins(s, v=None):
        K = s.K
        f = [0] * s.len
        it = iter(v) if v else None
        g = (lambda: next(it)) if v else (lambda: random.randrange(K.q))
        for i in range(s.iA, s.iR):
            f[i] = g()
        for t in range(s.a):
            p = g()
            f[s.iR + 2 * t] = p
            f[s.iR + 2 * t + 1] = K.F(p, 1 << t)
        for i in range(s.k, s.len):
            f[i] = g()
        return f

    def bits(s, f):
        return [(f[x] >> i) & 1 for x in range(s.D) for i in range(s.K.k)]

    def w0(s, ch):
        K = s.K
        r, z, eta = ch['r'], ch['z'], ch['eta']
        e = eq(K, z)
        c = [eta, K.m(eta, eta), K.m(eta, eta, eta)]
        if s.one:
            c = [eta, K.m(eta, eta), 1]
        n = s.D * K.k
        u = [0] * n
        c0 = [0, 0, 0]
        for t, M in enumerate(s.M):
            for g, row in enumerate(M):
                for i in range(n):
                    if row[i]:
                        u[i] ^= K.T[c[t]][e[g]]
                if row[n]:
                    c0[t] ^= e[g]
        w = {j: [0] * s.len for j in range(K.k)}
        for j in range(K.k):
            for x in range(s.D):
                w[j][x] = K.ip([K.F(u[x * K.k + i], -j) for i in range(K.k)], K.d)
        ze = K.m(z[-1], z[-1] ^ 1)
        w[0][s.iA] = K.m(c[0], ze)
        w[0][s.iB] = K.m(c[1], ze)
        l = []
        for j in range(s.nu):
            p = 1
            for d in range(4 if j == s.nu - 1 else 2):
                p = K.m(p, z[j])
                l.append(r[j] ^ p)
        for i, x in enumerate(l):
            w[0][s.iP + i] = K.m(c[2], x)
        return w, l, c, c0

    def step(s, w, t, e):
        K = s.K
        sh = 1 << t
        e2 = K.m(e, e)
        o = {}
        for j in w:
            if j % (2 * sh) == 0:
                o[j] = [K.T[K.F(e, -j)][x] ^ K.T[K.F(e2, -j)][y] for x, y in zip(w[j], w[j + sh])]
        o[0][s.iR + 2 * t] ^= e2
        o[0][s.iR + 2 * t + 1] ^= e
        return o

    def prove(s, f, m, ch, dev=None):
        K = s.K
        zb = s.bits(f) + [1]
        V = [[sum(x & y for x, y in zip(r, zb)) & 1 for r in M] for M in s.M]
        msg = []
        for j in range(s.nu):
            h = len(V[0]) // 2
            e = eq(K, ch['r'][j + 1 :])
            P = [0] * 5
            for g in range(h):
                a, b, c = ([v[g], v[g] ^ v[g + h]] for v in V)
                if j == s.nu - 1:
                    a = [a[0], a[1] ^ f[s.iA], f[s.iA]]
                    b = [b[0], b[1] ^ f[s.iB], f[s.iB]]
                p = pm(K, a, b)
                p[0] ^= c[0]
                p[1] ^= c[1]
                for i, x in enumerate(p):
                    P[i] ^= K.T[x][e[g]]
            msg += P[1:5] if j == s.nu - 1 else P[1:3]
            V = [[v[g] ^ K.T[ch['z'][j]][v[g] ^ v[g + h]] for g in range(h)] for v in V]
        msg = [x ^ f[s.iP + i] for i, x in enumerate(msg)]
        ze = K.m(ch['z'][-1], ch['z'][-1] ^ 1)
        msg += [V[0][0] ^ K.m(ze, f[s.iA]), V[1][0] ^ K.m(ze, f[s.iB])]
        w, _, _, _ = s.w0(ch)
        for t in range(s.a):
            sh = 1 << t
            v = f[s.iR + 2 * t]
            for j in w:
                if j % (2 * sh) == 0:
                    v ^= K.F(K.ip(f, w[j + sh]), j)
            msg.append(v)
            w = s.step(w, t, ch['e'][t])
        if m is None:
            return msg
        msg.append(K.ip(m, w[0]))
        if dev is not None:
            msg[dev[0]] ^= dev[1]
        q = [x ^ K.T[ch['lam']][y] for x, y in zip(m, f)]
        return msg, q, [(s.ev(f, j), s.ev(m, j)) for j in ch['J']]

    def ev(s, f, x):
        r = 0
        for c in reversed(f):
            r = s.K.T[r][x] ^ c
        return r

    def miss(s, ch, msg, q):  # difference of the two sides of the sum check
        K = s.K
        w, l, c, c0 = s.w0(ch)
        A, B = msg[s.np], msg[s.np + 1]
        v = K.m(c[0], A ^ c0[0]) ^ K.m(c[1], B ^ c0[1]) ^ K.m(c[2], K.m(A, B) ^ K.ip(l, msg[: s.np]) ^ c0[2])
        for t in range(s.a):
            y = msg[s.np + 2 + t]
            e = ch['e'][t]
            v = K.m(e, v ^ K.F(y, 1 << t)) ^ K.m(e, e, y)
            w = s.step(w, t, e)
        return K.ip(q, w[0]) ^ msg[-1] ^ K.m(ch['lam'], v)

    def verify(s, ch, view):
        msg, q, op = view
        if (len(msg), len(q), len(op)) != (s.np + 3 + s.a, s.len, len(ch['J'])):
            return False
        return s.miss(ch, msg, q) == 0 and all(s.ev(q, j) == b ^ s.K.m(ch['lam'], a) for j, (a, b) in zip(ch['J'], op))

    def ch(s, good=True):
        q = s.K.q
        R = lambda n: [random.randrange(q) for _ in range(n)]
        c = dict(r=R(s.nu), z=R(s.nu), eta=R(1)[0], e=R(s.a), lam=R(1)[0], J=random.sample(range(1, q), s.b))
        c['z'][-1] = random.randrange(2, q) if good else random.randrange(2)
        return c


def inst(K, nu, D, b, one=False):
    n = D * K.k
    while True:
        M = [[[random.randrange(2) for _ in range(n + 1)] for _ in range(1 << nu)] for _ in range(3)]
        P = Pi(K, nu, D, b, *M, one=one)
        ok = []
        bad = []
        for _ in range(4000):
            d = [random.randrange(K.q) for _ in range(D)]
            zb = P.bits(d) + [1]
            V = [[sum(x & y for x, y in zip(r, zb)) & 1 for r in X] for X in M]
            (ok if all(a & b_ == c for a, b_, c in zip(*V)) else bad).append(tuple(d))
        ok = list(set(ok))
        if len(ok) >= 2 and bad:
            return P, ok, bad


def word(P, d, c):
    return list(d) + c[P.D :]


if __name__ == '__main__':
    random.seed(1)
    K = Fd(8, 0x11B)
    P, ok, bad = inst(K, 3, 2, 3)
    N = 1500
    rm = lambda: [random.randrange(K.q) for _ in range(P.len)]

    def rate(fn):
        return sum(fn() for _ in range(N))

    def t_h():
        c = P.ch()
        return P.verify(c, P.prove(word(P, random.choice(ok), P.coins()), rm(), c))

    def t_b():
        c = P.ch()
        return P.verify(c, P.prove(word(P, random.choice(bad), P.coins()), rm(), c))

    def t_d():
        c = P.ch()
        return P.verify(
            c,
            P.prove(
                word(P, random.choice(ok), P.coins()),
                rm(),
                c,
                (random.randrange(P.np + 3 + P.a), random.randrange(1, 256)),
            ),
        )

    def t_o():
        c = P.ch()
        f = word(P, random.choice(ok), P.coins())
        f[P.iR + 2 * random.randrange(P.a) + 1] ^= random.randrange(1, 256)
        return P.verify(c, P.prove(f, rm(), c))

    def t_w():
        c = P.ch()
        f = word(P, ok[0], P.coins([7] * 99))
        g = P.coins()
        return P.verify(c, P.prove([x ^ y for x, y in zip(f, g)], rm(), c))

    print(
        "GF(256) of",
        N,
        ": honest",
        rate(t_h),
        "false witness",
        rate(t_b),
        "one message changed",
        rate(t_d),
        "bad pad offset",
        rate(t_o),
        "maker word + warden coins",
        rate(t_w),
    )
    # control: constant batching coefficient lets an offset absorb a constant error (all gates violated: ab+c=1)
    for one in (True, False):
        P2, ok2, _ = inst(K, 2, 2, 2, one)
        for r in P2.M[2]:
            r[-1] ^= 1
        a = 0
        for _ in range(300):
            c = P2.ch()
            f = word(P2, ok2[0], P2.coins())
            f[P2.iR + 1] ^= 1
            a += P2.verify(c, P2.prove(f, [random.randrange(256) for _ in range(P2.len)], c))
        print(
            "all gates violated, offset 1, third coefficient",
            "1 (control)" if one else "eta^3",
            ": accepted",
            a,
            "/300",
        )
    # exhaustive GF(4): coins -> clear messages is a bijection for every valid word, Good challenges
    K = Fd(2, 7)
    P, ok, bad = inst(K, 1, 2, 1)
    for good in (True, False):
        res = []
        for _ in range(6):
            c = P.ch(good)
            S = []
            for d in ok[:2]:
                off = P.coins()
                S.append(
                    set(
                        tuple(P.prove([x ^ y for x, y in zip(word(P, d, off), P.coins(list(v) + [0]))], None, c))
                        for v in itertools.product(range(4), repeat=7)
                    )
                )
            res.append((len(S[0]), len(S[1]), S[0] == S[1]))
        print("GF(4) exhaustive 4^7 coins, Good =", good, res)
