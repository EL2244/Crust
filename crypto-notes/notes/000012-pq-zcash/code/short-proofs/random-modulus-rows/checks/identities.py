# checks identities, degrees and ranks on honest or uniformly random rows
import random, itertools
from math import comb

random.seed(7)


class GF:
    def __init__(s, n, poly):
        s.n = n
        s.q = 1 << n
        s.e = [0] * (2 * s.q)
        s.l = [0] * s.q
        x = 1
        for i in range(s.q - 1):
            s.e[i] = x
            s.l[x] = i
            x <<= 1
            if x >> n:
                x ^= poly
        assert x == 1
        for i in range(s.q - 1, 2 * s.q):
            s.e[i] = s.e[i - s.q + 1]

    def m(s, a, b):
        return s.e[s.l[a] + s.l[b]] if a and b else 0

    def i(s, a):
        return s.e[s.q - 1 - s.l[a]]

    def p(s, a, k):
        return (s.e[s.l[a] * k % (s.q - 1)] if a else 0) if k else 1


K = GF(16, 0x1100B)


def tr(a):
    a = list(a)
    while a and not a[-1]:
        a.pop()
    return a


def add(a, b):
    if len(a) < len(b):
        a, b = b, a
    return tr([x ^ (b[i] if i < len(b) else 0) for i, x in enumerate(a)])


def mul(a, b):
    r = [0] * (len(a) + len(b))
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] ^= K.m(x, y)
    return tr(r)


def dm(a, b):
    a = list(a)
    q = [0] * max(0, len(a) - len(b) + 1)
    v = K.i(b[-1])
    for i in range(len(a) - len(b), -1, -1):
        c = K.m(a[i + len(b) - 1], v)
        q[i] = c
        if c:
            for j, y in enumerate(b):
                a[i + j] ^= K.m(c, y)
    return tr(q), tr(a)


def ev(a, x):
    r = 0
    for c in reversed(a):
        r = K.m(r, x) ^ c
    return r


def Z(S):
    r = [1]
    for x in S:
        r = mul(r, [x, 1])
    return r


def interp(S, v):
    z = Z(S)
    r = []
    for x, y in zip(S, v):
        q = dm(z, [x, 1])[0]
        r = add(r, mul(q, [K.m(y, K.i(ev(q, x)))]))
    return r


def gcd(a, b):
    while b:
        a, b = b, dm(a, b)[1]
    return a


def rank2(rows):
    piv = {}
    r = 0
    for v in rows:
        while v:
            h = v.bit_length()
            if h in piv:
                v ^= piv[h]
            else:
                piv[h] = v
                r += 1
                break
    return r


N = 0
F = 0


def ck(b, w):
    global N, F
    N += 1
    if not b:
        F += 1
        print('FAIL', w)


for beta in (8, 4):
    c = 16 // beta
    Q = 1 << beta
    g = K.e[(K.q - 1) // (Q - 1)]
    B = [0] + [K.p(g, i) for i in range(Q - 1)]
    Bb = [K.p(g, i) for i in range(beta)]

    def T(a):
        r = 0
        for i in range(c):
            r ^= K.p(a, Q**i)
        return r

    kap = [K.p(2, l) for l in range(c)]
    for rep in range(40):
        w0 = random.randrange(1, K.q)
        tau = lambda a: T(K.m(a, w0))
        s = random.randint(1, 3)
        t = random.randint(1, 3)
        k = 2 * s + t
        M = [random.randrange(K.q) for _ in range(s)] + [1]
        D = [x for x in B if ev(M, x)]
        inv = lambda x: mul(dm(add(M, [ev(M, x)]), [x, 1])[0], [K.i(ev(M, x))])  # (x-X)^-1 mod M
        red = lambda f: dm(f, M)[1]
        top = lambda f: (f[s - 1] if len(f) >= s else 0)
        io = s + random.randint(0, 2)
        sg = [random.choice(B) for _ in range(io)] + [1]
        Sh = [random.randrange(K.q) for _ in range(io)]
        p0 = dm(mul(M, Sh), sg)[0]
        pi = lambda f: tau(top(red(mul(p0, f))))
        f = tr([random.randrange(K.q) for _ in range(s)])
        x = random.choice(D)
        ck(red(mul(inv(x), [x, 1])) == [1], 'inv')
        ck(
            pi(red(mul(f, inv(x)))) == tau(K.m(K.m(ev(f, x), ev(p0, x)), K.i(ev(M, x))) ^ ev(dm(mul(f, Sh), sg)[0], x)),
            'pi of quotient',
        )
        # duality on random rows
        de = c
        d = 2 + de
        j = random.randint(1, 3)
        S = random.sample(D, d + j)
        m = [random.choice(B) for _ in range(de)] + [1]
        psi = [tr([random.randrange(K.q) for _ in range(s)]) for _ in range(2)]
        U = {x: [random.choice(B) for _ in range(2)] for x in S}
        y = tr([random.randrange(K.q) for _ in range(s)])
        Dd = tr([random.choice(B) for _ in range(j)])
        z = Z(S)
        lhs = []
        for x in S:
            qu = red(mul(inv(x), add(add(mul(psi[0], [U[x][0]]), mul(psi[1], [U[x][1]])), y)))
            lhs = add(lhs, mul(qu, [K.m(K.m(ev(Dd, x), ev(m, x)), K.i(ev(dm(z, [x, 1])[0], x)))]))
        P = [interp(S, [K.m(K.m(ev(Dd, x), ev(m, x)), U[x][i]) for x in S]) for i in range(2)]
        ck(red(mul(lhs, z)) == red(add(add(mul(psi[0], P[0]), mul(psi[1], P[1])), mul(mul(Dd, m), y))), 'dual')
        # rank over F_2 of masks -> (y, quotient, openings)
        if rep < 14:
            ks = next(a for a in range(1, K.q) if all(tau(K.m(kap[l], a)) == (l == 0) for l in range(c)))
            G = add(mul(M, [ks]), p0)
            co = [tr([tau(K.m(kap[l], a)) for a in G]) for l in range(c)]
            gg = []
            for u in co:
                gg = gcd(gg, u) if gg else u
            Tt = random.sample(D, t)
            rows = []
            pts = D[:k]
            for i in range(k):
                for b in range(16):
                    Uh = [0] * i + [1 << b]
                    yy = red(Uh)
                    qt = tr([tau(a) for a in dm(mul(Uh, G), M)[0]])
                    for x in Tt:
                        ck(ev(qt, x) == tau(K.m(ks, ev(Uh, x))) ^ pi(red(mul(inv(x), add([ev(Uh, x)], yy)))), 'quot')
                    v = 0
                    for a in (yy + [0] * s)[:s] + (qt + [0] * k)[:k] + [ev(Uh, x) for x in Tt]:
                        v = v << 16 | a
                    rows.append(v)
            if len(gg) == 1 and 16 * k >= 16 * s + beta * k + 16 * t - beta * t:
                ck(rank2(rows) == 16 * s + beta * k + 16 * t - beta * t, ('rank', c, s, t))
        # Phi and a (B0=F2)
        if rep < 6:
            mu = random.randint(1, 3)
            sig = [random.choice(B) for _ in range(mu)] + [1]
            ze = random.randrange(2, K.q)
            if K.p(ze, 256) == ze:
                continue

            def t0(a):
                r = 0
                for i in range(beta):
                    r ^= K.p(a, 2**i)
                return r

            def Phi(f):
                r = 0
                pw = 1
                while f:
                    f, rm = dm(f, sig)
                    r ^= K.m(pw, t0(rm[mu - 1] if len(rm) >= mu else 0))
                    pw = K.m(pw, ze)
                return r

            bs = [[0] * p + [e] for p in range(mu) for e in Bb]
            G2 = [[Phi(mul(a, b)) for b in bs] for a in bs]
            ck(all(v in (0, 1) for r in G2 for v in r), 'B0-valued')
            ck(rank2([int(''.join(map(str, r)), 2) for r in G2]) == len(bs), 'nondeg')
            mz = [1]
            for i in range(16):
                mz = mul(mz, add(sig, [K.p(ze, 2**i)]))
            ck(len(mz) - 1 == 16 * mu and all(K.p(a, Q) == a for a in mz), 'm over B')
            ck(Phi(mul(mz, [random.choice(B) for _ in range(5)])) == 0, 'kills m')
            # factor degrees divisible by c: gcd(m, X^(Q^i)-X)=1 for c not | i
            xp = [0, 1]
            for i in range(1, 2 * c):
                for _ in range(beta):
                    xp = dm(mul(xp, xp), mz)[1]
                if i % c:
                    ck(len(gcd(mz, add(xp, [0, 1]))) == 1, 'factor deg')
# transposed evaluation, scaled down (coset 32, sub-coset 8, t<=7), Cantor basis
be = [1]
for i in range(1, 8):
    be.append(next(a for a in range(2, K.q) if K.m(a, a) ^ a == be[-1]))
pt = lambda i: __import__('functools').reduce(lambda a, b: a ^ b, [be[j] for j in range(8) if i >> j & 1], 0)
for rep in range(30):
    C = [pt(64 + i) for i in range(32)]
    C1 = [pt(96 + i) for i in range(32)]
    C0 = C[:8]
    Tt = [pt(i) for i in random.sample(list(range(64)) + list(range(128, 256)), random.randint(1, 7))]
    ZC, Z0, ZT = Z(C), Z(C0), Z(Tt)
    ck(ZC[1] == 1 and Z0[1] == 1 and not any(ZC[3::2]), 'Zprime')
    f = [random.randrange(K.q) for _ in range(32)]
    L = [interp(C0, [int(a == b) for b in C0]) for a in C0]
    nu = []
    for l in L:
        v = 0
        for cc in C:
            v ^= K.m(K.m(ev(f, cc), K.i(ev(ZT, cc))), ev(l, cc))
        nu.append(v)
    r = interp(C0, [K.m(a, ev(ZT, cc)) for a, cc in zip(nu, C0)])
    for x in Tt:
        ck(ev(f, x) == K.m(K.m(ev(r, x), ev(ZC, x)), K.i(ev(Z0, x))), 'fast')
    Ff = [random.randrange(K.q) for _ in range(64)]
    s5 = Z([pt(i) for i in range(32)])
    ck(
        mul(
            add(interp(C, [ev(Ff, a) for a in C]), interp(C1, [ev(Ff, a) for a in C1])),
            [K.i(ev(s5, C[0]) ^ ev(s5, C1[0]))],
        )
        == dm(Ff, s5)[0],
        'hi',
    )
# deletion count on random up-sets
for rep in range(3000):
    A = random.randint(3, 7)
    gens = [random.randrange(1 << A) for _ in range(random.randint(1, 6))]
    fam = [S for S in range(1 << A) if any(S & g == g for g in gens)]
    pc = lambda v: bin(v).count('1')
    for d in range(1, A):
        l = 0
        ok = True
        for S in fam:
            if pc(S) < d:
                continue
            for sub in itertools.combinations([i for i in range(A) if S >> i & 1], d):
                u = sum(1 << i for i in sub)
                l = max(l, min(pc(g | u) for g in gens if S & g == g) - d)
        ck(sum(pc(S) == d + l for S in fam) >= comb(A - l, d), 'deletion count')
print('checks', N, 'fail', F)
assert F == 0
