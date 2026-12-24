# End-to-end run of the deep-pin oracle proof, the rebuilding of the proof string and the extractor, over tiny fields.
# usage: end_to_end.py [seed...]
import random, itertools, sys

L = 4
Q = 16
MOD = 0b10011


def fm(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        if a & Q:
            a ^= MOD
        b >>= 1
    return r


MT = [[fm(a, b) for b in range(Q)] for a in range(Q)]
INV = [0] + [next(b for b in range(Q) if MT[a][b] == 1) for a in range(1, Q)]


def tr(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    return p


def pa(a, b):
    n = max(len(a), len(b))
    return tr([(a[i] if i < len(a) else 0) ^ (b[i] if i < len(b) else 0) for i in range(n)])


def pm(a, b):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] ^= MT[x][y]
    return tr(r)


def dm(a, b):
    a = list(a)
    q = [0] * max(0, len(a) - len(b) + 1)
    iv = INV[b[-1]]
    for i in range(len(a) - len(b), -1, -1):
        c = MT[a[i + len(b) - 1]][iv]
        q[i] = c
        for j, y in enumerate(b):
            a[i + j] ^= MT[c][y]
    return tr(q), tr(a)


def gcd(a, b):
    while b:
        a, b = b, dm(a, b)[1]
    return a


def ev(p, x):
    r = 0
    for c in reversed(p):
        r = MT[r][x] ^ c
    return r


class Ring:
    def __init__(s, M):
        s.M = M
        s.d = len(M) - 1

    def mul(s, a, b):
        return dm(pm(a, b), s.M)[1]

    def inv(s, a):
        r0, r1, t0, t1 = s.M, a, [], [1]
        while r1:
            q, r = dm(r0, r1)
            r0, r1, t0, t1 = r1, r, t1, pa(t0, pm(q, t1))
        assert len(r0) == 1
        return dm(pm(t0, [INV[r0[0]]]), s.M)[1]

    def rnd(s):
        return tr([random.randrange(Q) for _ in range(s.d)])

    def ev(s, p, x):
        r = []
        for c in reversed(p):
            r = pa(s.mul(r, x), tr([c]))
        return r

    def vec(s, a):
        return list(a) + [0] * (s.d - len(a))


def irr(d):
    while 1:
        M = [random.randrange(Q) for _ in range(d)] + [1]
        R = Ring(M)
        x = [0, 1]
        ok = 1
        for i in range(d // 2):
            for _ in range(L):
                x = R.mul(x, x)
            if len(gcd(M, pa(x, [0, 1]))) != 1:
                ok = 0
                break
        if ok:
            return M


def solve(rows):  # kernel over F of list of column vectors
    n = len(rows)
    A = [list(r) + [int(i == j) for j in range(n)] for i, r in enumerate(rows)]
    m = len(rows[0])
    p = 0
    for c in range(m):
        k = next((i for i in range(p, n) if A[i][c]), None)
        if k is None:
            continue
        A[p], A[k] = A[k], A[p]
        iv = INV[A[p][c]]
        A[p] = [MT[iv][x] for x in A[p]]
        for i in range(n):
            if i != p and A[i][c]:
                f = A[i][c]
                A[i] = [x ^ MT[f][y] for x, y in zip(A[i], A[p])]
        p += 1
    return [r[m:] for r in A[p:]]


def minpoly(R, z):
    P = [[1]]
    for i in range(R.d):
        P.append(R.mul(P[-1], z))
        k = solve([R.vec(x) for x in P])
        if k:
            k = k[0]
            return [MT[INV[k[-1]]][x] for x in k]


def interp(xs, ys):
    o = []
    for x, y in zip(xs, ys):
        b = [1]
        for u in xs:
            if u != x:
                b = pm(b, [u, 1])
        o = pa(o, pm(b, tr([MT[y][INV[ev(b, x)]]])))
    return o


def run(D, Dp, J, k2, r, t, nu, q, eta, mode):
    k1 = D * J
    k = k1 * k2
    d = k - 1
    kap = D * L
    K = Ring(irr(D))
    Kp = Ring(irr(Dp))
    K0 = Ring(irr(t))
    W = r * k * L
    ze = []
    mp = []
    while len(ze) < J:
        z = K.rnd()
        m = minpoly(K, z)
        if len(m) == D + 1 and m not in mp:
            ze.append(z)
            mp.append(m)
    M = [1]
    for m in mp:
        M = pm(M, m)
    cols = [sum((K.vec(K.ev([0] * i + [1], z)) for z in ze), []) for i in range(k1)]

    def til(vals):
        kk = solve(cols + [sum((K.vec(v) for v in vals), [])])[0]
        return tr([MT[INV[kk[-1]]][x] for x in kk[:-1]])

    def Fr(a, m):
        for _ in range(m % kap):
            a = K.mul(a, a)
        return a

    def S(l):
        o = []
        for x in l:
            o = pa(o, x)
        return o

    eb = [[0] * (b // L) + [1 << (b % L)] for b in range(kap)]
    Tr = lambda a: S(Fr(a, m) for m in range(kap))
    allK = [tr(x) for x in itertools.product(range(Q), repeat=D)]
    G = [[1 if Tr(K.mul(a, b)) else 0 for b in eb] for a in eb]
    es = []
    for b in range(kap):
        kk = solve(G + [[int(i == b) for i in range(kap)]])[0]
        es.append(S(eb[i] for i in range(kap) if kk[i]))
    w = [random.randrange(2) for _ in range(W)]
    N = 2**nu
    A = [[[random.randrange(2) for _ in range(W)] for _ in range(N)] for _ in range(3)]
    o = [[random.randrange(2) for _ in range(N)] for _ in range(3)]
    U = lambda w: [[sum(a & b for a, b in zip(A[g][i], w)) + o[g][i] & 1 for i in range(N)] for g in range(3)]
    u = U(w)
    for i in range(N):
        o[2][i] ^= u[0][i] & u[1][i] ^ u[2][i]
    if mode == 'false':
        o[2][0] ^= 1
    u = U(w)
    I = [(i, c, j) for i in range(r) for c in range(k2) for j in range(J)]
    Om = [S(eb[b] for b in range(kap) if w[n * kap + b]) for n in range(len(I))]
    Ot = {(i, c): til([Om[(i * k2 + c) * J + j] for j in range(J)]) for i in range(r) for c in range(k2)}

    def asm(T, i):
        f = [0] * (k + 9 * k2)
        for c in range(k2):
            for e, x in enumerate(T[i, c]):
                f[e * k2 + c] = x
        return tr(f)

    f = [asm(Ot, i) for i in range(r)]
    xs = list(range(Q))
    v = {x: [ev(g, x) for g in f] for x in xs}
    if mode == 'noise':
        for x in random.sample(xs, 2):
            v[x] = [random.randrange(Q) for _ in range(r)]
    xi = K0.rnd()
    ph = [K0.rnd() for _ in range(r)]
    if len(xi) < 2:
        return 'xiF'
    y0 = S(K0.mul(ph[i], K0.ev(f[i], xi)) for i in range(r))
    tau = [K.rnd() for _ in range(nu)]
    cl = []
    tab = [[tr([x]) for x in g] for g in u]
    om = []

    def eq(p):
        e = [[1]]
        for a in p:
            e = [y for x in e for y in (K.mul(x, pa([1], a)), K.mul(x, a))]
        return e

    for i in range(nu):
        h = len(tab[0]) // 2
        e = eq(tau[i + 1 :])
        c1 = c2 = []
        for b in range(h):
            a0, b0, c0 = (g[b] for g in tab)
            a1, b1, cc = (pa(g[b], g[b + h]) for g in tab)
            c2 = pa(c2, K.mul(e[b], K.mul(a1, b1)))
            c1 = pa(c1, K.mul(e[b], S([K.mul(a0, b1), K.mul(a1, b0), cc])))
        z = K.rnd()
        om.append(z)
        cl = S([cl, K.mul(tau[i], pa(c1, c2)), K.mul(c1, z), K.mul(c2, K.mul(z, z))])
        tab = [[pa(g[b], K.mul(z, pa(g[b], g[b + h]))) for b in range(h)] for g in tab]
    y = [tab[0][0], tab[1][0]]
    y.append(pa(K.mul(*y), cl))
    be = [K.rnd() for _ in range(3)]
    e = eq(om)
    ups = [S(K.mul(be[g], e[i]) for g in range(3) for i in range(N) if A[g][i][c]) for c in range(W)]
    cl = S(K.mul(be[g], pa(y[g], S(e[i] for i in range(N) if o[g][i]))) for g in range(3))
    B = {m: [S(K.mul(ups[n * kap + b], Fr(es[b], m)) for b in range(kap)) for n in range(len(I))] for m in range(kap)}
    fs = []
    m = kap
    p = 2
    while m > 1:
        while m % p == 0:
            fs.append(p)
            m //= p
        p += 1
    random.shuffle(fs)
    dl = 1
    for ke in fs:
        Ie = range(0, kap, dl * ke)
        ys = [None] + [
            S(K.mul(Fr(B[m + l * dl][n], -l * dl), Fr(Om[n], m)) for m in Ie for n in range(len(I)))
            for l in range(1, ke)
        ]
        ys[0] = pa(cl, S(Fr(ys[l], l * dl) for l in range(1, ke)))
        b = [K.rnd() for _ in range(ke)]
        B = {m: [S(K.mul(b[l], Fr(B[m + l * dl][n], -l * dl)) for l in range(ke)) for n in range(len(I))] for m in Ie}
        cl = S(K.mul(b[l], ys[l]) for l in range(ke))
        dl *= ke
    B = B[0]
    Bt = {(i, c): til([B[(i * k2 + c) * J + j] for j in range(J)]) for i in range(r) for c in range(k2)}
    h = S(pm(Bt[a], Ot[a]) for a in Bt)
    hv = [K.ev(h, z) for z in ze]
    hq = dm(h, M)[0]
    assert len(hq) <= k1 - 1
    h2 = pa(pm(hq, M), til([pa(cl, S(hv[1:]))] + hv[1:]))  # verifier's rebuild
    if h2 != h:
        return 'rej-h'
    z = Kp.rnd()
    Mz = minpoly(Kp, z)
    if len(Mz) != Dp + 1:
        return 'zeta'
    Mp = [0] * (Dp * k2 + 1)
    for i, c in enumerate(Mz):
        Mp[i * k2] = c
    R = Ring(Mp)
    up = lambda p: dm(tr([p[i // k2] if i % k2 == 0 else 0 for i in range(len(p) * k2)]), Mp)[1]
    ps = [S(R.mul(up(Bt[i, c]), [0] * (k2 - 1 - c) + [1]) for c in range(k2)) for i in range(r)]
    y1 = S(R.mul(ps[i], dm(f[i], Mp)[1]) for i in range(r))
    top = tr(R.vec(y1)[k2 - 1 :: k2])
    if top != dm(h, Mz)[1]:
        return 'rej-top'
    ga = [[random.randrange(Q) for _ in range(t + Dp * k2)] for _ in range(eta)]

    def qu(x, vv):
        return K0.vec(K0.mul(pa(S(pm(ph[i], tr([vv[i]])) for i in range(r)), y0), K0.inv(pa(xi, tr([x]))))) + R.vec(
            R.mul(pa(S(pm(ps[i], tr([vv[i]])) for i in range(r)), y1), R.inv(dm([x, 1], Mp)[1]))
        )

    def dot(g, a):
        s = 0
        for x, y in zip(g, a):
            s ^= MT[x][y]
        return s

    zs = [interp(xs, [dot(g, qu(x, [ev(p, x) for p in f])) for x in xs]) for g in ga]
    assert all(len(p) <= d for p in zs)
    qv = {x: qu(x, v[x]) for x in xs}
    P = [x for x in xs if all(ev(zs[l], x) == dot(ga[l], qv[x]) for l in range(eta))]
    pos = random.sample(P, q)
    Z = [1]
    for x in pos:
        Z = pm(Z, [x, 1])
    for l in range(eta):
        assert pa(pm(dm(zs[l], Z)[0], Z), interp(pos, [dot(ga[l], qv[x]) for x in pos])) == zs[l]
    a = d + 2
    E = P[:a]
    pw = lambda x: [ev([0] * j + [1], x) for j in range(d)]
    ker = solve([pw(x) + qv[x] for x in E])
    if not ker:
        return 'rank'
    lam = ker[0]
    p = []
    g = [[] for _ in range(r)]
    for x, c in zip(E, lam):
        b = tr([c])
        for y_ in E:
            if y_ != x:
                b = pm(b, [y_, 1])
        p = pa(p, b)
        g = [pa(g[i], pm(b, tr([v[x][i]]))) for i in range(r)]
    return 'ok' if all(dm(g[i], p) == (f[i], []) for i in range(r)) else 'BADEXT'


import collections

C = collections.Counter()
T = collections.Counter()
for seed in sys.argv[1:] or (1, 2, 3, 4):
    random.seed(int(seed))
    for sh in [
        (2, 2, 1, 2, 2, 3, 2, 2, 2),
        (2, 2, 2, 2, 2, 4, 2, 2, 2),
        (2, 3, 2, 3, 1, 5, 3, 3, 2),
        (3, 2, 1, 4, 1, 3, 1, 2, 2),
        (2, 2, 3, 1, 2, 3, 2, 2, 1),
        (3, 3, 2, 2, 1, 4, 2, 2, 3),
    ]:
        for mode in ('honest', 'noise', 'false'):
            for _ in range(12):
                o = run(*sh, mode)
                C[sh, mode, o] += 1
                T[mode, o] += 1
for k in sorted(C):
    print(k, C[k])
for k in sorted(T):
    print('total', *k, T[k])
