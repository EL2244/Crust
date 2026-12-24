# toy_protocol.py true|row|lane MUTANT RUNS [SEED] (no arguments: a fixed list of runs) : a small model of the
# aggregation protocol over GF(2^8), B = GF(4): lanes of 2 bits, 2 Keccak rounds, 3 slots of 4, 3 live sites of 4, 2
# stages, pads, idle entries, ring unit.
# P computes true words by brute force; a greedy cheater adds an error polynomial with two roots a round. The last claim
# is tested on the table.
# Kinds: true (a witness), row (a false constraint on wires), lane (a false lane constraint).
# Mutants: 0 none; 1 gamma is known before a is sent; 2 the claim on the inputs from step 3 is dropped; 3 the ring
# switch drops the incoming claim;
#   4 it tests only one power; 5 constants are not cleared in the absent slot (honest runs fail); 6 zero challenges in
#   step 2 are not refused; 7 mu' is known before a' is sent.
import random, sys

E = [0] * 510
Lg = [0] * 256
x = 1
for i in range(255):
    E[i] = E[i + 255] = x
    Lg[x] = i
    x ^= x << 1
    x ^= (x >> 8) * 0x11B
MT = [[E[Lg[a] + Lg[b]] if a and b else 0 for b in range(256)] for a in range(256)]
mul = lambda a, b: MT[a][b]
inv = lambda a: E[255 - Lg[a]] if a else 0
e1 = E[85]
R = random.Random(5)
rn = lambda: R.randrange(256)


def X(l):
    r = 0
    for a in l:
        r ^= a
    return r


dot = lambda a, b: X(MT[x][y] for x, y in zip(a, b))


def eq(r):
    t = [1]
    for c in r:
        t = [mul(a, 1 ^ c) for a in t] + [mul(a, c) for a in t]
    return t


fold = lambda t, j, y: [t[i] ^ mul(y, t[i] ^ t[i + (1 << j)]) for i in range(len(t)) if not i >> j & 1]
# Lm[out] = inputs
ro = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]
Lm = [[] for _ in range(50)]
for l in range(25):
    for z in 0, 1:
        o = 2 * (l // 5 + 5 * ((2 * (l % 5) + 3 * (l // 5)) % 5)) + (z + ro[l]) % 2
        Lm[o] = (
            [2 * l + z]
            + [2 * ((l + 4) % 5 + 5 * y) + z for y in range(5)]
            + [2 * ((l + 1) % 5 + 5 * y) + 1 - z for y in range(5)]
        )
nb = lambda i, d: i // 10 * 10 + (i + 2 * d) % 10
RC = [[1, 0], [0, 1]]


def rnd(s, l):
    b = [X(s[j] for j in Lm[i]) for i in range(50)]
    return [b[i] ^ (b[nb(i, 1)] ^ 1) & b[nb(i, 2)] ^ (RC[l][i] if i < 2 else 0) for i in range(50)]


# program: lanes (io, site, lane); views v0..v4; s5 = 7 + v0 v1 + v0 v2; s6 = s5 v3 + 9 v1; row: s6 + pub + v4. v4 = 4
# hint lanes of the dead site 3. lane rows: In(1,0) + Out(0,0) = 1, In(1,1) + Out(0,0) = 2, In(1,2) = 3
VW = [
    [(0, 0, 0), (0, 0, 1)],
    [(1, 0, 3), (0, 2, 0)],
    [(1, 1, 4), (1, 1, 5)],
    [(0, 1, 1), (1, 0, 9)],
    [(0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3)],
]
MP = [[rn() for _ in range(4)] for _ in range(4)] + [[1 << i for i in range(8)]]
FX = [([(0, 1, 0), (1, 0, 0)], 1), ([(0, 1, 1), (1, 0, 0)], 2), ([(0, 1, 2)], 3)]
# pads below 128, ring unit of 16 places, 3 data units (one a slot); c = z, rho = p0 p1
op = [(m, l) for m in (0, 1) for l in range(25) if (m, l) not in ((1, 1), (1, 2))] + [
    (2, 0),
    (3, 0),
    (3, 1),
    (3, 2),
    (3, 3),
]
pos = {o: p for p, o in enumerate(op)}
pos[1, 1] = pos[1, 0]
kap = {(1, 1): 3, (1, 2): 3}
NP, RG, DA = 128, 128, 144


def run(kind, mu_=0):
    f = [[[R.getrandbits(1) for _ in range(192)] for _ in range(4)] for _ in (0, 1)]
    pi = [rn() for _ in range(192)]
    W = lambda i, p, z: f[z][p & 3][DA + 16 * i + (p >> 2)] if i < 3 else 0

    def setW(i, o, w):
        for z in 0, 1:
            f[z][pos[o] & 3][DA + 16 * i + (pos[o] >> 2)] = w >> z & 1

    In = lambda i, m: [
        ((W(i, pos[m, l], z) if (m, l) in pos else 0) ^ kap.get((m, l), 0) >> z & 1) * (i < 3)
        for l in range(25)
        for z in (0, 1)
    ]

    def st():
        S = [[In(i, m) if i < 3 > m else [0] * 50 for m in range(4) for i in range(4)]]
        [S.append([rnd(s, l) if I & 3 < 3 > I >> 2 else s for I, s in enumerate(S[-1])]) for l in (0, 1)]
        return S

    def wires(i, S):
        v = [
            X(
                MP[k][2 * j + z]
                for j, (io, m, l) in enumerate(VW[k])
                for z in (0, 1)
                if (S[2][4 * m + i] if io else In(i, m))[2 * l + z]
            )
            for k in range(5)
        ]
        v.append(7 * (i < 3) ^ mul(v[0], v[1] ^ v[2]))
        return v + [mul(v[5], v[3]) ^ mul(9, v[1])]

    pub = [rn() for _ in range(3)]
    for i in range(3):
        s = st()[2][i]
        setW(i, (1, 0), (s[0] | s[1] << 1) ^ 1 ^ (kind == 'lane' and i == 1))
        w = wires(i, st())[6] ^ pub[i] ^ (kind == 'row' and i == 2)
        [setW(i, (3, j), w >> 2 * j & 3) for j in range(4)]
    S = st()
    w = [*zip(*[wires(i, S) for i in range(4)])]
    V = {'v': 0, 'n': 0}
    lam = [0] * 192

    def upd(c0, cs, ms):
        V['v'] = mul(c0, V['v']) ^ dot(cs, ms)
        if V['n'] >= 0:
            if c0 != 1:
                lam[:] = [mul(c0, a) for a in lam]
            for c in cs:
                lam[V['n']] = c
                V['n'] += 1

    rd = lambda: V['v'] ^ (dot(lam, pi) if V['n'] >= 0 else 0)

    def round_(k, h, r=0):  # h = values of the true polynomial at 0, 1, 2
        c2 = mul(h[2] ^ h[0] ^ mul(2, h[0] ^ h[1]), inv(6))
        c = [h[0], h[0] ^ h[1] ^ c2, c2]
        Lf = lambda c: c[0] ^ mul(r, c[1] ^ c[2]) if k == 'eq' else c[1] ^ c[2] if k == 'sum' else c[1]
        e = rd() ^ Lf(c)
        while e:
            a, b = R.sample(range(1, 256), 2)
            d = [mul(a, b), a ^ b, 1]
            if Lf(d):
                t = mul(e, inv(Lf(d)))
                c = [u ^ mul(t, y) for u, y in zip(c, d)]
                break
        m = c[1:] if k == 'eq' else c[::2]
        m = [u ^ (pi[V['n'] + j] if V['n'] >= 0 else 0) for j, u in enumerate(m)]
        y = rn()
        y2 = mul(y, y)
        upd(*((1, [r ^ y, r ^ y2]) if k == 'eq' else (y, [1, y2 ^ y * (k == 'sum')])), m)
        return y

    def eqs(r, T, F, order):  # T: tables over the cube, F(values) -> summand
        r = r[:]
        left = [*range(len(r))]
        for j in order:
            p = left.index(j)
            left.remove(j)
            q = eq([r[a] for a in left])
            r[j] = y = round_('eq', [dot(q, map(F, zip(*[fold(t, p, Y) for t in T]))) for Y in (0, 1, 2)], r[j])
            T = [fold(t, p, y) for t in T]
        return r, [t[0] for t in T]

    def sums(P, n, top):  # P: pairs of tables
        b = []
        for k in range(n):
            j = len(P[0][0]).bit_length() - 2 if top else 0
            y = round_('sum', [X(dot(fold(a, j, Y), fold(c, j, Y)) for a, c in P) for Y in (0, 1, 2)])
            P = [(fold(a, j, y), fold(c, j, y)) for a, c in P]
            b.append(y)
        return b[::-1] if top else b, P

    def ip(A, B, La):
        idle = V['n']
        V['n'] += 1
        A = A + [pi[idle]]
        B = B + [0]
        n = len(A)
        wa = [1] * n
        wb = [1] * n
        at = [*range(n)]
        s = 1
        while len(A) > 1:
            h = len(A) + 1 >> 1
            A += [0] * (len(A) & 1)
            B += [0] * (len(B) & 1)
            g = lambda Y: ([a ^ mul(Y, c) for a, c in zip(A, A[h:])], [mul(Y, a) ^ c for a, c in zip(B, B[h:])])
            y = round_('x', [dot(*g(Y)) ^ mul(Y, La) for Y in (0, 1, 2)])
            A, B = g(y)
            La = mul(y, La)
            s = mul(s, y)
            for e in range(n):
                if at[e] >= h:
                    at[e] -= h
                    wa[e] = mul(wa[e], y)
                else:
                    wb[e] = mul(wb[e], y)
        ga = rn()
        e = rd() ^ mul(A[0], B[0]) ^ La
        a = A[0] ^ mul(e, inv(B[0] ^ (ga if mu_ == 1 else rn())))
        V['v'] ^= mul(ga, a)
        lam[idle] ^= mul(ga, wa[-1])
        return s, [mul(ga, u) for u in wa], [mul(a, u) for u in wb]

    r = [rn(), rn()]
    th = [rn(), rn()]
    th = [1, th[0], th[1], mul(*th)]
    one = lambda r: 1 if mu_ == 5 else 1 ^ mul(*r)
    o = [0, mul(9, 1), 0, 0, 1, 0]
    op_ = 1
    fx = [
        X(
            mul(
                th[j + 1],
                X(
                    (S[2][4 * m + i] if io else In(i, m))[2 * l] | (S[2][4 * m + i] if io else In(i, m))[2 * l + 1] << 1
                    for io, m, l in q
                )
                ^ c * (i < 3),
            )
            for j, (q, c) in enumerate(FX)
        )
        ^ (pub[i] if i < 3 else 0)
        for i in range(4)
    ]
    for l, (u, ts) in enumerate([(5, [3]), (0, [1, 2])]):
        if l:
            op_ = o[5]
            o[5] = 0
            V['v'] ^= mul(mul(7, op_), one(r))
        r, t = eqs(
            r, [*map(list, w[:6]), fx], lambda a: mul(a[u], mul(op_, X(a[k] for k in ts))) ^ dot(o, a) ^ a[6], [1, 0]
        )
        s, al, be = ip([t[u]], [mul(op_, X(t[k] for k in ts))], dot(o, t) ^ t[6])
        if not s and mu_ != 6:
            return 0
        upd(inv(s), [], [])
        o[u] ^= mul(inv(s), al[0])
        for k in ts:
            o[k] ^= mul(mul(inv(s), be[0]), op_)
    V['v'] ^= mul(X(mul(th[j + 1], c) for j, (q, c) in enumerate(FX)), one(r)) ^ dot(eq(r), pub)
    U = [[[0] * 50 for _ in range(4)] for _ in (0, 1)]
    for q, g in [(VW[k], lambda j, z, k=k: mul(o[k], MP[k][2 * j + z])) for k in range(5)] + [
        (q, lambda j, z, k=k: mul(th[k + 1], 1 << z)) for k, (q, c) in enumerate(FX)
    ]:
        for j, (io, m, l) in enumerate(q):
            for z in 0, 1:
                U[io][m][2 * l + z] ^= g(j, z)
    er = eq(r)
    t1 = X(mul(er[i], dot(U[0][m], In(i, m))) for i in range(4) for m in range(4))
    So = [[dot(er, [S[2][4 * m + i][k] for i in range(4)]) for m in range(4)] for k in range(50)]
    P = [([U[1][m][k] for m in range(4)], So[k]) for k in range(50)]
    e = rd() ^ t1 ^ X(dot(*p) for p in P)
    p1 = V['n']
    v1 = t1 ^ pi[p1] ^ e * (mu_ == 2)
    upd(1, [1], [v1])
    r1 = r
    rp, P = sums(P, 2, 0)
    u = [p[0][0] for p in P]
    r = r + rp
    for l in 1, 0:
        V['v'] ^= mul(dot(u, RC[l]), mul(one(r[:2]), 1 ^ mul(*r[2:])))
        Bt = [[X(s[j] for j in Lm[k]) for s in S[l]] for k in range(50)]
        r, b = eqs(
            r, Bt, lambda a: X(mul(u[k], a[k] ^ mul(a[nb(k, 1)] ^ 1, a[nb(k, 2)])) for k in range(50)), [0, 2, 3, 1]
        )
        tm = [(k + 2, (k, k + 4), (k + 8, k)) for k in range(50) if k % 10 < 2]
        tm += [(k + 4, (k, k + 2), (k + 2, k + 6)) for k, _, _ in tm] + [(k + 6, (k + 4, k - 2)) for k, _, _ in tm]
        s, al, be = ip(
            [b[t[0]] for t in tm],
            [X(mul(u[a], b[c]) for a, c in t[1:]) for t in tm],
            X(mul(u[k] ^ u[nb(k, 3)], b[k]) for k in range(50)),
        )
        u2 = [mul(s, u[k] ^ u[nb(k, 3)]) for k in range(50)]
        for t, a, c in zip(tm, al, be):
            u2[t[0]] ^= a
            for y, k in t[1:]:
                u2[k] ^= mul(c, u[y])
        u = [X(u2[k] for k in range(50) for j in Lm[k] if j == i) for i in range(50)]
    mu = rn()
    upd(mu, [], [])
    em = eq(r[2:])
    U[1] = [[mul(mul(mu, em[m]), a) * (m < 3) for a in u] for m in range(4)]
    rr = [r1, r[:2]]
    P = []
    if mu_ == 2:
        U[0] = [[0] * 50] * 4
    else:
        V['v'] ^= v1
        lam[p1] ^= 1
    for j in 0, 1:
        V['v'] ^= mul(one(rr[j]), X(U[j][m][2 * l + z] for (m, l), k in kap.items() for z in (0, 1) if k >> z & 1))
        t = [0] * 128
        er = eq(rr[j])
        for (m, l), p in pos.items():
            t[p] ^= U[j][m][2 * l]
            t[64 + p] ^= U[j][m][2 * l + 1]
        P.append((t, [dot(er, [W(i, p, z) for i in range(4)]) for z in (0, 1) for p in range(64)]))
    b, P = sums(P, 7, 1)
    ep = eq(b[:6])
    ec = eq(b[6:])
    w0 = [[0] * 192 for _ in range(4)]
    w1 = [[0] * 192 for _ in range(4)]
    for p in range(64):
        w1[p & 3][RG + (p >> 2)] = ep[p]
        for i in range(3):
            w0[p & 3][DA + 16 * i + (p >> 2)] = mul(ep[p], X(mul(P[j][0][0], eq(rr[j])[i]) for j in (0, 1)))
    Sf = lambda w: [X(dot(w[h], f[c][h]) for h in range(4)) for c in (0, 1)]
    mp = rn()
    e = rd() ^ dot(ec, Sf(w0))
    upd(1, [mp], [dot(ec, Sf(w1)) ^ pi[V['n']] ^ mul(e, inv(mp if mu_ == 7 else rn()))])
    w_ = [[a ^ mul(mp, c) for a, c in zip(*y)] for y in zip(w0, w1)]
    Sc = Sf(w_)
    e = rd() ^ dot(ec, Sc)
    if mu_ == 4:
        d = mul(e, inv(mul(ec[0], e1) ^ ec[1]))
        Sc = [Sc[0] ^ mul(d, e1), Sc[1] ^ d]
    sg = [rn(), rn() * (mu_ != 4)]
    be = rn() * (mu_ != 3)
    V['v'] ^= dot(ec, Sc)
    upd(be, [], [])
    V['v'] ^= mul(sg[0], Sc[0] ^ mul(e1, Sc[1])) ^ mul(sg[1], mul(Sc[0], Sc[0]) ^ mul(e1, mul(Sc[1], Sc[1])))
    _, P = sums(
        [
            (
                [mul(sg[0], w_[h][I]) ^ mul(sg[1], mul(w_[h][I], w_[h][I])) for h in range(4)],
                [f[0][h][I] ^ e1 * f[1][h][I] for h in range(4)],
            )
            for I in range(192)
        ],
        2,
        0,
    )
    assert V['n'] <= NP
    V['n'] = -1
    _, P = sums([([a[0], y], [c[0], z]) for (a, c), y, z in zip(P, lam, pi)], 1, 0)
    return V['v'] == X(mul(a[0], c[0]) for a, c in P)


if __name__ == '__main__':
    d = [4] + ([2] * 3 + [1]) * 2 + [2] * 2 + ([2] * 9 + [1]) * 2 + [1] + [2] * 7 + [1, 1] + [2] * 3
    p = 1
    for x in d:
        p *= 1 - x / 256
    for a in (
        [sys.argv[1:]]
        if sys.argv[1:]
        else map(
            str.split,
            'true 0 600;lane 0 1500;row 0 1500;row 1 100;lane 2 100;row 3 100;row 4 100;true 5 100;row 6 1500;lane 7 100'.split(
                ';'
            ),
        )
    ):
        k, m, n = a[0], int(a[1]), int(a[2])
        R.seed(" ".join(a))
        print(k, 'mutant', m, 'passed', sum(run(k, m) for _ in range(n)), 'of', n, 'bound %.3f' % (1 - p), flush=True)
