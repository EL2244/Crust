# Toy reference of the gate protocol (ideal commitment + row masks), and parameter checks.
import random, math
from fractions import Fraction as Fr

rnd = random.Random(1)


def mk(n, poly):
    def mul(a, b):
        r = 0
        while b:
            if b & 1:
                r ^= a
            b >>= 1
            a <<= 1
            if a >> n:
                a ^= poly
        return r

    def pw(a, e):
        r = 1
        while e:
            if e & 1:
                r = mul(r, a)
            a = mul(a, a)
            e >>= 1
        return r

    return mul, pw


def xs(l):
    r = 0
    for a in l:
        r ^= a
    return r


def run(NB, POLY, trials):
    # F=GF(16) inside K=GF(2^NB); cells have NB bits
    mul, pw = mk(NB, POLY)
    inv = lambda a: pw(a, 2**NB - 2)
    R = lambda: rnd.getrandbits(NB)
    fm, fp = mk(4, 0x13)
    g = next(h for h in (pw(t, (2**NB - 1) // 15) for t in range(2, 999)) if len({pw(h, i) for i in range(15)}) == 15)
    g = next(h for h in (pw(g, i) for i in range(1, 15)) if pw(h, 4) ^ h ^ 1 == 0)
    io = [xs(pw(g, i) for i in range(4) if v >> i & 1) for v in range(16)]
    ip = lambda a, b: xs(mul(x, y) for x, y in zip(a, b))
    k = 4
    H = [0, 1, 2, 3]
    H2 = [4, 5, 6, 7]
    J = 3
    P = NB // 4
    n = k * (J + 1) + 1
    Lam = [rnd.getrandbits(NB) for _ in range(NB)]
    cs = [R() for _ in range(J)]
    lin = lambda w: xs(Lam[c] for c in range(NB) if w >> c & 1)
    nib = lambda w, p: w >> 4 * p & 15
    sq = lambda v: fm(v, v)
    rt = lambda v: fp(v, 8)

    def lag(S, h, z):
        a = b = 1
        for u in S:
            if u != h:
                a = mul(a, z ^ io[u])
                b = mul(b, io[h] ^ io[u])
        return mul(a, inv(b))

    T = lambda u: [xs((u[i] >> c & 1) << i for i in range(NB)) for c in range(NB)]
    tab = [[R() for _ in range(4)] for _ in range(3)]
    res = {}
    for mode in ['honest', 'gate', 'zero', 'onehot', 'read']:
        acc = 0
        for _ in range(trials):
            w = [0] * n
            for j in range(k):
                w[j * (J + 1)] = R()
                for r in range(J):
                    x = lin(w[j * (J + 1) + r]) ^ cs[r]
                    y = xs(fp(nib(x, p), 14) << 4 * p for p in range(P))
                    if j == 1 and r == 1 and mode == 'gate':
                        y ^= 1 << rnd.randrange(NB)
                    if j == 1 and r == 1 and mode == 'zero':
                        p = next(p for p in range(P) if nib(x, p))
                        y &= ~(15 << 4 * p)
                    w[j * (J + 1) + r + 1] = y
            iu, iv = rnd.randrange(3), rnd.randrange(4)
            ub = 1 << iu
            vb = 1 << iv
            if mode == 'onehot':
                ub = 7
            w[-1] = ub | vb << 3
            tab[iu][iv] ^= xs(tab[p][iv] for p in range(3) if ub >> p & 1) ^ w[J] ^ (1 if mode == 'read' else 0)
            a = [R() for _ in range(J)]
            b = [R() for _ in range(P)]
            be = R()
            al = [R() for _ in range(4)]
            mu_ = [R() for _ in range(5)]
            pads = []
            wts = []

            def pad():
                pads.append(R())
                wts.append(0)
                return len(pads) - 1

            def scale(r):
                for i in range(len(wts)):
                    wts[i] = mul(wts[i], r)

            xf = lambda w, j, r, p: nib(lin(w[j * (J + 1) + r]) ^ cs[r], p)
            yf = lambda w, j, r, p: nib(w[j * (J + 1) + r + 1], p)

            def vecs(w, z):
                L = [lag(H, h, z) for h in H]
                A = []
                B = []
                Li = 0
                for r in range(J):
                    for p in range(P):
                        X = xs(mul(L[j], io[xf(w, j, r, p)]) for j in range(k))
                        c = mul(a[r], b[p])
                        Y = xs(mul(L[j], io[rt(yf(w, j, r, p))] ^ mul(be, io[sq(yf(w, j, r, p))])) for j in range(k))
                        Rr = xs(mul(L[j], io[rt(xf(w, j, r, p))] ^ mul(be, io[yf(w, j, r, p)])) for j in range(k))
                        A.append(X)
                        B.append(mul(c, Y))
                        Li ^= mul(c, Rr)
                return A, B, Li

            def glue(w):
                u = [w[-1] >> i & 1 for i in range(3)]
                v = [w[-1] >> 3 + i & 1 for i in range(4)]
                A = []
                B = []
                Li = 0
                for e, t in enumerate((u, v)):
                    A.append(ip(al, t))
                    B.append(mul(mu_[e], ip([mul(x, x) for x in al], t)))
                    Li ^= mul(mu_[e], ip([pw(x, 3) for x in al], t)) ^ mul(mu_[2 + e], xs(t) ^ 1)
                for p in range(3):
                    A.append(u[p])
                    B.append(mul(mu_[4], ip(tab[p], v)))
                return A, B, Li ^ mul(mu_[4], w[J])

            i0 = pad()
            v = pads[i0]
            wts[i0] = 1
            ms = []
            for h in H2:
                A, B, Li = vecs(w, io[h])
                i = pad()
                ms.append((i, h, ip(A, B) ^ Li ^ pads[i]))
            z = R()
            for i, h, c in ms:
                wts[i] = lag(H + H2, h, z)
                v ^= mul(wts[i], c)

            def full(w):
                A, B, Li = vecs(w, z)
                A2, B2, L2 = glue(w)
                A += A2
                B += B2
                m = 8
                while m < len(A):
                    m *= 2
                return A + [0] * (m - len(A)), B + [0] * (m - len(B)), Li ^ L2

            A, B, _ = full(w)
            rs = []

            def halve(A, B, v):
                h = len(A) // 2
                c0 = ip(A[:h], B[h:])
                c2 = ip(A[h:], B[:h])
                i, j = pad(), pad()
                r = R()
                scale(r)
                wts[i] = 1
                wts[j] = mul(r, r)
                return r, c0 ^ pads[i] ^ mul(r, v) ^ mul(mul(r, r), c2 ^ pads[j])

            fa = lambda A, r: [A[i] ^ mul(r, A[i + len(A) // 2]) for i in range(len(A) // 2)]
            fb = lambda B, r: [mul(r, B[i]) ^ B[i + len(B) // 2] for i in range(len(B) // 2)]
            while len(A) > 8:
                r, v = halve(A, B, v)
                rs.append(r)
                A = fa(A, r)
                B = fb(B, r)
            Pi = [pad() for _ in range(8)]
            i = pad()
            c = ip([pads[t] for t in Pi], B) ^ pads[i]
            eta = R()
            wts[i] = eta
            A1 = [A[t] ^ mul(eta, pads[Pi[t]]) for t in range(8)]
            rho = [R() for _ in range(8)]
            for t in range(8):
                wts[Pi[t]] = mul(eta, rho[t])
            v ^= mul(eta, c) ^ ip(rho, A1)

            def form(w):
                A, B, Li = full(w)
                for r in rs:
                    A = fa(A, r)
                    B = fb(B, r)
                    Li = mul(Li, r)
                return ip(A1, B) ^ ip(rho, A) ^ Li

            c0 = form([0] * n)
            v ^= c0
            W = [[form([(1 << c) if t == s else 0 for t in range(n)]) ^ c0 for c in range(NB)] for s in range(n)]
            # rank of the gate part must be <= 4 terms (one cell per state) + 2 glue terms
            Mx = [r[:] for r in W]
            rk = 0
            for c in range(NB):
                p = next((t for t in range(rk, n) if Mx[t][c]), None)
                if p is None:
                    continue
                Mx[rk], Mx[p] = Mx[p], Mx[rk]
                iv_ = inv(Mx[rk][c])
                for t in range(rk + 1, n):
                    f = mul(Mx[t][c], iv_)
                    Mx[t] = [x ^ mul(f, y) for x, y in zip(Mx[t], Mx[rk])]
                rk += 1
            assert rk <= 6, rk
            M = NB
            om = [[W[s][m] for s in range(n)] for m in range(M)]
            G = [int(c == m) for m in range(M) for c in range(NB)]
            Z = [xs(om[m][s] for s in range(n) if w[s] >> c & 1) for m in range(M) for c in range(NB)]
            while len(Z) > NB:
                r, v = halve(Z, G, v)
                Z = fa(Z, r)
                G = fb(G, r)
                h = len(om) // 2
                om = [[x ^ mul(r, y) for x, y in zip(om[m], om[m + h])] for m in range(h)]
            mi = [pad() for _ in range(NB)]
            mu = [pads[t] for t in mi]
            i = pad()
            c = ip(G, T(mu)) ^ pads[i]
            la = R()
            scale(la)
            wts[i] = 1
            s = T([x ^ mul(la, y) for x, y in zip(T(mu), Z)])
            th = [R() for _ in range(NB)]
            for t in range(NB):
                wts[mi[t]] = th[t]
            v = mul(la, v) ^ c ^ ip(G, T(s)) ^ ip(th, s)
            wd = [xs(th[t] for t in range(NB) if mul(la, om[0][q]) >> t & 1) for q in range(n)]
            acc += (ip(wd, w) ^ ip(wts, pads)) == v
        res[mode] = acc
    print('K bits', NB, 'accepted of', trials, res)
    # row masks: rank of (M0,M1)->(row messages,y) and coefficient of m
    kap = 12
    ph = 3
    ok = 0
    for _ in range(20):
        s = R()
        B0 = (
            [[s] + [0] * (kap - 1)] + [[R() for _ in range(kap)] for _ in range(4)] + [[0] * kap] * 2 + [[0, s] + [0] * (kap - 2)]
        )
        rr = [R() for _ in range(ph)]

        def view(M0, M1):
            Wr = [M0] + [[0] * kap] * 6 + [M1]
            B = B0
            o = []
            for r in rr:
                h = len(Wr) // 2
                o += [xs(ip(Wr[t], B[t + h]) for t in range(h)), xs(ip(Wr[t + h], B[t]) for t in range(h))]
                Wr = [[x ^ mul(r, y) for x, y in zip(Wr[t], Wr[t + h])] for t in range(h)]
                B = [[mul(r, x) ^ y for x, y in zip(B[t], B[t + h])] for t in range(h)]
            return o + Wr[0]

        e = lambda t: [int(t == u) for u in range(kap)]
        Mx = [view(e(t), [0] * kap) for t in range(kap)] + [view([0] * kap, e(t)) for t in range(kap)]
        rk = 0
        for c in range(kap + 2 * ph):
            p = next((t for t in range(rk, 2 * kap) if Mx[t][c]), None)
            if p is None:
                continue
            Mx[rk], Mx[p] = Mx[p], Mx[rk]
            iv_ = inv(Mx[rk][c])
            for t in range(rk + 1, 2 * kap):
                f = mul(Mx[t][c], iv_)
                Mx[t] = [x ^ mul(f, y) for x, y in zip(Mx[t], Mx[rk])]
            rk += 1
        ok += rk == kap + 2 * ph
    print('mask map onto', ok, '/20')


run(16, 0x1002D, 6)
# inversion pair and zero bit, exhaustive over the AES field
fm, fp = mk(8, 0x11B)
TB = [[fm(a, b) for b in range(256)] for a in range(256)]
rt = [fp(a, 128) for a in range(256)]
iv = [fp(a, 254) for a in range(256)]
print(
    'inversion pair',
    all(((TB[x][rt[y]] == rt[x] and TB[x][TB[y][y]] == y) == (y == iv[x])) for x in range(256) for y in range(256)),
)
print(
    'zero bit',
    all(
        ((TB[s ^ z][t ^ z] == 1 and TB[s ^ z][z] == z) == (t == iv[s] and z == (s == 0)))
        for s in range(256)
        for t in range(256)
        for z in (0, 1)
    ),
)
# the moduli of the fields E, K1 and K2 of section E; the first is quadratic, so it is irreducible if it has no root
print('E irreducible', all(TB[a][a] ^ a ^ 32 for a in range(256)))


def irr(f, q_log, mul, invf):
    n = len(f) - 1

    def pm(a, b):
        r = [0] * (2 * n - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    r[i + j] ^= mul(x, y)
        for i in range(2 * n - 2, n - 1, -1):
            if r[i]:
                for j in range(n):
                    r[i - n + j] ^= mul(r[i], f[j])
        return r[:n]

    X = [0, 1] + [0] * (n - 2)
    a = X
    for i in range(1, n + 1):
        for _ in range(q_log):
            a = pm(a, a)
        if i == n // 2:
            half = a
    if a != X:
        return False
    u = f[:]
    v = [x ^ y for x, y in zip(half, X)]
    while any(v):
        while not v[-1]:
            v.pop()
        while len(u) >= len(v):
            c = mul(u[-1], invf(v[-1]))
            d = len(u) - len(v)
            u = [x ^ (mul(c, v[i - d]) if i >= d else 0) for i, x in enumerate(u)][:-1]
        u, v = v, u
    return len(u) == 1


f = [0] * 33
f[32] = f[15] = f[5] = 1
f[0] = 3
print('K1 irreducible', irr(f, 8, lambda a, b: TB[a][b], lambda a: iv[a]))


def em(a, b):
    p = TB[a & 255][b & 255]
    t = TB[a >> 8][b >> 8]
    s = TB[(a ^ a >> 8) & 255][(b ^ b >> 8) & 255]
    return p ^ TB[t][32] | (s ^ p) << 8


def ei(a):
    r = 1
    e = 65534
    while e:
        if e & 1:
            r = em(r, a)
        a = em(a, a)
        e >>= 1
    return r


f = [0] * 9
f[8] = f[5] = f[3] = 1
f[0] = 256
print('K2 irreducible', irr(f, 16, em, ei))
l = math.log2
print(
    'gate errors in bits: check',
    8 * 29 - l(math.comb(114, 73)),
    'top',
    128 - l(5),
    'zeta',
    128 - l(63 / 16),
    'halving',
    127,
    'last',
    43 * 3,
)
print('queries to bring all to 128:', 2**3 - 1 + 2**6 - 2**4 + (7 + 5 + 5) * (2 - 1))
p = sum(math.comb(42, i) * Fr(1, 8) ** i * Fr(7, 8) ** (42 - i) for i in range(12, 43))
print('skipping 12 of 42: log2 of the queries', l(1 / p), 'bytes saved', 12 * (397 - 32))
parts = [1309 * 16, 196 * 16, 30 * 397 + 12 * 32, 72 * 45, 114 * 80, 10 * 16, 4 * 32 + 4 + 8]
print(
    'gate proof',
    parts,
    sum(parts),
    'with seeds of 32 bytes',
    sum(parts) + 114 * 3 * 16,
    'gates',
    31 * 608,
    'table',
    96 * 160 * 21 + 320 * 16,
)
print('hiding reaches 1 at log2(SQ) =', 128 - l(114 * 4))
# each run makes 114 * 8 leaf queries; a leaf is 25 distinct AES blocks; a run draws a salt and two seeds per tree
print('from the leaf queries alone at log2(S) =', (128 - l(114 * 4) - l(114 * 8)) / 2)
print('distinct blocks add S / 2^', 128 - l(114 * 4 * math.comb(25, 2)), 'random bytes', 32 + 114 * 2 * 16)
# log2 of the Q at which a Q/2^128 + b Q^2/2^256 reaches 1/2: Theorem 8, then Theorem 16
for a, b in ((5, 0.5), (1, 1.5)):
    print('half at', 128 + l((-a + math.sqrt(a * a + 2 * b)) / (2 * b)))
print(
    'streamed proof',
    32 + 69 * 392 + 9 * 48 + 20 + 69 * 128,
    'calls',
    69 * 41 + 8 * 12 + 10 + 7,
    69 * 29 + 8 * 11 + 9 + 4,
    'first key',
    136 - l(36),
    'hiding at S = 2^94:',
    256 - 94 - l(71),
)
# oracle queries of one run: Abs for the header, trees and groups, X for kc, seeds and keys, Coin and Fin
run = (2 + 69 * 8 + 8 * 6 + 4) + (1 + 69 * 4 + 9 * 2) + 2
print('queries of a run', run, 'log2 of Q^2/2^257 from these at S = 2^94:', 2 * (94 + l(run)) - 257)
# cycles of one expansion, one compression and one summation of vectors, from streaming/emulate.out
print('cycles of a second expansion', 69 * (30 * 637 + 13 * 155), 'of 69 more compressions', 69 * 990)
