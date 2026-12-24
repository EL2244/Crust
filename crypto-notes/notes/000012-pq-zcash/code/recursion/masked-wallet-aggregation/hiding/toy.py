# toy.py : the masked front of the protocol, to the folds of level 0, on F = GF(2^16), B = GF(2^4); 3 slots of 4, one
# call of a 2-round toy chi, one stage, 8 rows, 3 samples, 2 columns.
# Given the words a, the view is affine in the other masks: laws are compared EXACTLY as affine spaces over GF(2)
import random, sys

E = [0] * 131072
Lg = [0] * 65536
x = 1
for i in range(65535):
    E[i] = E[i + 65535] = x
    Lg[x] = i
    x <<= 1
    x ^= 0x1100B * (x >> 16)
M = lambda a, b: E[Lg[a] + Lg[b]] if a and b else 0
inv = lambda a: E[65535 - Lg[a]]


def X(l):
    r = 0
    for a in l:
        r ^= a
    return r


dot = lambda a, b: X(map(M, a, b))
CB = [1]
for i in range(3):
    CB.append(next(y for y in range(2, 65536) if M(y, y) ^ y == CB[-1]))
om = lambda x: X(CB[i] for i in range(4) if x >> i & 1)
SY = [om(i) for i in range(16)]


def eq(r):
    o = [1]
    for y in r:
        o = [M(a, 1 ^ y) for a in o] + [M(a, y) for a in o]
    return o


fold = lambda t, y: [a ^ M(y, a ^ b) for a, b in zip(t[::2], t[1::2])]
LO, RI, DA, K = 32, 96, 104, 112
random.seed(5)
while 1:  # an invertible linear layer on 20 bits, bit 4 lane + z
    Lm = [random.getrandbits(20) for _ in range(20)]
    b = []
    for v in Lm:
        for u in b:
            v = min(v, v ^ u)
        if v:
            b.append(v)
    if len(b) == 20:
        break
lin = lambda s: [bin(r & sum(c << i for i, c in enumerate(s))).count('1') & 1 for r in Lm]
RC = [[1, 0, 1, 1] + [0] * 16, [0, 1, 1, 0] + [0] * 16]


def states(i, W):
    s = [W[i][p] >> z & 1 for p in range(5) for z in range(4)]
    B = []
    for l in 0, 1:
        b = lin(s)
        B.append(b)
        s = [b[j] ^ (1 ^ b[(j + 4) % 20]) & b[(j + 8) % 20] ^ RC[l][j] * (i < 3) for j in range(20)]
    return B, s


vw = lambda *l: sum(a << 4 * i for i, a in enumerate(l))


def wires(i, W):
    w = W[i]
    o = states(i, W)[1]
    return dict(
        u1=vw(w[0], w[1]),
        w1=vw(w[2], w[3]),
        u2=vw(0, w[4], w[5]),
        w2=vw(w[6], 0, w[7]),
        h=vw(*w[8:12]),
        o=sum(o[z] << z for z in range(4)) ^ w[12],
    )


def wit(pub, ok=1):  # rows: u1 w1 + u2 w2 + h + 77 + pub = 0; Out lane 0 = In lane 12
    W = [[random.getrandbits(4) for _ in range(13)] + [0] * 3 for _ in range(3)] + [[0] * 16]
    for i in range(3 * ok):
        a = wires(i, W)
        y = M(a['u1'], a['w1']) ^ M(a['u2'], a['w2']) ^ 77 ^ pub[i]
        W[i][8:12] = [y >> 4 * j & 15 for j in range(4)]
        W[i][12] ^= a['o']
    return W


class Run:
    # T: (constant, c0, [(true word, pad or None, coefficient)])
    def __init__(s, C, A):
        s.c = iter(C)
        s.A = iter(A)
        s.T = []
        s.n = 0
        s.idle = {}
        s.lam = [0] * K

    def up(s, k=0, c0=1, m=()):
        q = []
        s.lam = [M(c0, a) for a in s.lam]
        for w, p, c in m:
            if p == 1:
                p = LO + s.n
                s.n += 1
            if p:
                s.lam[p] ^= c
            q.append((w, p, c))
        s.T.append((k, c0, q))
        return q

    def eqr(s, r, P, Ls):
        for j in range(len(r)):
            e = eq(r[j + 1 :])
            d = lambda t: [a ^ b for a, b in zip(t[::2], t[1::2])]
            h2 = X(dot(e, map(M, d(a), d(b))) for a, b in P)
            h1 = h2 ^ X(dot(e, d([*map(M, a, b)])) for a, b in P) ^ dot(e, d(Ls))
            y = next(s.c)
            s.up(0, 1, [(h1, 1, r[j] ^ y), (h2, 1, r[j] ^ M(y, y))])
            r[j] = y
            P = [(fold(a, y), fold(b, y)) for a, b in P]
            Ls = fold(Ls, y)
        return [a[0] for a, b in P], [b[0] for a, b in P]

    def sumr(s, P, pad=1):
        d = lambda t: [a ^ b for a, b in zip(t[::2], t[1::2])]
        y = next(s.c)
        s.up(
            0, y, [(X(dot(a[::2], b[::2]) for a, b in P), pad, 1), (X(dot(d(a), d(b)) for a, b in P), pad, y ^ M(y, y))]
        )
        return y, [(fold(a, y), fold(b, y)) for a, b in P]

    def ip(s, A, B, div):
        n = len(A)
        j = LO + s.n
        s.n += 1
        z = []
        e = n + 1
        while e > 1:
            z.append((e, next(s.c)))
            e = e + 1 >> 1
        al, be, w = [1], [1], 1
        for e, y in z[::-1]:
            h = e + 1 >> 1
            al, be, w = al[:h] + [M(y, t) for t in al[:h]], [M(y, t) for t in be[:h]] + be[:h], M(w, y)
        # a < 0: idle pad removed
        a = next(s.A)
        pd = M(a ^ dot(al, A), inv(al[n])) if a >= 0 else 0
        s.idle[j] = pd
        A = A + [pd]
        B = B + [0]
        for e, y in z:
            h = e + 1 >> 1
            A, B = A + [0] * (e & 1), B + [0] * (e & 1)
            s.up(0, y, [(dot(A[:h], B[h:]), 1, 1), (dot(A[h:], B[:h]), 1, M(y, y))])
            A, B = [p ^ M(y, q) for p, q in zip(A[:h], A[h:])], [q ^ M(y, p) for p, q in zip(B[:h], B[h:])]
        g = next(s.c)
        s.up(0, 1, [(A[0], 0, g)])
        d = inv(w) if div else 1
        s.up(0, d)
        s.lam[j] ^= M(d, M(g, al[n]))
        return [M(d, M(g, t)) for t in al], [M(d, M(A[0], t)) for t in be], w


def front(W, pub, C, A):
    s = Run(C, A)
    r = [next(s.c), next(s.c)]
    th = next(s.c)
    w = [wires(i, W) for i in range(4)]
    col = lambda k: [a[k] for a in w]
    lv = lambda: X(eq(r)[:3])
    s.up(M(77, lv()))
    al, be, _ = s.ip(
        *s.eqr(
            r,
            [(col('u1'), col('w1')), (col('u2'), col('w2'))],
            [a['h'] ^ p ^ M(th, a['o']) for a, p in zip(w, pub + [0])],
        ),
        1,
    )
    s.up(dot(eq(r), pub))
    U1 = [0] * 64
    for o, l in (
        (al[0], (0, 1)),
        (be[0], (2, 3)),
        (al[1], (-1, 4, 5)),
        (be[1], (6, -1, 7)),
        (1, (8, 9, 10, 11)),
        (th, (12,)),
    ):
        for j, p in enumerate(l):
            for z in range(4 * (p >= 0)):
                U1[4 * p + z] ^= M(o, 1 << 4 * j + z)
    Wt = lambda r: [dot(eq(r), [W[i][k >> 2] >> (k & 3) & 1 for i in range(4)]) for k in range(64)]
    r1 = r[:]
    v1 = s.up(0, 1, [(dot(U1, Wt(r1)), 1, 1)])[0]
    U = [M(th, 1 << z) for z in range(4)] + [0] * 16
    St = [states(i, W)[0] for i in range(4)]
    for l in 1, 0:
        s.up(M(dot(U, RC[l]), lv()))
        B = lambda x, z, c=1: [M(c, St[i][l][4 * x + z]) for i in range(4)]
        u = lambda x, z: U[x % 5 * 4 + z]
        ad = lambda a, b: [p ^ q for p, q in zip(a, b)]
        P = (
            [(B(1, z), ad(B(2, z, u(0, z)), B(0, z, u(4, z)))) for z in range(4)]
            + [(B(3, z), ad(B(2, z, u(1, z)), B(4, z, u(2, z)))) for z in range(4)]
            + [(B(4, z), B(0, z, u(3, z))) for z in range(4)]
        )
        al, be, w_ = s.ip(
            *s.eqr(
                r,
                P,
                [
                    X(M(u(x, z) ^ u(x + 3, z), St[i][l][4 * x + z]) for x in range(5) for z in range(4))
                    for i in range(4)
                ],
            ),
            0,
        )
        V = [M(w_, u(k >> 2, k & 3) ^ u(k // 4 + 3, k & 3)) for k in range(20)]
        for z in range(4):
            V[4 + z] ^= al[z]
            V[12 + z] ^= al[4 + z]
            V[16 + z] ^= al[8 + z]
            V[z] ^= M(be[z], u(4, z)) ^ M(be[8 + z], u(3, z))
            V[8 + z] ^= M(be[z], u(0, z)) ^ M(be[4 + z], u(1, z))
            V[16 + z] ^= M(be[4 + z], u(2, z))
        U = [X(V[j] for j in range(20) if Lm[j] >> k & 1) for k in range(20)]
    mu = next(s.c)
    s.up(0, mu)
    s.T.append((0, 1, [('again', v1[1], 1)]))
    s.lam[v1[1]] ^= 1
    P = [(U1, Wt(r1)), ([M(mu, t) for t in U] + [0] * 44, Wt(r))]
    b = []
    for _ in range(6):
        y, P = s.sumr(P)
        b.append(y)
    e = lambda r, c: [M(c, t) for t in eq(b[2:5] + r + b[5:])]
    s.w0 = [p ^ q for p, q in zip(e(r1, P[0][0][0]), e(r, P[1][0][0]))]
    s.w1 = e(r1, 1)
    s.b = b
    s.c = [*s.c]
    s.D = [W[k >> 3 & 3][k & 7 | k >> 5 << 3] for k in range(64)]
    return s


# f[8 I + rho] in 0..15 on places < DA. Returns real words, g, R, columns at all 16 points, verdict
def back(s, Z, pts, f, pi, star=0):
    t = Run(s.c, [])
    t.n = s.n
    t.lam = s.lam
    f = f + s.D
    pi = [s.idle.get(i, a) for i, a in enumerate(pi)]
    eb = eq(s.b[:2])
    pl = lambda w, o: [X(a for a, y in zip(w, f[8 * o :]) if y >> c & 1) for c in range(4)]
    m_ = next(t.c)
    t.up(0, 1, [(dot(eb, pl(s.w1, RI)), 1, m_)])
    w = [M(m_, a) for a in s.w1] + s.w0
    S = pl(w, RI)
    sg = [next(t.c) for _ in range(5)]
    t.up(0, 1, [(a, 0, c) for a, c in zip(S, eb)])
    k = 0
    al = [0] * 128
    q = S
    s.w = w
    for j in range(4):
        k ^= M(sg[j], dot(CB, q))
        al = [a ^ M(sg[j], c) for a, c in zip(al, w)]
        q = [M(a, a) for a in q]
        w = [M(a, a) for a in w]
    t.up(k, sg[4])
    F = [SY[a] for a in f]
    al = [0] * (8 * RI) + al
    ez = [eq(z[3:10]) for z in Z]
    R = [[dot(e, F[j::8]) for j in range(8)] for e in ez]
    pz = [dot(e, pi) for e in ez]
    PT = [[a ^ M(z[10], a ^ p) for a in r] for r, p, z in zip(R, pz, Z)]
    val = [dot(eq(z[:3]), p) for z, p in zip(Z, PT)]
    out = val[:]
    P = [(al, F)]
    ys = []
    for j in range(3):
        sl = [dot(eq(z[j + 1 : 3]), [a ^ c for a, c in zip(p[::2], p[1::2])]) for z, p in zip(Z, PT)]
        out += sl
        y, P = t.sumr(P)
        ys.append(y)
        val = [a ^ M(y ^ z[j], c) for a, z, c in zip(val, Z, sl)]
        PT = [fold(p, y) for p in PT]
    v = 0
    sent = {}
    for k, c0, q in s.T + t.T:
        v = M(c0, v) ^ k
        for a, p, c in q:
            if a == 'again':
                a = sent[p]
            else:
                a ^= pi[p] if p else 0
                sent[p] = a
                out.append(a)
            v ^= M(c, a)
    ((a1, ps),) = P
    y = next(t.c)
    e0 = dot(a1, ps)
    e2 = dot([a ^ c for a, c in zip(a1, t.lam)], [a ^ c for a, c in zip(ps, pi)])
    e2 ^= M(v ^ e0 ^ dot(t.lam, pi), inv(1 ^ y)) * star
    sl = [dot(e, ps) ^ p for e, p in zip(ez, pz)]
    g = [a ^ M(y, a ^ c) for a, c in zip(ps, pi)]
    s.a1 = a1
    s.eta = eq(ys)
    s.pads = t.n
    ok = e0 ^ M(y, v) ^ M(y ^ M(y, y), e2) == dot([a ^ M(y, a ^ c) for a, c in zip(a1, t.lam)], g) and all(
        a ^ M(y ^ z[10], c) == dot(e, g) for a, z, c, e in zip(val, Z, sl, ez)
    )
    col = lambda x: [dot(XP[x], F[j::8]) for j in range(8)] + [dot(XP[x], pi)]
    return out + [e0, e2] + sl + g + sum(map(col, pts[:-1]), []), sum(R, []), col(pts[-1])[:8], ok


XP = []
for x in range(16):
    o = [1]
    for j in range(4):
        o += [M(a, om(x >> j)) for a in o]
    XP.append(o)
pk = lambda l: sum(a << 16 * i for i, a in enumerate(l))


def red(b, v):
    while v and v.bit_length() in b:
        v ^= b[v.bit_length()]
    return v


def span(vs, b=None):
    b = dict(b or {})
    for v in vs:
        v = red(b, v)
        if v:
            b[v.bit_length()] = v
    return b


def law(s, Z, pts, star=0, off=lambda k, i: 0):  # base point and moves by each mask bit that is on
    f0, p0 = [0] * (8 * DA), [0] * K
    o = back(s, Z, pts, f0, p0, star)
    mv = []
    for i in range(8 * DA):
        for c in range(4 * (not off('f', i >> 3))):
            f0[i] = 1 << c
            mv.append(back(s, Z, pts, f0, p0, star))
            f0[i] = 0
    for i in range(K):
        for c in range(16 * (not off('p', i) and i not in s.idle)):
            p0[i] = 1 << c
            mv.append(back(s, Z, pts, f0, p0, star))
            p0[i] = 0
    d = [[pk(m[j]) ^ pk(o[j]) for m in mv] for j in range(3)]
    return o, d, all(m[3] for m in mv) and o[3]


same = lambda a, b: (
    x := span(a[1][0]),
    len(span(b[1][0])) == len(x) == len(span(b[1][0], x)) and not red(x, pk(a[0][0]) ^ pk(b[0][0])),
)[1]


def setup(seed):
    random.seed(seed)
    c = lambda n: [random.randrange(2, 65536) for _ in range(n)]
    Z = [c(11) for _ in range(3)]
    for i, z in enumerate(Z):
        z[6], z[7] = om(i), om(i >> 1)
    return c(60), c(3), Z, random.sample(range(16), 3), c(3)


def case(n):
    seed, name = n
    C, A, Z, pts, pub = setup(seed)
    W = [wit(pub), wit(pub), wit(pub, 0)]
    off = lambda k, i: 0
    nf = 60 - len(front(W[0], pub, C, A).c)
    inB = lambda: om(random.randrange(2, 16))
    if name in OFF:
        off = OFF[name]
    if name == 'idle':
        A = [A[0], -1, A[2]]
    if name == 'y8=0':
        C[nf + 9] = 0
    if name == 'y8=1':
        C[nf + 9] = 1
    if name == "mu'=0":
        C[nf] = 0
    if name == 'folds in B':
        C[nf + 6 : nf + 9] = inB(), inB(), inB()
    if name == 'sample misses low':
        Z[1][8] = Z[1][9] = 1
    if name == 'column in span':
        pts = [9, 14, 1]
        Z[0][5] = Z[0][8] = Z[0][9] = 0
        Z[0][:3] = inB(), inB(), inB()
        C[nf + 6] = inB()
    s = [front(w, pub, C, A) for w in W]
    if name == 'idle':
        a = [[q[0][0] for k, c, q in t.T if len(q) == 1 and q[0][1] == 0] for t in s]
        return name, 'a equal', a[0] == a[1]
    l0, l1 = law(s[0], Z, pts, 0, off), law(s[1], Z, pts, 0, off)
    r = [name, 'accepts', l0[2], l1[2], 'witnesses equal', same(l0, l1)]
    if name in ('full', 'column in span'):
        l2, l3 = law(s[2], Z, pts, 1), law(s[2], Z, pts, 0)
        n_ = len(l0[0][0])
        v = len(span(l0[1][0]))
        j = lambda a, b: [x | y << 16 * (n_ + 30) for x, y in zip(a, b)]
        vr = [x | y << 16 * n_ for x, y in zip(l0[1][0], l0[1][1])]
        r += [
            'P* accepts',
            l2[2],
            'equal',
            same(l0, l2),
            'without correction term accepts',
            l3[0][3],
            'equal',
            same(l0, l3),
            'pads',
            s[0].pads,
            'dim',
            v,
            'free by count',
            16 * (n_ - 3 - 18 - 4) + 64,
            'shut column bits of 32, given words',
            len(span(j(l0[1][0], l0[1][2]))) - v,
            'P*',
            len(span(j(l2[1][0], l2[1][2]))) - v,
            'given R too',
            len(span(j(vr, l0[1][2]))) - len(span(vr)),
        ]
    return r


OFF = {
    'low': lambda k, i: k == 'f' and i < LO,
    'pad places': lambda k, i: k == 'f' and LO <= i < RI,
    'ring': lambda k, i: k == 'f' and i >= RI,
    'one pad': lambda k, i: k == 'p' and i == LO + 1,
    'pi off pads': lambda k, i: k == 'p' and not LO <= i < RI,
    'pi on data': lambda k, i: k == 'p' and i == DA + 1,
}
if __name__ == '__main__':
    from multiprocessing import Pool

    J = (
        [(s, 'full') for s in (1, 2, 3)]
        + [(4, 'column in span'), (5, 'column in span')]
        + [(6, k) for k in [*OFF, 'idle', 'y8=0', 'y8=1', "mu'=0", 'folds in B', 'sample misses low']]
    )
    for r in Pool().imap(case, J):
        print(*r, flush=True)
