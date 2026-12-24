# toy run of the R1CS claim reduction over GF(2^16): honest runs accept, runs with one wrong input or message are
# rejected or leave a false output
import random

random.seed(1)
E = [0] * 131070
Lg = [0] * 65536
x = 1
for i in range(65535):
    E[i] = E[i + 65535] = x
    Lg[x] = i
    x <<= 1
    if x >> 16:
        x ^= 0x1100B
mul = lambda a, b: E[Lg[a] + Lg[b]] if a and b else 0
R = lambda: random.randrange(65536)


def ip(a, b):
    s = 0
    for u, v in zip(a, b):
        s ^= mul(u, v)
    return s


def ten(fs):
    v = [1]
    for a, b in fs:
        v = [mul(a, u) for u in v] + [mul(b, u) for u in v]
    return v


def prod(l):
    p = 1
    for u in l:
        p = mul(p, u)
    return p


def merge_claims(T, cl):  # prover sends outer coefficients, middle one is the claimed value
    be = R()
    pw = [1]
    for _ in cl[1:]:
        pw.append(mul(pw[-1], be))
    O = [0] * len(T)
    th = 0
    for p, (W, t) in zip(pw, cl):
        O = [u ^ mul(p, w) for u, w in zip(O, W)]
        th ^= mul(p, t)
    rs = []
    while len(T) > 1:
        h0 = ip(O[1::2], T[0::2])
        h2 = ip(O[0::2], T[1::2])
        r = R()
        rs.append(r)
        th = h0 ^ mul(r, th) ^ mul(mul(r, r), h2)
        T = [a ^ mul(r, b) for a, b in zip(T[0::2], T[1::2])]
        O = [mul(r, a) ^ b for a, b in zip(O[0::2], O[1::2])]
    return pw, rs, th


sel = lambda j, n: [(0, 1) if j >> i & 1 else (1, 0) for i in range(n)]
fold = lambda fs, rs: prod(mul(a, r) ^ b for (a, b), r in zip(fs, rs))


def run(bad):
    # w[0]=1, w[1]=x, gate g defines w[4+g]
    A = [[R() if j < 4 + g else 0 for j in range(12)] for g in range(8)]
    B = [[R() if j < 4 + g else 0 for j in range(12)] for g in range(8)]
    C = [[int(j == 4 + g) for j in range(12)] for g in range(8)]
    M = [A, B, C]
    ws = []
    xs = []
    for i in range(2):
        w = [1, R(), R(), R()] + [0] * 8
        for g in range(8):
            w[4 + g] = mul(ip(A[g], w), ip(B[g], w))
        ws.append(w)
        xs.append(w[1])
    Psi = [M[a][g][4 * j + c] for a in range(3) for j in range(3) for g in range(8) for c in range(4)] + [0] * (7 * 32)
    hs = []
    for i in range(2):
        s = [R() for _ in range(9)]
        o = R()
        hs.append([o, s, mul(o, ip(Psi, ten([(1, u) for u in s])))])
    c0 = [R() for _ in range(4)]
    xi = [(1, R()), (1, R())]
    t0 = ip(c0, ten(xi))
    if bad == 1:
        ws[1][11] ^= 1
    if bad == 2:
        xs[0] ^= 1
    if bad == 3:
        hs[1][2] ^= 1
    if bad == 4:
        t0 ^= 1
    if bad == 5:
        ws = [[0] * 12, [0] * 12]
    tb = [[ip(m[g], ws[i]) for g in range(8) for i in range(2)] for m in M]
    tau = [R() for _ in range(4)]
    eq = ten([(1 ^ t, t) for t in tau])
    cur = 0
    r = []
    f = lambda v, X: [a ^ mul(X, a ^ b) for a, b in zip(v[0::2], v[1::2])]
    S = lambda e, a, b, c: ip(e, [mul(u, v) ^ z for u, v, z in zip(a, b, c)])
    for _ in range(4):
        s = lambda X: S(f(eq, X), *[f(t, X) for t in tb])
        if s(0) ^ s(1) != cur:
            return False
        X = R()
        cur = s(X)
        r.append(X)
        eq = f(eq, X)
        tb = [f(t, X) for t in tb]
    v = [t[0] for t in tb]
    if mul(eq[0], mul(v[0], v[1]) ^ v[2]) != cur:
        return False
    er = [(1 ^ u, u) for u in r[1:]]
    e = ten(er)
    e0 = [1 ^ r[0], r[0]]
    T = ws[0] + c0 + ws[1] + [0] * 4
    tens = [(xi + sel(3, 3), t0)] + [(sel(c, 2) + sel(4 * i, 3), [1, xs[i]][c]) for i in range(2) for c in range(2)]
    cl = []
    for a in range(3):
        col = [ip(e, [M[a][g][c] for g in range(8)]) for c in range(12)]
        cl.append(([mul(e0[0], u) for u in col] + [0] * 4 + [mul(e0[1], u) for u in col] + [0] * 4, v[a]))
    pw, rs, th = merge_claims(T, cl + [(ten(fs), t) for fs, t in tens])
    wf = [[(u, 1) for u in rs[:2]] + er + sel(3 * a + j, 4) for a in range(3) for j in range(3)]
    psi = [ip(Psi, ten(fs)) for fs in wf]
    if bad == 6:
        psi[4] ^= 1
    Om = 0
    for p, (fs, t) in zip(pw[3:], tens):
        Om ^= mul(p, fold(fs, rs))
    for a in range(3):
        for j in range(3):
            Om ^= prod(
                [pw[a], psi[3 * a + j], mul(e0[0], fold(sel(j, 3), rs[2:])) ^ mul(e0[1], fold(sel(4 + j, 3), rs[2:]))]
            )
    ok1 = mul(Om, ip(T, ten([(1, u) for u in rs]))) == th
    fs2 = [(1, fs, t) for fs, t in zip(wf, psi)] + [(o, [(1, u) for u in s], t) for o, s, t in hs]
    pw, s, th = merge_claims(Psi, [([mul(o, u) for u in ten(fs)], t) for o, fs, t in fs2])
    om = 0
    for p, (o, fs, t) in zip(pw, fs2):
        om ^= prod([p, o, fold(fs, s)])
    return ok1 and mul(om, ip(Psi, ten([(1, u) for u in s]))) == th


for bad in range(7):
    print('case', bad, 'valid outputs', sum(run(bad) for _ in range(30)), 'of 30')
