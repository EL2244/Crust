# The compiled three-challenge protocol at toy size, with cheating strategies against it, controls and a simulator.
# usage: python3 toy.py TRIALS sound|fold|partial|hide|mixed
import numpy as np, sys, random, hashlib

rng = np.random.default_rng(1)
random.seed(1)
f = 16
s = 8
c = 2
NQ = (1 << f) - 1
EXP = np.zeros(2 * NQ + 2, dtype=np.int64)
LOG = np.zeros(1 << f, dtype=np.int64)
x = 1
for i in range(NQ):
    EXP[i] = x
    LOG[x] = i
    x <<= 1
    if x >> f:
        x ^= 0x1002D
assert x == 1 and len(set(EXP[:NQ])) == NQ
EXP[NQ : 2 * NQ] = EXP[:NQ]
A = lambda z: np.asarray(z, dtype=np.int64)


def mul(a, b):
    a = A(a)
    b = A(b)
    return np.where((a == 0) | (b == 0), 0, EXP[LOG[a] + LOG[b]])


def inv(a):
    a = A(a)
    assert (a != 0).all()
    return EXP[NQ - LOG[a]]


def pw(a, n):
    a = A(a)
    n = A(n)
    return np.where(a == 0, (n == 0) * 1, EXP[(LOG[a] * n) % NQ])


X_ = lambda a, ax=-1: np.bitwise_xor.reduce(a, axis=ax)


def mm(a, b):
    return X_(mul(A(a)[..., :, None], A(b)), -2)  # (...,n)x(n,k)


def ev(co, pts, lo=0):
    return mm(co, pw(A(pts)[None, :], (np.arange(A(co).shape[-1]) + lo)[:, None]))


def lag(nodes, pts):
    nodes = A(nodes)
    pts = A(pts)
    out = np.zeros((len(pts), len(nodes)), dtype=np.int64)
    d = nodes[:, None] ^ nodes[None, :]
    np.fill_diagonal(d, 1)
    w = (-LOG[d].sum(1)) % NQ
    e = pts[:, None] ^ nodes[None, :]
    hit = e == 0
    e1 = np.where(hit, 1, e)
    tot = LOG[e1].sum(1)
    out = EXP[(tot[:, None] - LOG[e1] + w[None, :]) % NQ]
    r = hit.any(1)
    out[r] = hit[r] * 1
    return out


def solve(M, b):  # any solution of M z=b over F (stays in K if data in K); None if none
    M = np.concatenate([A(M), A(b).reshape(len(M), -1)], 1).copy()
    n = M.shape[1] - A(b).reshape(len(M), -1).shape[1]
    r = 0
    piv = []
    for j in range(n):
        p = [i for i in range(r, len(M)) if M[i, j]]
        if not p:
            continue
        M[[r, p[0]]] = M[[p[0], r]]
        M[r] = mul(M[r], inv(M[r, j]))
        for i in range(len(M)):
            if i != r and M[i, j]:
                M[i] ^= mul(M[r], M[i, j])
        piv.append(j)
        r += 1
        if r == len(M):
            break
    if M[r:, n:].any():
        return None, r
    z = np.zeros((n, M.shape[1] - n), dtype=np.int64)
    for i, j in enumerate(piv):
        z[j] = M[i, n:]
    return z, r


def pmul(a, b):
    o = np.zeros(len(a) + len(b) - 1, dtype=np.int64)
    for i, v in enumerate(a):
        o[i : i + len(b)] ^= mul(v, b)
    return o


def pdiv(a, e, t):  # divide by X^e+t
    a = A(a).copy()
    q = np.zeros(max(len(a) - e, 0), dtype=np.int64)
    for n in range(len(a) - 1, e - 1, -1):
        q[n - e] = a[n]
        a[n - e] ^= mul(a[n], t)
    return q, a[:e]


gK = int(EXP[257])
Ks = pw(gK, np.arange(255))
Kset = set(Ks.tolist()) | {0}
beta = pw(gK, np.arange(s))
sym = {}
for b in range(256):
    v = 0
    for u in range(s):
        if b >> u & 1:
            v ^= int(beta[u])
    sym[v] = b
bits = lambda z: A([[sym[int(v)] >> u & 1 for u in range(s)] for v in z])
rK = lambda *sh: np.concatenate([[0], Ks])[rng.integers(0, 256, sh)]
rF = lambda *sh: rng.integers(0, 1 << f, sh)


def rFo():
    while 1:
        v = int(rF())
        if v not in Kset:
            return v


# ---- the field E = F[w]/(w^2+w+NU), arrays with leading axis 2
NU = next(v for v in range(65535, 2, -1) if X_(pw(v, 1 << np.arange(16))) == 1)


def mE(a, b):
    a = A(a)
    b = A(b)
    t = mul(a[1], b[1])
    return np.stack([mul(a[0], b[0]) ^ mul(NU, t), mul(a[0], b[1]) ^ mul(a[1], b[0]) ^ t])


def pE(a, n):
    o = [A(a)]
    for _ in range(n - 1):
        o.append(mE(o[-1], a))
    return np.stack(o, 1)  # (2,n): powers 1..n


m = 5
a = 2
k2 = 32
k = 64
m2 = 16
mu = 12
g = 2
ks = 128
t1 = 4
t2 = 4
Pt = 10
Pb = 8
phi = 2
H = Ks[:m]
YP = Ks[10:34]
pi = lambda x: mul(x, x) ^ x
fib = sorted({min(int(x), int(x) ^ 1) for x in Ks if x != 1})[:124]
D1 = A([y for x in fib for y in (x, x ^ 1)])
n1 = 248
D2 = A([v for v in range(2, 2000) if v not in Kset][:512])
n2 = 512
order = [(0, 0), (0, 1), (3, 2)]
order += [(t, cl) for cl in range(3) for t in range(4) if (t, cl) not in order]
cell = {x: i for i, x in enumerate(order)}
ty = [x[0] for x in order]
pv = [cell[t - 1, cl] if t else cell.get((3, cl - 1), 15) for t, cl in order]
ms = [cell[0, cl] for t, cl in order]
aff = lambda pool: random.sample(pool, 3) + ([50] if random.random() < 0.5 else [])
GT = {}
for t in range(4):
    ext = list(range(32, 40)) + list(range(42, 50)) + list(range(8, 21))
    GT[t, (0, 1)] = None if t == 0 else [(u, [aff(ext + list(range(u))) for _ in range(2)], aff(ext)) for u in range(s)]
    GT[t, (1, 0)] = [
        (22 + u, [aff(ext + list(range(8)) + list(range(22, 22 + u))) for _ in range(3)], aff(ext)) for u in range(s)
    ]
    GT[t, (0, 0)] = {0: list(range(8)), 3: list(range(22, 30))}.get(t)
    GT[t, (1, 1)] = None
SL = [(0, 0), (0, 1), (1, 0), (1, 1)]
CP = (0, 0)


def Phi(t, p, w):
    G_ = GT[t, p]
    o = np.zeros(w.shape[:-1], dtype=np.int64)
    for u in range(s if G_ else 0):
        if p == CP:
            z = w[..., G_[u]]
        else:
            out, fs, l = G_[u]
            z = 1
            for q in fs:
                z = mul(z, X_(w[..., q]))
            z = z ^ X_(w[..., l]) ^ w[..., out]
        o ^= mul(beta[u], z)
    return o


def full(W, i):
    return np.concatenate(
        [W[..., i, :], W[..., pv[i], 22:], W[..., ms[i], :8], np.ones(W.shape[:-2] + (1,), dtype=np.int64)], -1
    )


C0 = A([4660, 22136])
GL = [[(l, cell[3, 2], A([1, 0])), (l + 1, cell[0, 0], A([1, 0]))] for l in range(m - 1)] + [[(0, cell[0, 1], C0)]]
stmt = lambda x0: np.concatenate([np.zeros((2, m - 1), dtype=np.int64), mul(C0, x0)[:, None]], 1)


def witness(x0, fl=()):
    w = rng.integers(0, 2, (m, 16, k2))
    for l in range(m):
        if l:
            w[l, cell[0, 0], :8] = w[l - 1, cell[3, 2], 22:30]
        else:
            w[0, cell[0, 1], :8] = bits([x0])[0]
        for cl in range(3):
            for t in range(4):
                i = cell[t, cl]
                for p in ((0, 1), (1, 0)):
                    for out, fs, li in GT[t, p] or []:
                        z = full(w[l], i)
                        v = 1
                        for q in fs:
                            v &= X_(z[q])
                        w[l, i, out] = v ^ X_(z[li]) ^ ((l, i, out) in fl)
    return w


Zc = A([1])
for h_ in H:
    Zc = pmul(Zc, [h_, 1])


def lam(pts):
    pts = A(pts)
    Z = ev(Zc, pts)
    return np.concatenate(
        [lag(H, pts), np.stack([mul(mul(Z, pw(pts, j)), beta[u]) for j in range(c) for u in range(s)], 1)], 1
    )


fold = lambda B, pts: X_(B[None] * lam(pts)[:, :, None, None], 1)
BJ = {0: (1, 3), 1: (2, 4)}
BS = [(p0, b, 'L', l) for p0 in BJ for b in range(BJ[p0][0]) for l in range(m)] + [
    (p0, BJ[p0][0], 'M', j) for p0 in BJ for j in range(BJ[p0][1])
]
bv = lambda st, pts: mul(pw(ev(Zc, pts), st[1]), lag(H, pts)[:, st[3]] if st[2] == 'L' else pw(A(pts), st[3]))
PM = np.zeros((k, ks), dtype=np.int64)
p_ = A([1])
for n in range(k):
    PM[n, : len(p_)] = p_
    p_ = pmul([0, 1, 1], p_)
QI = {}
for p0 in BJ:  # interpolation in the basis {L_l} + {Z beta}
    L_ = [st for st in BS if st[0] == p0]
    n = len(L_) + m
    M = np.stack([mul(ev(Zc, YP[:n]), bv(st, YP[:n])) for st in L_] + [lag(H, YP[:n])[:, l] for l in range(m)], 1)
    QI[p0] = (L_, n, solve(M, np.eye(n, dtype=np.int64))[0])


def setup(e_=4, tails=(30, 31), dup=False, dep=False, b=(3, 3, 3)):
    global e, P, D, ap, OFF, m2p, TD, H2, j0, v0, loc, nQ, N0, TW, DUP, DEP, GR, LT, LTp, LTm, VI, ID, nS
    e = e_
    P = e * g * 3
    D = ks + P
    ap = -(-D // k2)
    OFF = [j * k2 for j in range(ap - 1)] + [D - k2]
    m2p = m2 + phi * ap
    nS = 4 * (m2p - 1) + 1
    TD = A(range(3000, 3000 + nS))
    H2 = TD[:m2p]
    j0, v0 = divmod(P - 1, k2)
    loc = {st: divmod(n, e - 1) for n, st in enumerate(BS)}
    nQ = len(BS) // (e - 1) + 1
    N0 = m + f + nQ + 1
    TW = list(tails)
    DUP = dup
    DEP = dep
    GR = b
    LT = lag(H2, TD)
    LTp, LTm = pm(LT)
    ID = repr((e, tails, dup, dep, b, m, a, k2, mu, g, ks, t1, t2, GT, pv, ms, loc)).encode()
    if 'VI' not in globals():
        VI = solve(pw(TD[:, None], np.arange(nS)[None]), np.eye(nS, dtype=np.int64))[0]


def pm(L):
    Lp = np.zeros_like(L)
    Lm = np.zeros_like(L)
    for i in range(mu):
        Lp[:, pv[i]] ^= L[:, i]
        Lm[:, ms[i]] ^= L[:, i]
    return Lp, Lm


def pack(B):
    U = np.zeros((len(B), k), dtype=np.int64)
    for i in range(m2):
        U[:, i // s :: a] ^= B[:, i, :] * beta[i % s]
    return U


def quot(B):
    W = fold(B, YP)
    Q = np.zeros((nQ, ks), dtype=np.int64)
    Zy = ev(Zc, YP)
    fw = [full(W, i) for i in range(mu)]
    for p in SL:
        L_, n, I = QI[p[0]]
        R = np.stack([Phi(ty[i], p, fw[i]) for i in range(mu)], 1)
        if p == CP:
            R = mul(R, Zy[:, None])
        z = mm(I, R[:n])
        for t, st in enumerate(L_):
            r, j = loc[st]
            Q[r, e * (g * np.arange(mu) + p[1]) + j] = z[t]
    return Q


class Pf:
    pass


K0 = np.concatenate([[0], Ks])


def P1(w, R):
    o = Pf()
    o.B = np.concatenate([w, R.integers(0, 2, (f, m2, k2))])
    o.B[:, :, TW] = R.integers(0, 2, (m + f, m2, len(TW)))
    o.Q = quot(o.B)
    o.Q[:, e - 1 :: e] = K0[R.integers(0, 256, o.Q[:, e - 1 :: e].shape)]
    o.M2 = R.integers(0, 1 << f, ks)
    o.M2[0::e] = 0
    o.M1 = R.integers(0, 1 << f, (2, D))
    o.M1[:, P - 1] = 0
    return o


# rows: U,Q,M'',M'(2)
cols = lambda o, xs: np.concatenate([ev(pack(o.B), pi(xs)), ev(o.Q, xs), ev(o.M2, xs)[None], ev(o.M1, xs)])


class St:
    def __init__(z, b):
        z.b = b
        z.i = 4

    def w(z, ok=lambda v: True, mod=None):
        while 1:
            v = int.from_bytes(z.b[z.i : z.i + 2], 'little')
            z.i += 2
            assert z.i <= len(z.b)
            if mod:
                if v < 65536 // mod * mod:
                    return v % mod
            elif ok(v):
                return v


def coin1(b, r=None):
    z = St(b)
    q = Pf()
    nk = lambda v: v not in Kset
    q.r, q.tau, q.kap, q.g2 = z.w(nk), z.w(nk), z.w(bool), z.w(bool)

    def E_():
        while 1:
            v = A([z.w(), z.w()])
            if v.any():
                return v

    q.th, q.ga = E_(), E_()
    if DEP:
        q.kap = q.tau
    if r is not None:
        q.r = r
    q.Z = int(ev(Zc, [q.r])[0])
    q.lam = lam([q.r])[0]
    q.g = pE(q.ga, N0 + 1)
    q.tp = pE(q.th, m)
    q.nu = np.zeros((nQ, e), dtype=np.int64)
    q.mu = np.zeros((2, nQ, P), dtype=np.int64)
    for st, (r_, j) in list(loc.items()) + ([(BS[0], (nQ - 1, e - 2))] if DUP else []):
        al = mul(mul(q.Z, bv(st, [q.r])[0]), pw(q.kap, st[0] + 1))
        q.nu[r_, (e - j) % e] = al if j == 0 else mul(al, inv(q.tau))
    for n, row in enumerate(GL):
        for l, i, co in row:
            r_, j = loc[0, 0, 'L', l]
            q.mu[:, r_, P - 1 - e * g * i - j] ^= mE(q.tp[:, n], co)
    return q


def coin2(b):
    z = St(b)
    q = Pf()
    q.r2, q.ze, q.b = z.w(), z.w(), z.w()
    q.ix = A([62 * j + z.w(mod=62) for j in range(t1)])
    q.xs = D1[q.ix]
    q.br = pw(q.b, np.arange(1, m2p + 1))
    q.L = lag(H2, [q.r2])
    q.Lp, q.Lm = pm(q.L)
    return q


def coin3(b):
    z = St(b)
    return A([128 * j + z.w(mod=128) for j in range(t2)])


gc = lambda j: [m2 + phi * j, m2 + phi * j + 1]


def Sval(q, E, top, bot, L):
    w = np.concatenate([E, top, bot, np.ones(E.shape[:-1] + (1,), dtype=np.int64)], -1)
    o = 0
    for t in range(4):
        v = 0
        for p in SL:
            v = v ^ mul(mul(mul(pw(q.tau, p[1]), pw(q.kap, p[0] + 1)), q.Z if p == CP else 1), Phi(t, p, w))
        o = o ^ mul(X_(L[:, [i for i in range(mu) if ty[i] == t]]), v)
    return o ^ mul(X_(L[:, gc(j0)]), E[:, v0])


def mkS(o, q):
    o.Sv = Sval(q, mm(LT, o.R), mm(LTp, o.R)[:, 22:], mm(LTm, o.R)[:, :8], LT)


def Gparts(o, q):
    N = np.zeros(ks + e - 1, dtype=np.int64)
    G = np.zeros((2, D), dtype=np.int64)
    for r in range(nQ):
        N ^= pmul(q.nu[r], o.Q[r])
        if q.mu[:, r].any():
            for y in (0, 1):
                G[y, : D - 1] ^= pmul(q.mu[y, r], o.Q[r])
    N[:ks] ^= mul(q.g2, o.M2)
    qq, rem = pdiv(N, e, q.tau)
    G[0, P : P + len(qq)] ^= qq
    G[:, P:] ^= mm(q.g[:, :N0], np.concatenate([mm(pack(o.B), PM), o.Q, o.M2[None]]))
    return G, rem


def rows(o, q):
    bl = [o.G[:, x : x + k2].copy() for x in OFF]
    bl[-1][:, : OFF[-2] + k2 - OFF[-1]] = 0
    o.R = np.concatenate([o.wh] + bl)
    mkS(o, q)


def P2(o, q):
    G, o.rem = Gparts(o, q)
    o.G = G ^ mE(q.g[:, N0][:, None], o.M1)
    o.wh = fold(o.B, [q.r])[0]
    rows(o, q)


def Grhs(q, rem, x, cl):  # right side of the column equation for G, without M'
    Q = cl[m + f : m + f + nQ]
    nu = X_(mul(ev(q.nu, [x])[:, 0], Q)) ^ mul(q.g2, cl[N0 - 1]) ^ ev(rem, [x])[0]
    br = X_(mul(q.g[:, :N0], cl[:N0]))
    br[0] ^= mul(nu, inv(pw(x, e) ^ q.tau))
    return X_(mul(ev(q.mu, [x])[..., 0], Q)) ^ mul(pw(x, P), br)


def claims(q, rem, xs, C, conj=s):
    out = []
    ii = np.arange(m2)
    for j, x in enumerate(xs):
        z = pi(x)
        for cc in range(conj):
            wt = np.zeros(m2p, dtype=np.int64)
            wt[:m2] = pw(mul(beta[ii % s], pw(z, ii // s)), 1 << cc)
            out.append((wt, int(X_(mul(q.lam, pw(C[: m + f, j], 1 << cc)))), int(pw(z, a << cc))))
        val = Grhs(q, rem, x, C[:, j]) ^ mE(q.g[:, N0], C[N0:, j])
        for y in (0, 1):
            wt = np.zeros(m2p, dtype=np.int64)
            wt[m2 + y :: 2] = pw(x, A(OFF))
            out.append((wt, int(val[y]), int(x)))
    return out


def P3(o, q, q2, C, conj=s):
    o.E = mm(q2.L, o.R)[0]
    G = np.zeros(Pb + k2 + Pt, dtype=np.int64)
    G[Pb + Pt :] ^= mm(q2.Lp, o.R)[0]
    G[:k2] ^= mm(q2.Lm, o.R)[0]
    G[Pb : Pb + k2] ^= mm(q2.br, o.R)
    cl = claims(q, o.rem, q2.xs, C, conj)
    Lh = mm(np.stack([x[0] for x in cl]), o.R)
    pp = A([x[2] for x in cl])
    zz = pw(q2.ze, np.arange(1, len(cl) + 1))
    cy = 0
    for n in range(k2 - 1, 0, -1):
        cy = Lh[:, n] ^ mul(cy, pp)
        G[Pb + n - 1] ^= X_(mul(zz, cy))
    o.g = G


# ---- compilation
h = lambda *z: hashlib.blake2b(b''.join(len(y).to_bytes(4, 'little') + y for y in z), digest_size=32).digest()
by = lambda z: A(z).astype('<u2').tobytes()
un = lambda b: np.frombuffer(b, '<u2').astype(np.int64)
i2 = lambda n: int(n).to_bytes(2, 'little')
PROG = {}


def Orc(*z):
    q = b''.join(len(y).to_bytes(4, 'little') + y for y in z)
    return PROG.get(q) or hashlib.shake_256(q).digest(400)


def tree(tag, lv):
    T = [lv]
    while len(T[-1]) > 1:
        x = T[-1]
        T.append([h(tag, i2(len(T)), i2(i), x[2 * i], x[2 * i + 1]) for i in range(len(x) // 2)])
    return T


path = lambda T, i: b''.join(T[d][(i >> d) ^ 1] for d in range(len(T) - 1))


def climb(tag, lf, i, p):
    for d in range(len(p) // 32):
        sb = p[32 * d : 32 * d + 32]
        lf = h(tag, i2(d + 1), i2(i >> 1), *((sb, lf) if i & 1 else (lf, sb)))
        i >>= 1
    return lf


def absorb(st, *z):
    st = st.copy()
    for y in z:
        st.update(len(y).to_bytes(4, 'little') + y)
    return st


dg = lambda st: st.digest()[:24]
zero = lambda b, n: int.from_bytes(b[:4], 'little') % (1 << n) == 0


def grind(st, x, ds, i, ans=None):
    n = 0
    while 1:
        s2 = absorb(st, i2(n))
        d = dg(s2)
        qq = (ID, by(x), *ds, d)
        if ans is not None:
            PROG[b''.join(len(y).to_bytes(4, 'little') + y for y in qq)] = ans if n == 2 else b'\x01' + bytes(399)
        b = Orc(*qq)
        if zero(b, GR[i]):
            return s2, d, i2(n), b
        n += 1


nb = m + f


def close(o, C1, x, pub, R, s2=None, s3=None, conj=s, ans=(None,) * 3, sim=False):
    sa = [R.bytes(32) for _ in range(125 + n1)]
    hb = [h(b'b', i2(i), sa[i], by(C1[:nb, 2 * i])) for i in range(124)]
    hs = [h(b's', i2(i), sa[124 + i], by(C1[nb:, i])) for i in range(n1)]
    T1 = tree(b'1', [h(b'l', i2(i), hb[i], hs[2 * i], hs[2 * i + 1]) for i in range(124)] + [bytes(32)] * 4)
    rt1 = T1[-1][0]
    st, d1, u1, b = grind(absorb(hashlib.blake2b(), sa[-1], rt1, pub), x, [], 0, ans[0])
    q = coin1(b)
    if not sim:
        P2(o, q)
    if s2:
        s2(o, q)
    C2 = ev(o.R, D2)
    T2 = tree(b'2', [h(b'c', i2(i), by(C2[:, i])) for i in range(n2)])
    S = mm(VI, o.Sv[:, None])[:, 0]
    st, d2, u2, b = grind(absorb(st, T2[-1][0], by(S), by(o.rem)), x, [d1], 1, ans[1])
    q2 = coin2(b)
    P3(o, q, q2, C1[:, q2.ix], conj)
    if s3:
        s3(o, q, q2)
    st, d3, u3, b = grind(absorb(st, by(o.E), by(o.g)), x, [d1, d2], 2, ans[2])
    ys = coin3(b)
    B = [sa[-1], rt1, pub, u1, T2[-1][0], by(S), by(o.rem), u2, by(o.E), by(o.g), u3]
    for i in q2.ix:
        B += [sa[i // 2], by(C1[:nb, i]), sa[124 + i], by(C1[nb:, i]), hs[i ^ 1], path(T1, i // 2)]
    for i in ys:
        B += [by(C2[:, i]), path(T2, i)]
    return d1 + d2 + d3, b''.join(B)


def Prove(seed, x, w, pub=b'pubdata0', pre=None, **kw):
    # PRF-seeded generator (toy PRG)
    R = np.random.default_rng(int.from_bytes(hashlib.blake2b(ID + by(x) + pub + by(w), key=seed).digest(), 'little'))
    o = P1(w, R)
    if pre:
        pre(o)
    return close(o, cols(o, D1), x, pub, R, **kw)


def fmt():
    return (
        [32, 32, 8, 2, 32, 2 * nS, 2 * e, 2, 2 * k2, 2 * (Pb + k2 + Pt), 2]
        + [32, 2 * nb, 32, 2 * (nQ + 3), 32, 32 * 7] * t1
        + [2 * m2p, 32 * 9] * t2
    )


def Verify(x, stub, body, off=(), conj=s):
    L = fmt()
    if len(stub) != 72 or len(body) != sum(L):
        return False
    B = []
    p = 0
    for n in L:
        B.append(body[p : p + n])
        p += n
    d = [stub[:24], stub[24:48], stub[48:]]
    st = hashlib.blake2b()
    an = []
    for i, z in enumerate((B[:4], B[4:8], B[8:11])):
        st = absorb(st, *z)
        an.append(Orc(ID, by(x), *d[: i + 1]))
        if dg(st) != d[i] or not zero(an[i], GR[i]):
            return False
    q, q2, ys = coin1(an[0]), coin2(an[1]), coin3(an[2])
    S, rem, E, G = un(B[5]), un(B[6]), un(B[8]), un(B[9])
    C = []
    C2 = []
    for j, i in enumerate(q2.ix):
        sb, cb, ss, cs, sib, pa = B[11 + 6 * j : 17 + 6 * j]
        hs = h(b's', i2(i), ss, cs)
        if (
            climb(
                b'1',
                h(b'l', i2(i // 2), h(b'b', i2(i // 2), sb, cb), *((sib, hs) if i & 1 else (hs, sib))),
                int(i // 2),
                pa,
            )
            != B[1]
        ):
            return False
        C.append(un(cb + cs))
        if any(int(v) not in Kset for v in C[-1][: nb + nQ]):
            return False
    for j, i in enumerate(ys):
        cc, pa = B[11 + 6 * t1 + 2 * j : 13 + 6 * t1 + 2 * j]
        C2.append(un(cc))
        if climb(b'2', h(b'c', i2(i), cc), int(i), pa) != B[4]:
            return False
    C = np.stack(C, 1)
    C2 = np.stack(C2, 1)
    Se = ev(S, H2)
    y = D2[ys]
    if 1 not in off and X_(mul(pw(q.tau, g * np.arange(mu)), Se[:mu])) != rem[0]:
        return False
    if 2 not in off and (Se[gc(j0)] != X_(mE(q.tp, x))).any():
        return False
    if 3 not in off and ev(S, [q2.r2])[0] != Sval(q, E[None], G[None, Pb + k2 :], G[None, :Pb], q2.L)[0]:
        return False
    if 4 not in off and (ev(E, y) != mm(q2.L, C2)[0]).any():
        return False
    if 5 not in off:
        rh = mul(pw(y, Pt), mm(q2.Lp, C2)[0]) ^ mul(pw(inv(y), Pb), mm(q2.Lm, C2)[0]) ^ mm(q2.br, C2)
        for n, (wt, val, z) in enumerate(claims(q, rem, q2.xs, C, conj)):
            rh ^= mul(pw(q2.ze, n + 1), mul(mm(wt, C2) ^ val, inv(y ^ z)))
        if (ev(G, y, -Pb) != rh).any():
            return False
    return True


# ---- tests
LC = cell[3, 2]


def true():
    x0 = int(rK())
    return stmt(x0), witness(x0)


def fgate():
    x0 = int(rK())
    return stmt(x0), witness(x0, {(m - 1, LC, 29)})


def fglue():
    x0 = int(rK())
    return stmt(x0 ^ 1), witness(x0)


def two():
    x0 = int(rK())
    return stmt(x0), witness(x0, {(2, 5, 3), (2, 5, 25)})


df = lambda o, q: int(X_(mul(pw(q.tau, g * np.arange(mu)), o.Sv[:mu])) ^ o.rem[0])
AZ = np.arange(1 << f)
LZ = lag(A(range(1, 6)), AZ)


def root(fn):
    v = mm(LZ, A([fn(z) for z in range(1, 6)])[:, None])[:, 0]
    rt = AZ[v == 0]
    fn(int(rt[0]) if len(rt) else 0)


def pS(o, q):
    o.Sv[0] ^= df(o, q)


def pRem(o, q):
    o.rem[0] ^= df(o, q)


def pdir(ker):
    def fn(o, q):
        d = np.zeros_like(o.R)
        d[LC, 29] = 1
        R0 = o.R.copy()
        if ker:
            d[LC, 29] = beta[7]
            d[7, 29] = beta[LC]

        def t(z):
            o.R = R0 ^ mul(d, z)
            mkS(o, q)
            return df(o, q)

        root(t)

    return fn


def p3(wh):
    def fn(o, q, q2):
        tg = mm(lag(TD, [q2.r2]), o.Sv[:, None])[0, 0]
        for ix in {'E': [29], 'top': range(Pb + k2, Pb + k2 + 8), 'bot': range(8)}[wh]:
            ar = o.E if wh == 'E' else o.g
            b0 = ar[ix]
            last = [1]

            def t(z):
                ar[ix] = b0 ^ z
                last[0] = int(Sval(q, o.E[None], o.g[None, Pb + k2 :], o.g[None, :Pb], q2.L)[0] ^ tg)
                return last[0]

            root(t)
            if last[0] == 0:
                return

    return fn


def run(nm, N, mk, off=None, conjc=None, **kw):
    ac = ct = 0
    for n in range(N):
        x, w = mk()
        XX[0] = x
        pf = Prove(rng.bytes(32), x, w, **kw)
        ac += Verify(x, *pf)
        if off:
            ct += Verify(x, *pf, off=off)
        if conjc:
            ct += Verify(x, *Prove(rng.bytes(32), x, w, conj=1, **kw), conj=1)
    print(nm, f'accepted {ac}/{N}', f'| control {ct}/{N}' if off or conjc else '', flush=True)


XX = [0]


def pG(o, q):
    o.G[:, P - 1] = X_(mE(q.tp, XX[0]))
    rows(o, q)


def dupf(o):
    r, j = loc[BS[0]]
    n = e * g * cell[0, 1]
    o.Q[r, n + j] ^= 1
    o.Q[nQ - 1, n + e - 2] ^= 1


def hide(xs, r=None):
    x0 = int(rK())
    q = coin1(rng.bytes(400), r)
    o = P1(witness(x0), rng)
    P2(o, q)
    C = cols(o, xs)
    p = P1(witness(x0), rng)
    nt = [v for v in range(k2) if v not in TW]
    tb = np.zeros(1, dtype=np.int64)
    for b in q.lam[m:]:
        tb = np.concatenate([tb, tb ^ b])
    iv = -np.ones(1 << f, dtype=np.int64)
    iv[tb] = AZ
    p.B[m:, :, nt] = 0
    z = iv[(fold(p.B, [q.r])[0] ^ o.wh)[:, nt]]
    if (z < 0).any():
        return False
    for u in range(f):
        p.B[m + u][:, nt] = z >> u & 1
    if TW:
        p.B[:, :, TW] = 0
        ex = [a * v + i for v in TW for i in range(a)]
        z, _ = solve(pw(pi(xs)[:, None], A(ex)[None]), (C[:nb] ^ ev(pack(p.B), pi(xs))).T)
        if z is None:
            return False
        for n, x in enumerate(ex):
            p.B[:, (x % a) * s : (x % a) * s + s, x // a] = bits(z[n])
    p.Q = quot(p.B)
    ex = np.arange(e - 1, ks, e)
    z, _ = solve(pw(xs[:, None], ex[None]), (C[nb : nb + nQ] ^ ev(p.Q, xs)).T)
    if z is None:
        return False
    p.Q[:, ex] = z.T
    p.M2[:] = 0
    _, r0 = Gparts(p, q)
    ex = A([n for n in range(ks) if n % e])
    M = np.concatenate(
        [np.stack([mul(q.g2, pw(q.tau, ex // e)) * (ex % e == j) for j in range(1, e)]), pw(xs[:, None], ex[None])]
    )
    z, _ = solve(M, np.concatenate([(r0 ^ o.rem)[1:], C[N0 - 1]]))
    if z is None:
        return False
    p.M2[ex] = z[:, 0]
    G, _ = Gparts(p, q)
    p.M1 = mE(invE(q.g[:, N0])[:, None], G ^ o.G)
    P2(p, q)
    return not p.M1[:, P - 1].any() and all(
        (u == v).all() for u, v in ((p.wh, o.wh), (p.rem, o.rem), (p.G, o.G), (cols(p, xs), C), (p.Sv, o.Sv))
    )


def invE(z):
    cj = A([z[0] ^ z[1], z[1]])
    return mul(cj, inv(mE(z, cj)[0]))


def Sim(x):
    an = [bytes(4) + rng.bytes(396) for _ in range(3)]
    q = coin1(an[0])
    q2 = coin2(an[1])
    xs = q2.xs
    o = Pf()
    o.wh = rF(m2, k2)
    o.wh[:, TW] = 0
    o.rem = rF(e)
    o.G = rF(2, D)
    o.G[:, P - 1] = X_(mE(q.tp, x))
    C = np.concatenate([rK(nb + nQ, t1), rF(3, t1)])
    rows(o, q)
    cl = claims(q, o.rem, xs, C)
    ex = A([a * v + i for v in TW for i in range(a)])
    Y = []
    for cc in range(s):
        Y.append(
            solve(
                pw(pw(pi(xs), 1 << cc)[:, None], ex[None]),
                [
                    cl[j * (s + 2) + cc][1] ^ int(ev(mm(cl[j * (s + 2) + cc][0], o.R), [cl[j * (s + 2) + cc][2]])[0])
                    for j in range(t1)
                ],
            )[0][:, 0]
        )
    z = solve(pw(beta[None], (1 << np.arange(s))[:, None]), A(Y))[0]
    for n, y in enumerate(ex):
        o.wh[(y % a) * s : (y % a) * s + s, y // a] = z[:, n]
    rows(o, q)
    pRem(o, q)
    for j, y in enumerate(xs):
        C[N0:, j] = mE(invE(q.g[:, N0]), Grhs(q, o.rem, y, C[:, j]) ^ ev(o.G, [y])[:, 0])
    C1 = np.zeros((N0 + 2, n1), dtype=np.int64)
    C1[:, q2.ix] = C
    C1[:nb, q2.ix ^ 1] = C[:nb]
    return close(o, C1, x, b'pubdata0', rng, ans=an, sim=True)


rx = lambda: D1[62 * np.arange(t1) + rng.integers(0, 62, t1)]


def find(bad):
    while 1:
        xs = rx()
        if bad(xs):
            return xs


if __name__ == '__main__':
    N = int(sys.argv[1])
    part = sys.argv[2]
    setup()
    if part == 'sound':
        print('e,P,D,nQ,m2p,n1,n2,body', e, P, D, nQ, m2p, n1, n2, sum(fmt()))
        run('honest', 2 * N, true)
        x, w = true()
        pf = Prove(b'k' * 32, x, w)
        print('deterministic', pf == Prove(b'k' * 32, x, w), 'other seed differs', pf != Prove(b'j' * 32, x, w))
        p = 0
        ac = tot = 0
        for n in fmt():
            for t in {0, n - 1, int(rng.integers(n))}:
                b = bytearray(pf[1])
                b[p + t] ^= 1 << int(rng.integers(8))
                ac += Verify(x, pf[0], bytes(b))
                tot += 1
            p += n
        for t in range(72):
            b = bytearray(pf[0])
            b[t] ^= 1
            ac += Verify(x, bytes(b), pf[1])
            tot += 1
        print(
            'bit flips in all',
            len(fmt()),
            'body fields and stub accepted',
            ac,
            '/',
            tot,
            '; short/long body',
            Verify(x, pf[0], pf[1][:-1]),
            Verify(x, pf[0], pf[1] + b'0'),
        )
        print('other statement, same proof accepted', sum(Verify(x ^ stmt(v), *pf) for v in Ks[:100]), '/100')
        run('false gate', N, fgate, (1,))
        run('+S', N, fgate, (3,), s2=pS)
        run('+rem', N, fgate, (5,), s2=pRem)
        run('false glue', N, fglue, (2,))
        run('+G', N, fglue, (5,), s2=pG)

        def nK(o):
            o.Q[0, e - 1] ^= rFo()

        run('symbol row outside K (format)', N, true, pre=nK)
        run('split copy, injective map', N, fglue, pre=dupf)
        run('two false gates, free kap', N, two)
        setup(dup=True)
        run('CONTROL honest, duplicated weight', 3, true)
        run('CONTROL split copy, duplicated weight', N, fglue, pre=dupf)
        setup(dep=True)
        run('CONTROL two false gates, kap=tau', N, two)
    if part == 'fold':
        run('+w^', N, fgate, (5,), s2=pdir(0))
        run('+w^ in kernel of K-fold (control: one conjugate)', N, fgate, conjc=1, s2=pdir(1))
        for wh, of in (('E', 4), ('top', 5), ('bot', 5)):
            run('+S+' + wh, N, fgate, (of,), s2=pS, s3=p3(wh))
    if part == 'partial':
        setup(b=(0, 0, 0))
        ex = A([n for n in range(D) if n != P - 1])
        while 1:
            pts = np.concatenate([D1[62 * j + rng.choice(62, 38 - (j == 0), replace=False)] for j in range(4)])
            I, rk = solve(pw(pts[:, None], ex[None]), np.eye(D - 1, dtype=np.int64))
            if I is not None:
                break

        def part_(o, q):
            d = df(o, q)
            o.rem[0] ^= d
            o.G[0, ex] ^= mm(I, mul(mul(pw(pts, P), d), inv(pw(pts, e) ^ q.tau))[:, None])[:, 0]
            rows(o, q)

        print('predicted', round(37 * 38**3 / 62**4, 3), 'position term of eps2 at A1=200:', round((199 / 248) ** 4, 3))
        run('false gate, G refitted on D-1 points', N, fgate, s2=part_)
    if part == 'hide':
        T = lambda nm, fn: print(nm, sum(bool(fn()) for _ in range(N)), '/', N, flush=True)
        b3 = lambda xs: len(set(pw(xs, 3).tolist())) < t1
        bs = lambda xs: solve(pw(pi(xs)[:, None], A([42, 43, 62, 63])[None]), [0] * 4)[1] < 4
        T('identical view, random points', lambda: hide(rx()))
        T('identical view, points with equal cubes', lambda: hide(find(b3)))
        T('identical view, points bad for split tails', lambda: hide(find(bs)))
        T('CONTROL r a lane', lambda: hide(rx(), int(H[1])))
        T('  r in K off the lanes', lambda: hide(rx(), int(Ks[77])))

        def sm():
            x = stmt(int(rK()))
            pf = Sim(x)
            r = Verify(x, *pf)
            PROG.clear()
            return r and not Verify(x, *pf)

        T('simulator accepted with programmed oracle, rejected without', sm)
        setup(tails=(21, 31))
        T('CONTROL split tails, bad points', lambda: hide(find(bs)))
        T('  split tails, random points', lambda: hide(rx()))
        setup(tails=())
        T('CONTROL no bit tails', lambda: hide(rx()))
        setup(e_=3)
        T('CONTROL e=3, equal cubes', lambda: hide(find(b3)))
        T('  e=3, random points', lambda: hide(rx()))
    if part == 'mixed':  # Pi1 mixes a true tuple (48 of 62 points per stratum) and a false one (14 of 62)
        setup(b=(0, 0, 0))
        ac = [0, 0]
        mk = (np.arange(n1) % 62) < 14
        for n in range(N):
            x0 = int(rK())
            o = P1(witness(x0), rng)
            p = P1(witness(x0, {(m - 1, LC, 29)}), rng)
            C = np.where(mk[None], cols(p, D1), cols(o, D1))
            ac[0] += Verify(stmt(x0), *close(o, C, stmt(x0), b'pubdata0', rng))
            ac[1] += Verify(stmt(x0), *close(p, C, stmt(x0), b'pubdata0', rng))
        print(
            'mixed columns: continue as true tuple',
            ac[0],
            '/',
            N,
            'predicted',
            round((48 / 62) ** 4, 3),
            '; as false tuple',
            ac[1],
            '/',
            N,
        )
