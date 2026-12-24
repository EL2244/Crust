# abstract model of the multilinear protocol, prime layout, D=2, K=3: exact ranks of the data leak and of the mask rows
import numpy as np, random, sys

p = 10007
K = 3
n = 8
tot = 9
t = 3


def mul(a, b):
    return ((a[0] * b[0] - a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)


def add(a, b):
    return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)


def om(a):
    return ((1 - a[0]) % p, (-a[1]) % p)


def pw(a, e):
    r = (1, 0)
    for _ in range(e):
        r = mul(r, a)
    return r


def eqt(pt):
    T = [(1, 0)]
    for a in pt:
        T = [y for x in T for y in (mul(x, om(a)), mul(x, a))]
    return T


def eqp(pt, bits):
    v = (1, 0)
    for a, b in zip(pt, bits):
        v = mul(v, a if b else om(a))
    return v


def rank(M):
    M = np.array(M, dtype=np.int64) % p
    rk = 0
    R, C = M.shape
    for c in range(C):
        nz = np.nonzero(M[rk:, c])[0]
        if len(nz) == 0:
            continue
        i = nz[0] + rk
        M[[rk, i]] = M[[i, rk]]
        M[rk] = M[rk] * pow(int(M[rk, c]), p - 2, p) % p
        rows = np.nonzero(M[rk + 1 :, c])[0] + rk + 1
        M[rows, c:] = (M[rows, c:] - np.outer(M[rows, c], M[rk, c:])) % p
        rk += 1
        if rk == R:
            break
    return rk


def run(Lam, drop=None, seed=0):
    random.seed(seed)
    rnd = lambda: (random.randrange(2, p), random.randrange(1, p))
    r = [rnd() for _ in range(tot)]
    z = [rnd() for _ in range(tot)]
    rho = [rnd() for _ in range(K)]
    g = rnd()
    be = rnd()
    xi = rnd()
    qs = random.sample(range(2, p), t)
    # fmt: off
    cols = [
        ('O1', 9, 0), ('d3', 8, 0), ('Ip1', 8, 0), ('Jp', 8, 0), ('O2', 8, 1), ('d1', 7, 1), ('d2', 7, 0), ('t0', 7, 0),
        ('t1', 7, 0), ('Ip2', 7, 0), ('I1', 7, 0), ('I2', 7, 0), ('J1', 7, 0), ('J2', 7, 0),
    ]
    # fmt: on
    off = {}
    o = 0
    for c, h, x in cols:
        off[c] = o
        o += 1 << h
    m = 12
    cs = [xi]
    for _ in range(m - 1):
        cs.append(mul(cs[-1], cs[-1]))
    S = eqt(cs[::-1])
    W = [(0, 0)] * (1 << m)
    gp = (1, 0)
    claims = []
    for c, h, x in cols:
        T = eqt(r[tot - h :])
        claims.append((c, T))
        if x:
            N = [(0, 0)] + T[:-1]
            N[-1] = add(N[-1], T[-1])
            claims.append((c, N))
    for c, T in claims:
        for i, v in enumerate(T):
            W[off[c] + i] = add(W[off[c] + i], mul(gp, v))
        gp = mul(gp, g)
    W = [add(a, mul(gp, b)) for a, b in zip(W, S)]
    Ws = [W]
    for i in range(K):
        a = rho[K - 1 - i]
        V = Ws[-1]
        Ws.append([add(mul(om(a), V[2 * j]), mul(a, V[2 * j + 1])) for j in range(len(V) // 2)])
    nb = o >> K
    er = eqt(rho)
    dim = 2 * nb + 2 * len(claims) + 2 + K * 6 + t * (1 << K)

    def L(c, x):
        v = np.zeros(dim, dtype=np.int64)
        idx = off[c] + x
        b = idx >> K
        j = idx & ((1 << K) - 1)
        v[2 * b : 2 * b + 2] = er[j]
        u = 2 * nb
        for cc, T in claims:
            if cc == c:
                v[u : u + 2] = T[x]
            u += 2
        v[u : u + 2] = S[idx]
        u += 2
        pre = (1, 0)
        for i in range(K):
            k = idx >> i
            bit = k & 1
            V = Ws[i]
            for X in range(3):
                Xe = (X, 0)
                w = add(mul(om(Xe), V[k & ~1]), mul(Xe, V[k | 1]))
                v[u : u + 2] = mul(pre, mul(Xe if bit else om(Xe), w))
                u += 2
            a = rho[K - 1 - i]
            pre = mul(pre, a if bit else om(a))
        for q in qs:
            v[u + j] = pow(q, b, p)
            u += 1 << K
        return v

    sel = {
        'Ip1': (0, 1, 't'),
        'Ip2': (0, 2, 't'),
        'Jp': (1, 1, 't'),
        'I1': (0, 1, 's'),
        'I2': (0, 2, 's'),
        'J1': (1, 1, 's'),
        'J2': (1, 2, 's'),
    }
    wt = {c: rnd() for c in sel}
    H = {c: h for c, h, x in cols}

    def Sg(c, x):
        v = np.zeros(n * 8, dtype=np.int64)
        if c not in sel:
            return v
        h = H[c]
        bits = [(x >> (h - 1 - i)) & 1 for i in range(h)]
        side, e, kind = sel[c]
        rr = r[tot - h :]
        zz = z[tot - h :]
        for i in range(h):
            for X in range(4):
                pt = rr[:i] + [(X, 0)] + [(b, 0) for b in bits[i + 1 :]]
                sp = pt[: h - K] if kind == 't' else pt[h - K - 1 :]
                s = mul(
                    mul(wt[c], eqp(zz[i + 1 :], bits[i + 1 :])), mul(pw(eqp(sp, [side] * len(sp)), e), eqp(pt, bits))
                )
                u = ((n - h + i) * 4 + X) * 2
                v[u : u + 2] = s
        return v

    def zero(c, x):
        h = H[c]
        if c == 'O2':
            return x >> K == (1 << (h - K)) - 1
        if c not in sel:
            return False
        side, e, kind = sel[c]
        if kind == 't':
            return x >> K == (side * ((1 << (h - K)) - 1))
        return x & ((2 << K) - 1) == side * ((2 << K) - 1)

    b3, b4 = pw(be, 3), pw(be, 4)
    det = (b3[0] * b4[1] - b3[1] * b4[0]) % p
    di = pow(det, p - 2, p)

    def tag(w):
        return ((-(w[0] * b4[1] - w[1] * b4[0]) * di) % p, (-(b3[0] * w[1] - b3[1] * w[0]) * di) % p)

    def mv(c, x):
        v = L(c, x)
        if c in ('d1', 'd2'):
            a, b = tag(pw(be, 1 if c == 'd1' else 2))
            v = (v + a * L('t0', x) + b * L('t1', x)) % p
        return v

    M = [
        (c, x)
        for c in ('O1', 'O2', 'Ip1', 'Ip2', 'Jp', 'I1', 'I2', 'J1', 'J2')
        if c != drop
        for x in range(1 << H[c])
        if not zero(c, x)
    ]
    dat = [(c, x) for c in ('d1', 'd2', 'd3') for x in range(1 << H[c]) if not (c == 'd1' and x >> K == 15)]
    LM = [L(c, x) for c, x in M]
    A = [mv(c, x) for c, x in dat if (x & 7) in Lam]
    Wt = [mv(c, x) for c, x in dat if (x & 7) not in Lam]
    a = rank(LM + A)
    b = rank(LM + A + Wt)
    c1 = rank(LM)
    c2 = rank([np.concatenate((l, Sg(c, x))) for l, (c, x) in zip(LM, M)])
    print(Lam, 'drop', drop, 'data leak', b - a, 'mask rank', c2 - c1, 'of', 2 * (2 + 7 * 3 - 2), flush=True)


for i, (lam, drop) in enumerate(
    (
        ({4, 5, 6, 7}, None),
        ({1, 2, 3, 6}, None),
        ({1, 3, 5, 7}, None),
        ({4, 5, 6, 7}, 'O1'),
        ({4, 5, 6, 7}, 'Ip2'),
        ({4, 5, 6, 7}, 'I2'),
    )
):
    if len(sys.argv) < 2 or sys.argv[1] == str(i):
        run(lam, drop, i + 1)
