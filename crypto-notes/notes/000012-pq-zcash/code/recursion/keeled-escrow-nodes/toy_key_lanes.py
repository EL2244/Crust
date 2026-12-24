# toy wallet proof with share rows and key lanes over K=GF(2^6)<F=GF(2^12): honest runs, simulation and forgeries,
# checked at every point
import random

random.seed(1)
N = 4095
ex = [0] * (2 * N)
lg = [0] * 4096
x = 1
for i in range(N):
    ex[i] = ex[i + N] = x
    lg[x] = i
    x <<= 1
    if x & 4096:
        x ^= 0x1053
mul = lambda a, b: ex[lg[a] + lg[b]] if a and b else 0
inv = lambda a: ex[N - lg[a]]


def pw(a, e):
    return 1 if e == 0 else (ex[lg[a] * e % N] if a else 0)


s, c, m, k0, P, t = 6, 2, 4, 7, 6, 2
k = k0 + t
f = 12
be = [ex[65 * u] for u in range(s)]


def pk(b):
    r = 0
    for u in range(s):
        r ^= be[u] * b[u]
    return r


un = {pk([(v >> u) & 1 for u in range(s)]): [(v >> u) & 1 for u in range(s)] for v in range(64)}
Ks = sorted(un)
assert len(Ks) == 64
H = Ks[:m]
Fo = [a for a in range(4096) if a not in un]


def pm(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            r[i + j] ^= mul(u, v)
    return r


def pa(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) ^ (b[i] if i < len(b) else 0) for i in range(n)]


def ev(a, x):
    r = 0
    for u in reversed(a):
        r = mul(r, x) ^ u
    return r


Z = [1]
for h in H:
    Z = pm(Z, [h, 1])


def dv(a, b):
    a = a[:]
    q = [0] * (len(a) - len(b) + 1)
    for i in reversed(range(len(q))):
        q[i] = a[i + len(b) - 1]
        for j, v in enumerate(b):
            a[i + j] ^= mul(q[i], v)
    return q


Lag = []
for h in H:
    q = dv(Z, [h, 1])
    iv = inv(ev(q, h))
    Lag.append([mul(u, iv) for u in q])
basis = Lag + [pm(Z, [0] * i + [be[u]]) for i in range(c) for u in range(s)]

# lanes 0,1 relation, 2 key expansion, 3 (l*) the simulator's branch, a preimage of crs. symbols: 0 in, 1 out, 2 branch
# bit, 3 plaintext, 4 copy of the lead coefficient, 5 key, 6 zero.
# share rows F_0..F_tau (coefficient 0 data, tails 1..t); V is disclosed
tau = 2
D = k + P
nq = m + 2 * c - 1
F0 = m + f + nq


def Phi(p, W, M, A, zero, sc, CT):
    o = W[2][0]
    r = M(CT, o) if p == 3 else zero
    for u in range(s):
        if p == 1:
            g = A(M(A(W[0][u], W[3][(u + 1) % s]), A(W[3][u], o)), W[1][u])
        elif p == 2 and u:
            g = W[2][u]
        elif p == 3:
            g = A(W[3][u], A(W[5][u], M(A(W[5][(u + 1) % s], o), W[5][(u + 2) % s])))
        elif p == 5:
            g = A(W[5][u], M(o, W[4][u]))
        else:
            continue
        r = A(r, sc(be[u], g))
    return r


rk = lambda: random.choice(Ks)


def ctp(v):
    a = [0] * m
    for l in range(m):
        a = pa(a, [mul(v[l], z) for z in Lag[l]])
    return a


def Qs(rows, v):
    W = [[None] * s for _ in range(k0)]
    for p in range(k0):
        for u in range(s):
            a = [0] * (m + c)
            for i, b in enumerate(basis):
                if un[rows[i][p]][u]:
                    a = pa(a, b)
            W[p][u] = a
    out = [
        dv(pa(Phi(p, W, pm, pa, [0], lambda a, g: [mul(a, v) for v in g], ctp(v)), [0] * (2 * m + 2 * c - 1)), Z)
        for p in range(k0)
    ]
    return [[out[p][i] for p in range(k0)] for i in range(nq)]


def commit(w, fc, v):
    rows = [r[:] for r in w] + [[rk() for _ in range(k0)] for _ in range(f)]
    rows += Qs(rows, v)
    rows = [r + [rk() for _ in range(t)] for r in rows] + [[a] + [rk() for _ in range(t)] for a in fc]
    M = [random.randrange(4096) for _ in range(D)]
    M[P - 1] = 0
    return rows, M


def mus(th, n, G):
    mu = [[0] * P for _ in range(n)]
    for j, g in enumerate(G):
        for l, p, a in g:
            mu[l][P - 1 - p] ^= mul(a, pw(th, j + 1))
    return mu


def resp(X, v, rows, M, r, th, ga, J):
    lam = [ev(b, r) for b in basis]
    wh = [[0] * s for _ in range(k)]
    for p in range(k):
        for i in range(m + f):
            for u in range(s):
                if un[rows[i][p]][u]:
                    wh[p][u] ^= lam[i]
    qt = [ev([rows[m + f + i][p] for i in range(nq)], r) for p in range(k0, k)]
    mu = mus(th, len(rows), glue(X[0], X[1], v, X[2]))
    g = [mul(pw(ga, len(rows) + 1), a) for a in M]
    for i, u in enumerate(rows):
        g = pa(g, pm(mu[i] + [pw(ga, i + 1)], u))
    return wh, qt, g, list(v), [[ev([rows[F0 + i][p] for i in range(tau + 1)], cj) for p in range(t + 1)] for cj in J]


def chk(X, msg, r, th, ga, J, x, col, mx, vx):
    wh, qt, g, v, Zs = msg
    lam = [ev(b, r) for b in basis]
    if [len(a) for a in msg] != [k, t, D, m, len(J)] or any(len(z) != t + 1 for z in Zs):
        return False
    ok = g[P - 1] == th
    for a in range(f):
        R = 0
        for i in range(m + f):
            if lam[i] >> a & 1:
                R ^= col[i]
        ok &= ev([pk([(wh[p][u] >> a) & 1 for u in range(s)]) for p in range(k)], x) == R
    zi = inv(ev(Z, r))
    q = [mul(zi, Phi(p, wh, mul, lambda a, b: a ^ b, 0, mul, ev(ctp(v), r))) for p in range(k0)] + qt
    ok &= ev(q, x) == ev(col[m + f : F0], r)
    mu = mus(th, len(col), glue(X[0], X[1], v, X[2]))
    R = mul(pw(ga, len(col) + 1), mx)
    for i, u in enumerate(col):
        R ^= mul(ev(mu[i] + [pw(ga, i + 1)], x), u)
    ok &= ev(g, x) == R
    ok &= ev(v, x) == vx
    ok &= all(ev(z, x) == ev(col[F0:], cj) for z, cj in zip(Zs, J))
    return ok


ch = lambda: (random.choice(Fo), random.randrange(1, 4096), random.randrange(1, 4096), random.sample(Ks, tau))
pts = Ks[1:22]


def agree(X, msg, rows, M, V, C):
    return sum(chk(X, msg, *C, x, [ev(u, x) for u in rows], ev(M, x), ev(V, x)) for x in pts)


def pad(fc, o):
    ky = [o & b for b in un[fc]]
    return ky, pk([ky[u] ^ ((ky[(u + 1) % s] ^ o) & ky[(u + 2) % s]) for u in range(s)])


def lane(i, o, fc, a):
    I, A_ = un[i], un[a]
    return [i, pk([(I[u] ^ A_[(u + 1) % s]) & (A_[u] ^ o) for u in range(s)]), o, a, fc, pk(pad(fc, o)[0]), 0]


def glue(x0, x1, v, crs):  # list of [(row,p,coef)]; only the first is inhomogeneous (=1)
    g = [
        [(0, 2, 1), (3, 2, 1)],
        [(0, 2, 1), (1, 2, 1)],
        [(0, 2, 1), (2, 2, 1)],
        [(0, 0, 1), (0, 2, x0)],
        [(1, 1, 1), (0, 2, x1)],
        [(0, 1, 1), (1, 0, 1)],
    ] + [[(l, 4, 1), (F0 + tau, 0, 1)] for l in range(2)]
    # the pads of lanes 3 and 2 are tied to crs and to the key
    return g + [[(3, 3, 1), (3, 2, crs)], [(2, 3, 1), (0, 5, 1)]]


im = {pad(a, 1)[1]: a for a in Ks}
out = [a for a in Ks if a not in im]
n = len(pts)
R = {}


def go(nm, X, v, w, fc):
    rows, M = commit(w, fc, v)
    C = ch()
    msg = resp(X, v, rows, M, *C)
    for nm, msg in [(nm, msg)] + [('shares left out', msg[:4] + ([],))] * (nm == 'honest'):
        a, b = R.get(nm, (0, 0))
        R[nm] = (a + (agree(X, msg, rows, M, v, C) == n), b + 1)


for _ in range(12):
    K00 = rk()
    kx = pad(K00, 1)[1]
    fc = [rk(), rk(), kx]
    a = lane(rk(), 1, kx, rk())
    b = lane(a[1], 1, kx, rk())
    vm = [q[3] ^ pad(kx, 1)[1] for q in (a, b)]
    z = lane(0, 0, 0, 0)
    zz = lane(0, 0, kx, 0)
    cg = random.choice(out)
    cs = random.choice(list(im))
    fx = (rk(), rk())
    fv = [rk(), rk()]
    s_ = rk()
    go('honest', (a[0], b[1], cg), vm + [0, 0], [a, b, lane(0, 1, K00, kx), z], fc)
    go('simulated', fx + (cs,), fv + [0, 0], [zz, zz, z, lane(0, 1, im[cs], cs)], fc)
    go('forge v[l*]=0', fx + (cg,), fv + [0, 0], [zz, zz, z, lane(0, 1, s_, cg)], fc)
    go('forge v[l*] unpinned', fx + (cg,), fv + [0, cg ^ pad(s_, 1)[1]], [zz, zz, z, lane(0, 1, s_, cg)], fc)
    bad = kx ^ 1
    f2 = fc[:2] + [bad]
    a2 = lane(a[0], 1, bad, a[3])
    b2 = lane(b[0], 1, bad, b[3])
    v2 = [q[3] ^ pad(bad, 1)[1] for q in (a, b)]
    go('wrong key, v[key]=0', (a[0], b[1], cg), v2 + [0, 0], [a2, b2, lane(0, 1, K00, bad), z], f2)
    go('wrong key, v[key] unpinned', (a[0], b[1], cg), v2 + [1, 0], [a2, b2, lane(0, 1, K00, bad), z], f2)
for nm in R:
    print(nm, '| accepted', R[nm][0], 'of', R[nm][1])
print('image size of the pad map', len(im))
