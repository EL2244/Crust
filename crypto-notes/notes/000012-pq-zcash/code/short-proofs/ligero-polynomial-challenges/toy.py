# Toy end-to-end run of the protocol in compressed wire format. F=GF(2^8) inside K=GF(2^24). Not secure parameters.
import hashlib, random, copy

KAP, L, D = 24, 8, 3
POLY = (1 << 24) | 0x87  # checked irreducible below


def mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a >> KAP:
            a ^= POLY
    return r


def pw(a, n):
    r = 1
    while n:
        if n & 1:
            r = mul(r, a)
        a = mul(a, a)
        n >>= 1
    return r


inv = lambda a: pw(a, 2**KAP - 2)


def fr(a, i):
    for _ in range(i % KAP):
        a = mul(a, a)
    return a


assert (
    fr(fr(2, 23), 1) == 2 and mul(fr(2, 12) ^ 2, inv(fr(2, 12) ^ 2)) == 1 and mul(fr(2, 8) ^ 2, inv(fr(2, 8) ^ 2)) == 1
)


def xs(l):
    r = 0
    for a in l:
        r ^= a
    return r


tr = lambda a: xs(fr(a, i) for i in range(KAP))
g = next(
    pw(a, (2**24 - 1) // 255)
    for a in range(2, 99)
    if len({pw(pw(a, (2**24 - 1) // 255), i) for i in range(255)}) == 255
)
Fl = [0] + [pw(g, i) for i in range(255)]
Fs = set(Fl)
h, k, e, eta, r, q, nu = 7, 6, 3, 2, 3, 3, 6
n = 2**h
N = k + e - 1
J = k // D
W = r * k * L
dom = Fl[:n]
tower = [2, 2, 2, 3]
G = [0] + [2] * (nu + 1 + 1 + len(tower)) + [3]
zeta = [2, 3]
conj = [[fr(z, L * i) for i in range(D)] for z in zeta]
assert len(set(sum(conj, []))) == k
# dual basis theta of the polynomial basis
M = [[tr(mul(1 << a, 1 << b)) for b in range(KAP)] + [int(a == b) for b in range(KAP)] for a in range(KAP)]
for c in range(KAP):
    p = next(i for i in range(c, KAP) if M[i][c])
    M[c], M[p] = M[p], M[c]
    for i in range(KAP):
        if i != c and M[i][c]:
            M[i] = [x ^ y for x, y in zip(M[i], M[c])]
theta = [sum(M[a][KAP + b] << b for b in range(KAP)) for a in range(KAP)]


def pm(a, b):
    o = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            o[i + j] ^= mul(x, y)
    return o


def pa(a, b):
    if len(a) < len(b):
        a, b = b, a
    return [x ^ (b[i] if i < len(b) else 0) for i, x in enumerate(a)]


def ev(f, x):
    s = 0
    for a in reversed(f):
        s = mul(s, x) ^ a
    return s


def van(P):
    z = [1]
    for x in P:
        z = pm(z, [x, 1])
    return z


def quo(a, b):
    a = a[:]
    o = [0] * (len(a) - len(b) + 1)
    for i in range(len(o) - 1, -1, -1):
        c = o[i] = a[i + len(b) - 1]
        for j, x in enumerate(b):
            a[i + j] ^= mul(c, x)
    return o


def interp(P, V):
    z = van(P)
    o = [0] * len(P)
    for x, v in zip(P, V):
        t = quo(z, [x, 1])
        c = mul(v, inv(ev(t, x)))
        o = pa(o, [mul(c, a) for a in t])
    return o


cv = lambda vals: [fr(v, L * i) for v in vals for i in range(D)]
lift = lambda vals: interp(sum(conj, []), cv(vals))
H = lambda *a: hashlib.sha256(repr(a).encode()).digest()


def exp(hh, nb):
    return b''.join(H('exp', hh, i) for i in range(nb // 32 + 1))[:nb]


eK = lambda hh, m: [int.from_bytes(exp(hh, 3 * m)[3 * i : 3 * i + 3], 'big') for i in range(m)]


def eC(hh):
    b = exp(hh, eta * r * e)
    return [[[Fl[b[(l * r + i) * e + t]] for t in range(e)] for i in range(r)] for l in range(eta)]


eQ = lambda hh: [x % n for x in exp(hh, q)]
ok = lambda i, hh: int.from_bytes(hh, 'big') >> (256 - G[i]) == 0 and (i < len(G) - 1 or len(set(eQ(hh))) == q)


def eq(t):
    T = [1]
    for x in t:
        T = [mul(a, y) for a in T for y in (1 ^ x, x)]
    return T


def descent(phi, bs):  # closed form: psi'_slot = sum_b theta_b Lam(phi_b)
    B = {i: 1 for i in range(KAP)}
    d = 1
    co = {i: [(i, 1)] for i in range(KAP)}
    for a, be in zip(tower, bs):
        co = {
            i: [(o, mul(be[j], fr(c, -j * d))) for j in range(a) for o, c in co[i + j * d]]
            for i in range(0, KAP, d * a)
        }
        d *= a
    Lam = lambda x: xs(mul(c, fr(x, -o)) for o, c in co[0])
    return [xs(mul(theta[b], Lam(phi[s * KAP + b])) for b in range(KAP)) for s in range(r * J)]


def func(idx, off, rho, be):
    E = eq(rho)
    phi = [0] * W
    c = 0
    for Mx, o, b in zip(idx, off, be):
        for row, ob, t in zip(Mx, o, E):
            t = mul(t, b)
            for i in row:
                phi[i] ^= t
            if ob:
                c ^= t
    return phi, c


def claim(idx, off, ms, tau, rho, be, bs):  # the value y of the final claim, as the verifier computes it
    Tc = 0
    d = 1
    for i in range(nu):
        q1, q2 = ms[i]
        Tc = ev([Tc ^ mul(tau[i], q1 ^ q2), q1, q2], rho[i])
    ya, yb = ms[nu]
    y = mul(be[0], ya) ^ mul(be[1], yb) ^ mul(be[2], mul(ya, yb) ^ Tc) ^ func(idx, off, rho, be)[1]
    for ti, a in enumerate(tower):
        m = ms[nu + 1 + ti]
        y0 = y ^ xs(fr(m[j - 1], j * d) for j in range(1, a))
        y = xs(mul(x, z) for x, z in zip(bs[ti], [y0] + m))
        d *= a
    return y


def well_formed(P):  # every part has its fixed length, and symbols lie in F
    small = lambda rows, m, l: len(rows) == m and all(len(x) == l and set(x) <= Fs for x in rows)
    return (
        small(P['cols'], q, r)
        and small(P['z1'], eta, N - q)
        and small([P['z2q']], 1, k - 1 - q)
        and len(P['z2v']) == J - 1
        and len(P['non']) == len(G)
        and [len(m) for m in P['ms']] == [2] * (nu + 1) + [a - 1 for a in tower[:-1]] + [tower[-1]]
    )


# long: add a multiple of the domain's vanishing polynomial to z', so that its sum is the claimed one
def prove(idx, off, w, long=False):
    s = [sum(w[t * KAP + b] << b for b in range(KAP)) for t in range(r * J)]
    f = [lift(s[i * J : i * J + J]) for i in range(r)]
    assert all(a in Fs for p in f for a in p)
    v = [[ev(p, x) for p in f] for x in dom]
    T = [[H('leaf', c) for c in v]]
    for d in range(h):
        T.append([H('node', d, T[-1][2 * i], T[-1][2 * i + 1]) for i in range(len(T[-1]) // 2)])
    st = dict(h=H('init', idx, off), i=0)
    non = []

    def rd(m):
        c = 0
        while not ok(st['i'], H('chain', st['i'], st['h'], m, c)):
            c += 1
        st['h'] = H('chain', st['i'], st['h'], m, c)
        st['i'] += 1
        non.append(c)
        return st['h']

    c = eC(rd(T[-1][0]))
    z1 = []
    for l in range(eta):
        z = [0]
        for i in range(r):
            z = pa(z, pm(c[l][i], f[i]))
        z1.append(z)
    t = eK(rd(z1), nu + r)
    tau, u = t[:nu], t[nu:]
    U = [[xs(w[i] for i in row) ^ ob for row, ob in zip(Mx, o)] for Mx, o in zip(idx, off)]
    ms = []
    rho = []
    for i in range(nu):
        E = eq(tau[i + 1 :])
        m = len(E)
        A, B, C = U
        q1 = q2 = 0
        for b in range(m):
            da, db, dc = A[b] ^ A[m + b], B[b] ^ B[m + b], C[b] ^ C[m + b]
            q1 ^= mul(E[b], mul(A[b], db) ^ mul(da, B[b]) ^ dc)
            q2 ^= mul(E[b], mul(da, db))
        ms.append([q1, q2])
        x = eK(rd(ms[-1]), 1)[0]
        rho.append(x)
        U = [[X[b] ^ mul(x, X[b] ^ X[m + b]) for b in range(m)] for X in U]
    ms.append([U[0][0], U[1][0]])
    be = eK(rd(ms[-1]), 3)
    phi, _ = func(idx, off, rho, be)
    ps = {i: [xs(mul(phi[t * KAP + b], fr(theta[b], i)) for b in range(KAP)) for t in range(r * J)] for i in range(KAP)}
    d = 1
    bs = []
    for ti, a in enumerate(tower):
        m = [
            xs(mul(fr(ps[i + j * d][t], -j * d), fr(s[t], i)) for i in range(0, KAP, d * a) for t in range(r * J))
            for j in range(1, a)
        ]
        last = ti == len(tower) - 1
        if last:
            m.append(xs(mul(u[t // J], s[t]) for t in range(r * J)))
        ms.append(m)
        b = eK(rd(m), a + last)
        bs.append(b)
        ps = {
            i: [xs(mul(b[j], fr(ps[i + j * d][t], -j * d)) for j in range(a)) for t in range(r * J)]
            for i in range(0, KAP, d * a)
        }
        d *= a
    assert ps[0] == descent(phi, bs)
    psi = [ps[0][t] ^ mul(bs[-1][-1], u[t // J]) for t in range(r * J)]
    z2 = [0]
    for i in range(r):
        z2 = pa(z2, pm(lift(psi[i * J : i * J + J]), f[i]))
    if long:
        y = claim(idx, off, ms, tau, rho, be, bs) ^ xs(ev(z2, z) for z in zeta)
        Zd = van(dom)
        z2 = pa(z2, pm(Zd, lift([mul(y, inv(ev(Zd, zeta[0])))] + [0] * (J - 1))))
    hl = rd(z2)
    Q = eQ(hl)
    X = [dom[p] for p in Q]
    sib = []
    cur = set(Q)
    for d in range(h):
        sib += [T[d][p ^ 1] for p in sorted(cur) if p ^ 1 not in cur]
        cur = {p >> 1 for p in cur}
    return dict(
        hl=hl,
        cols=[v[p] for p in Q],
        sib=sib,
        z1=[quo(z, van(X)) for z in z1],
        ms=ms,
        z2v=[ev(z2, z) for z in zeta[1:]],
        z2q=quo(z2, van(X + sum(conj, []))),
        non=non,
    )


def verify(idx, off, P, lengths=True):
    if lengths and not well_formed(P):
        return 0
    Q = eQ(P['hl'])
    if len(set(Q)) < q:
        return 0
    X = [dom[p] for p in Q]
    cur = {p: H('leaf', c) for p, c in zip(Q, P['cols'])}
    sib = list(P['sib'])
    for d in range(h):
        for p in sorted(cur):
            if p ^ 1 not in cur:
                if not sib:
                    return 0
                cur[p ^ 1] = sib.pop(0)
        cur = {p >> 1: H('node', d, cur[p & ~1], cur[p | 1]) for p in cur}
    if sib:
        return 0
    st = dict(h=H('init', idx, off), i=0, ok=1)

    def rd(m):
        st['h'] = H('chain', st['i'], st['h'], m, P['non'][st['i']])
        st['ok'] &= ok(st['i'], st['h'])
        st['i'] += 1
        return st['h']

    c = eC(rd(cur[0]))
    ip = lambda ps: [xs(mul(ev(p, x), y) for p, y in zip(ps, col)) for x, col in zip(X, P['cols'])]
    z1 = [pa(pm(P['z1'][l], van(X)), interp(X, ip(c[l]))) for l in range(eta)]
    t = eK(rd(z1), nu + r)
    tau, u = t[:nu], t[nu:]
    ms = P['ms']
    rho = [eK(rd(ms[i]), 1)[0] for i in range(nu)]
    be = eK(rd(ms[nu]), 3)
    phi, _ = func(idx, off, rho, be)
    bs = [eK(rd(ms[nu + 1 + ti]), a + (ti == len(tower) - 1)) for ti, a in enumerate(tower)]
    y = claim(idx, off, ms, tau, rho, be, bs)
    psi = [x ^ mul(bs[-1][-1], u[t // J]) for t, x in enumerate(descent(phi, bs))]
    pts = X + sum(conj, [])
    z2 = pa(
        pm(P['z2q'], van(pts)),
        interp(pts, ip([lift(psi[i * J : i * J + J]) for i in range(r)]) + cv([y ^ xs(P['z2v'])] + P['z2v'])),
    )
    return int(rd(z2) == P['hl'] and st['ok'])


random.seed(5)
good = bad = tam = nt = 0
for it in range(12):
    idx = [[random.sample(range(W), 5) for _ in range(2**nu)] for _ in range(3)]
    w = [random.getrandbits(1) for _ in range(W)]
    oa, ob = [[random.getrandbits(1) for _ in range(2**nu)] for _ in range(2)]
    lin = lambda Mx: [xs(w[i] for i in row) for row in Mx]
    oc = [((a ^ x) & (b ^ y)) ^ c for a, x, b, y, c in zip(lin(idx[0]), oa, lin(idx[1]), ob, lin(idx[2]))]
    off = [oa, ob, oc]
    P = prove(idx, off, w)
    good += verify(idx, off, P)
    o2 = copy.deepcopy(off)
    o2[2][random.randrange(2**nu)] ^= 1
    bad += verify(idx, o2, prove(idx, o2, w)) + verify(idx, o2, P)
    if it < 2:
        for key in P:
            items = (
                [()]
                if key == 'hl'
                else (
                    [(i, j) for i, x in enumerate(P[key]) for j in range(len(x))]
                    if key in ('cols', 'z1', 'ms')
                    else [(i,) for i in range(len(P[key]))]
                )
            )
            for t in items:
                R = copy.deepcopy(P)
                fl = lambda x: bytes([x[0] ^ 1]) + x[1:] if isinstance(x, bytes) else x ^ 1
                if not t:
                    R[key] = fl(R[key])
                elif len(t) == 1:
                    R[key][t[0]] = fl(R[key][t[0]])
                else:
                    R[key][t[0]][t[1]] = fl(R[key][t[0]][t[1]])
                tam += verify(idx, off, R)
                nt += 1
print(
    "honest accepted",
    good,
    "of 12; one violated constraint accepted",
    bad,
    "of 24; single-field tampering accepted",
    tam,
    "of",
    nt,
)
with_check = without = 0
for it in range(6):  # constraint 0 reads 0*0=1, so no witness exists
    idx = [[[]] + [random.sample(range(W), 5) for _ in range(2**nu - 1)] for _ in range(3)]
    off = [[0] * 2**nu, [0] * 2**nu, [1] + [0] * (2**nu - 1)]
    P = prove(idx, off, [random.getrandbits(1) for _ in range(W)], True)
    with_check += verify(idx, off, P)
    without += verify(idx, off, P, False)
print(
    "unsatisfiable statements with a long z' accepted",
    with_check,
    "of 6, and",
    without,
    "of 6 if lengths are not checked",
)
