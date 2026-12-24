# The masked block proof at scale F=2^4 < K=2^16, two clients; exact F2 linear algebra on the view. Arguments: SEED
# [MUTANT].
import numpy as np, random, sys
from gf import *

rnd = random.Random(int(sys.argv[1]))
mut = sys.argv[2] if len(sys.argv) > 2 else ''
# rows, places; low, data, pad, ring places
NR, k, T, NPIN = 8, 104, 3, 2
Mc = range(0, 16)
DC = 16
A0 = 48
NA = 48
R0 = 96
CP = 16
NS = 32
PTS = FEL
VINV = {n: matinv([[pw1(PTS[i], j) for j in range(n)] for i in range(n)]) for n in (3, 4)}
coef = lambda v: matvec(VINV[len(v)], np.array(v))
f1 = lambda t, z: t[0::2] ^ mul(t[0::2] ^ t[1::2], z)
dot = lambda a, b: int(xall(mul(a, b)))
# words of a client (place 16+16j+i//2, rows 4(i&1)..): 0,1 items; 2 bits; 3,4 a constraint x*x; 5 = ra*rb; 6-14 three
# pairs with products; 15-23 singles; 24,25 ra, rb; place 15 = a 'call': rows 0,1,2 hold A, B, A and B
SL = [(('b', 0), 0, None), (('b', 1), 1, None), (3, 3, 4), (6, 7, 8), (9, 10, 11), (24, 25, 5), (12, 13, 14)]
SL = [(SL[i] if i < 7 else (None,) * 3) + (6 + i if i < 18 else None,) for i in range(NS)]
P0 = 5


def put(f, j, i, x):
    f[4 * (i & 1) : 4 * (i & 1) + 4, DC + CP * j + i // 2] = kcoord(x)


def build(wit, pads):
    f = np.zeros((NR, k), int)
    for j, (s0, s1, b, x, A, B) in enumerate(wit):
        q = list(pads)
        for i in (0, 3, 6):
            q[i + 2] = mul1(q[i], q[i + 1])
        for i, v in enumerate([s0, s1, b, x, mul1(x, x), mul1(q[18], q[19])] + q):
            put(f, j, i, v)
        f[:3, DC + CP * j + 15] = [A, B, A & B]
    return f


def form(z):  # coefficient table over (place, row, bit)
    t = np.zeros((CP, 8, 4), int)
    if z is None:
        return t
    if isinstance(z, tuple):
        t[1, 0, z[1]] = 1
        return t
    t[z // 2, 4 * (z & 1) : 4 * (z & 1) + 4, :] = mul(XB[:, None], np.array(FB)[None, :])
    return t


FM = np.array([[form(s[j]) for s in SL] for j in range(4)])  # sel, slot, c, row, bit


def coins():
    o = lambda n: [rnd.getrandbits(16) for _ in range(n)]
    e = [o(11) for _ in range(NPIN)]
    for p in range(NPIN):
        e[p][6] = FEL[p]
    return dict(
        eta=e,
        gam=o(1)[0],
        c=o(3),
        nu=o(5),
        lc=o(3),
        lx=o(3),
        al=o(1)[0],
        mu=o(1)[0],
        r0=o(1)[0],
        be=o(1)[0],
        rp=o(1)[0],
        rho=o(5),
        sig=o(2),
        rc=o(4),
        xi=o(5),
        n=o(1)[0],
        sg=o(4),
        z=o(3),
        b2=o(1)[0],
        zz=o(1)[0],
        x=rnd.sample(PTS, T),
    )


class V:  # value = public + sum coef pad
    def __init__(s, p=0, d=None):
        s.p = p
        s.d = dict(d or {})

    def ad(s, c, m):
        s.p ^= mul1(c, m.p)
        for i, x in m.d.items():
            s.d[i] = s.d.get(i, 0) ^ mul1(c, x)
        return s

    def sc(s, c):
        return V().ad(c, s)


def run(f, P, lst, cs, star=False, tests=False):
    S = SYM[f]
    bits = f[:, DC:A0].T.reshape(2, CP, 8, 1) >> np.arange(4) & 1
    val = np.array([xsum((FM * bits[j]).reshape(4, NS, -1), 2) for j in range(2)])
    lv = val[0, 3]
    out = []
    w1 = [0] * 18
    n2 = [0]
    PT = []
    for e in cs['eta']:
        q = eq(e[3:10])[:k]
        r = xsum(mul(S, q[None, :]), 1)
        pp = dot(P, q)
        PT.append([r ^ mul(r ^ pp, e[10]), pp, r])
        out.append(dot(PT[-1][0], eq(e[:3])))
        out += list(r) + [pp]

    def s1(t, i):
        x = int(t) ^ int(lv[i])
        w1[i] = x
        return V(x, {i: 1})

    def s2(t):
        i = n2[0]
        n2[0] += 1
        if mut == 'reuse' and i == 9:
            i = 8
        x = int(t) ^ int(P[A0 + i])
        out.append(x)
        return V(x, {100 + i: 1})

    def prod(v, a, b, j):
        a = s1(a, 3 * j)
        b = s1(b, 3 * j + 1)
        v.ad(a.p, b)
        v.ad(b.p, V(0, {3 * j: 1}))
        v.ad(1, V(0, {3 * j + 2: 1}))
        return a, b

    # one layer on the call; index = client + 2 bit
    t = bits[:, 15, :3, :].transpose(2, 0, 1).reshape(8, 3)
    v = V()
    res = []
    for i, (c, z) in enumerate(zip(cs['lc'], cs['lx'])):
        h = coef([dot(eq(cs['lc'][i + 1 :]), mul(u[:, 0], u[:, 1]) ^ u[:, 2]) for u in (f1(t, y) for y in PTS[:3])])
        v.ad(c ^ z, s1(h[1], 11 + 2 * i))
        v.ad(c ^ mul1(z, z), s1(h[2], 12 + 2 * i))
        t = f1(t, z)
    a, b = prod(v, t[0, 0], t[0, 1], 2)
    c = s1(t[0, 2], 17)
    v.ad(1, c)
    res.append(v)
    al = cs['al']
    kept = c.sc(1).ad(al, a).ad(mul1(al, al), b)
    tk = int(t[0, 2]) ^ mul1(al, t[0, 0]) ^ mul1(mul1(al, al), t[0, 1])
    U2 = np.zeros((8, 4), int)
    U2[:3] = mul(np.array([al, mul1(al, al), 1])[:, None], eq(cs['lx'][1:])[None, :])
    W2 = f1(bits[:, 15], cs['lx'][0])[0]
    g = cs['gam']
    L = np.array([[g ^ mul1(val[j, 0, i], val[j, 1, i]) for i in range(2)] for j in range(2)])
    v = V(pw1(g, 4 - len(lst)))
    for l in lst:
        v.p = mul1(v.p, g ^ l)
    c0, x, c1 = cs['c']
    a, b = prod(v, mul1(*L[0]), mul1(*L[1]), 0)
    res.append(v)
    v = a.sc(c0 ^ 1).ad(c0, b)
    h = coef([mul1(*f1(L, z)[0]) for z in PTS[:3]])
    v.ad(c0 ^ x, s1(h[1], 9))
    v.ad(c0 ^ mul1(x, x), s1(h[2], 10))
    a, b = prod(v, *f1(L, x)[0], 1)
    res.append(v)
    v = a.sc(c1 ^ 1).ad(c1, b)
    v.p ^= g
    k2 = s2(tk)
    res.append(kept.ad(1, k2))
    res.append(v)
    m = V()
    be = 1
    for r in res:
        be = mul1(be, cs['be'])
        m.ad(be, r)
    kap = np.array([m.d.get(i, 0) for i in range(NS)])
    v = V(m.p, {i: c for i, c in m.d.items() if i > 99})
    om = eq(cs['nu']).copy()
    om[:2] = 0
    om[7:] = 0
    sp = np.zeros(NS, int)
    sp[:2] = mul(eq([c1]), be)

    def cub(v, h, z):
        a, b, d = s2(h[0]), s2(h[2]), s2(h[3])
        return v.sc(z).ad(1, a).ad(z ^ mul1(z, z), b).ad(z ^ pw1(z, 3), d)

    def quad(v, U, W, z, snd):
        h = coef([dot(f1(U, t), f1(W, t)) for t in PTS[:3]])
        a, b = snd(h[0]), snd(h[2])
        return v.sc(z).ad(1, a).ad(z ^ mul1(z, z), b), f1(U, z), f1(W, z)

    ev = lambda o, kp, t: dot(o, mul(t[0], t[1]) ^ t[2]) ^ dot(kp, t[3])
    wt = lambda z: (mul(om, 1 ^ cs['r0'] ^ z) ^ mul(sp, 1 ^ x ^ z), mul(kap, 1 ^ cs['r0'] ^ z))
    v = cub(v, coef([ev(*wt(z), f1(val, z)[0]) for z in PTS[:4]]), cs['rp'])
    o, kp = wt(cs['rp'])
    t = f1(val, cs['rp'])[0].T
    for z in cs['rho']:
        v = cub(v, coef([ev(f1(o, y), f1(kp, y), f1(t, y).T) for y in PTS[:4]]), z)
        o, kp, t = f1(o, z), f1(kp, z), f1(t, z)
    a, b, c, d = map(int, t[0])
    ab = [a, b]
    c, d = s2(c), s2(d)
    v.p ^= mul1(int(o[0]), mul1(a, b))
    v.ad(int(o[0]), c).ad(int(kp[0]), d)
    res = [v]
    e = eq(cs['sig'])
    v = V(mul1(e[0], a) ^ mul1(e[1], b)).ad(int(e[2]), c).ad(int(e[3]), d)
    U = xsum(mul(FM, mul(e[:, None], eq(cs['rho'])[None, :])[:, :, None, None, None]).reshape(4 * NS, CP, 32), 0)
    W = f1(bits, cs['rp'])[0].reshape(CP, 32)
    z0 = cs['rc']
    v, U, W = quad(v, U, W, z0[0], s2)  # padded rounds on places
    for z in z0[1:]:
        v, U, W = quad(v, U, W, z, s2)
    U, W = np.stack([U[0], mul(U2.ravel(), cs['mu'])], 1), np.stack([W[0], W2.ravel()], 1)
    v.ad(cs['mu'], k2)
    for z in cs['xi']:
        v, U, W = quad(v, U, W, z, s2)
    er = eq(cs['xi'][2:])
    X = np.zeros((NR, k), int)
    X[:, DC:A0] = mul(er[:, None], eq(z0 + [cs['rp']])[None, :])
    n2_ = mul1(cs['n'], cs['n'])
    X[:, [DC + 15, DC + 31]] ^= mul(mul(er[:, None], eq(cs['lx'][:1])[None, :]), n2_)
    X1 = mul(mul(er[:, None], eq(z0[:3])[None, :]), z0[3])
    el = eq(cs['xi'][:2])
    pl = lambda Xw, ff: [int(xall(Xw * (ff >> l & 1))) for l in range(4)]
    a0 = s2(W[0, 0])
    a2 = s2(W[0, 1])
    a1 = s2(dot(el, np.array(pl(X1, f[:, R0:]))))
    v.ad(int(U[0, 0]), a0).ad(int(U[0, 1]), a2)
    res.append(v)
    X[:, R0:] = mul(X1, cs['n'])
    Sv = np.array(pl(X, f))
    v = V(dot(el, Sv)).ad(1, a0).ad(cs['n'], a1).ad(n2_, a2)
    res.append(v)
    out += list(Sv)
    A = xsum(np.stack([mul(fr(X, j), cs['sg'][j]) for j in range(4)]), 0)
    v = V(int(xall([mul1(cs['sg'][j], dot(np.array(FB), fr(Sv, j))) for j in range(4)])))
    D1 = S
    for i, z in enumerate(cs['z']):
        v, A, D1 = quad(v, A, D1, z, s2)
        for e, p in zip(cs['eta'], PT):
            out.append(dot(p[0][0::2] ^ p[0][1::2], eq(e[i + 1 : 3])))
            p[0] = f1(p[0], z)
            p[2] = f1(p[2], z)
    be = 1
    for r in res:
        be = mul1(be, cs['b2'])
        v.ad(be, r)
    A, D1 = A[0], D1[0]
    K2 = np.zeros(k, int)
    for i, c in v.d.items():
        K2[A0 + i - 100] ^= c
    z = cs['zz']
    D2 = D1 ^ mul(D1 ^ P, z)
    A2 = A ^ mul(A ^ K2, z)
    cc0 = dot(A, D1)
    cc2 = dot(A ^ K2, D1 ^ P)
    ok = v.p == cc0 ^ dot(K2, P)
    if star:
        cc2 = mul1(dot(A2, D2) ^ cc0 ^ mul1(z, v.p), inv1(z ^ mul1(z, z)))
    out += [cc0, cc2] + [int(p[2][0]) ^ p[1] for p in PT] + list(D2)
    for xx in cs['x']:
        pw = np.array([pw1(xx, c) for c in range(k)])
        out += list(xsum(mul(S, pw[None, :]), 1)) + [dot(P, pw)]
    if not tests:
        return w1 + ab + out, w1, ab, ok, (), n2[0]
    ez = eq(cs['z'])
    t2 = rank2([int(X[r, c]) << 16 | mul1(int(A[c]), int(ez[r])) for r in range(8) for c in range(R0, k)]) == 32
    t3 = rank2([mul1(int(a), b) for a in ez for b in FB]) == 16
    t4 = (
        rank2(
            [
                pack([mul1(b, pw1(xx, c)) for xx in cs['x']] + [mul1(b, int(eq(e[3:10])[c])) for e in cs['eta']])
                for c in Mc
                for b in FB
            ]
        )
        == 4 * T + 16 * NPIN
    )
    return w1 + ab + out, w1, ab, ok, (eq(cs['rho'])[P0] != 0, t2, t3, t4, z > 1), n2[0]


def space(wit, lst, cs, t1, t2, star=False):
    Z = np.zeros(k, int)
    w = run(build(wit, [0] * 20), Z, lst, cs)[1]
    pads = [a ^ b for a, b in zip(w, t1)] + [0, 0]
    if mut == 'pad1':
        pads[13] = 0
    if mut == 'pair':
        pads[6] = 0
    ab = run(build(wit, pads), Z, lst, cs)[2]
    if mut != 'rab':
        pads[18:] = [mul1(a ^ b, inv1(int(eq(cs['rho'])[P0]))) for a, b in zip(ab, t2)]
    f = build(wit, pads)
    v, _, _, ok, _, n2 = run(f, Z, lst, cs, star)
    b0 = pack(v)
    M = []
    rows = []
    for c in range(k):
        kind = 'M' if c < DC else 'D' if c < A0 else 'A' if c < R0 else 'R'
        if kind != 'D' and mut != kind and not (mut == 'Mmin' and kind == 'M'):
            M += [(r, c, b) for r in range(4 if mut[-3:] == 'min' and kind != 'M' else NR) for b in range(4)]
        if not (mut == 'Ppad' and c == A0 + 5 or mut == 'repad' and c == A0 or mut == 'Pdata' and c == DC + 1):
            M += [(-1, c, b) for b in range(16)]
    fa, Pa, acc = f.copy(), Z.copy(), b0
    for r, c, b in M:
        g, Q = f.copy(), Z.copy()
        if r < 0:
            Q[c] = 1 << b
        else:
            g[r, c] = 1 << b
        v, _, _, o, _, _ = run(g, Q, lst, cs, star)
        ok &= o
        rows.append(pack(v) ^ b0)
        if rnd.getrandbits(1):
            acc ^= rows[-1]
            fa ^= g ^ f
            Pa ^= Q
    assert pack(run(fa, Pa, lst, cs, star)[0]) == acc
    return b0, basis(rows), ok, n2


u = lambda: rnd.getrandbits(16)
l0, l1 = u(), u()
W0 = [(l0, u(), 1, u(), 5, 12), (l1, u(), 1, u(), 9, 3)]
W1 = [(u(), u(), 0, u(), 14, 7), (l1, l0, FEL[3], u(), 6, 11)]
while True:
    cs = coins()
    if all(run(build(W0, [0] * 20), np.zeros(k, int), [l0, l1], cs, False, True)[4]):
        break
if mut == 'z0':
    cs['zz'] = 0
if mut == 'z1':
    cs['zz'] = 1
if mut == 'deadT2':
    cs['rc'][:3] = [FB[1], FB[2], FB[3]]
    cs['xi'][2:] = [LB[1], LB[2], LB[3]]
if mut == 'deadT3':
    cs['z'] = [LB[1], LB[2], LB[3]]
t1 = [u() for _ in range(18)]
t2 = [u(), u()]
a0, B0, k0, n2 = space(W0, [l0, l1], cs, t1, t2)
a1, B1, k1, _ = space([(0, 0, 0, 0, 0, 0)] * 2 if mut in ('star', 'zero') else W1, [l0, l1], cs, t1, t2, mut == 'star')
print(
    'top',
    mut or 'none',
    'complete',
    k0,
    k1,
    'dims',
    len(B0),
    len(B1),
    'predicted',
    16 * (5 + n2 + k + 8 * NPIN) + 4 * NR * T,
    'same law',
    same(a0, B0, a1, B1),
)
