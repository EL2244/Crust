# The wallet proof at scale F=2^4 < L=2^8 < K=2^16, full front and back; exact F2 linear algebra on the view. Arguments:
# SEED [MUTANT].
import numpy as np, random, sys
from functools import cache
from gf import *

rnd = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
# instance bits, data rows a half, ring rows, zone, queries, seeds, layers
NI, ND, NRING, Z, T, RHO, NLAY = 4, 8, 4, 4, 3, 2, 3
NP = 2 + NLAY * (8 * (NI // 2) + 18 + 1) + 12 + 12 + 2
k = Z + NP + 1
w = 2 * ND + NRING + 8
RING = 2 * ND
RP = RING + NRING
RM = RP + 4
D4 = [0, 1, FB[1], FB[1] ^ 1]
AD = {4: [1, 1, FB[1], FB[1] ^ 1], 2: [FB[1], FB[1] ^ 1]}


@cache
def lag(m, x):
    D = D4[:m]
    o = []
    for d in D:
        n = e = 1
        for c in D:
            if c != d:
                n = mul1(n, x ^ c)
                e = mul1(e, d ^ c)
        o.append(mul1(n, inv1(e)))
    return np.array(o)


PTS = [FEL[i] for i in range(16)]


def coef(vals):  # coefficients from values at PTS[0..]
    return matvec(VINV[len(vals)], np.array(vals))


VINV = {n: matinv([[pw1(PTS[i], j) for j in range(n)] for i in range(n)]) for n in (3, 7, 10)}


# circuit: bits (y,c) of a call, 32 of them; 20 free, 12 defined. position 15 is idle
def circuit():
    G = []
    nd = 20
    for l in range(NLAY):
        f = lambda: ([rnd.randrange(15) for _ in range(2)] if l else [], [rnd.randrange(20) for _ in range(2)])
        rows = [[f(), f(), f()] for p in range(15)] + [[([], [])] * 3]
        c = list(range(8)) if l == NLAY - 1 else [0, 1]
        if l == NLAY - 1:
            for p in range(8, 15):
                rows[p] = [([], [])] * 3
        dd = {}
        for p in c:
            dd[p] = nd
            nd += 1
        G.append((rows, dd))
    return G


CIR = circuit()


def forms(W):  # W[I][32] bits -> A,B,C per layer
    out = []
    Tl = np.zeros((len(W), 16), int)
    for rows, dd in CIR:
        X = np.zeros((3, len(W), 16), int)
        for p in range(16):
            for j in range(3):
                for a in rows[p][j][0]:
                    X[j, :, p] ^= Tl[:, a]
                for a in rows[p][j][1]:
                    X[j, :, p] ^= W[:, a]
            if p in dd:
                X[2, :, p] ^= W[:, dd[p]]
        Tl = X[0] & X[1] ^ X[2]
        out.append(X)
    return out


def witness(x):
    W = np.array([[rnd.getrandbits(1) for _ in range(20)] + [0] * 12 for _ in range(1 << NI)])
    W[0, :2] = x
    for l in range(NLAY):
        X = forms(W)[l]
        for p, b in CIR[l][1].items():
            W[:, b] = X[0][:, p] & X[1][:, p] ^ X[2][:, p]
    return W


def table(W):
    f = np.zeros((w, k), int)
    for I in range(1 << NI):
        for y in range(ND):
            f[(I & 1) * ND + y, Z + (I >> 1)] = sum(W[I, 4 * y + c] << c for c in range(4))
    return f  # symbols as 4-bit coordinates


def cell(f, r):
    return xsum(mul(SYM[f[r : r + 4]], XB[:, None]), 0)


def coins():
    o = lambda n: [outL(rnd) for _ in range(n)]
    return dict(
        seed=[(LEL[rnd.randrange(256)], LEL[rnd.randrange(256)]) for _ in range(RHO)],
        r=o(NI),
        kap=o(16),
        eta=o(1)[0],
        lay=[dict(q=o(NI), p=o(2), c=o(5)) for _ in range(NLAY)],
        a=o(2),
        sg=o(4),
        b=o(2),
        u=o(1)[0],
        beta=o(1)[0],
        x=rnd.sample(PTS, T),
    )


def run(f, U0, x, cs, star=False, mut=''):
    S = SYM[f]
    p = cell(f, RP)
    m = cell(f, RM)
    pad = np.concatenate([[p[Z - 1]], p[Z + 1 :]])
    lam = []
    words = []
    As = []
    if mut == 'reuse':
        pad = pad.copy()
        pad[30] = pad[29]
    Wb = np.zeros((1 << NI, 16, 4), int)
    Sy = np.zeros((1 << NI, 16), int)
    for I in range(1 << NI):
        for y in range(ND + NRING):
            if y < ND or not I & 1:
                s = f[(I & 1) * ND + y if y < ND else RING + y - ND, Z + (I >> 1)]
                Sy[I, y] = SYM[s]
                Wb[I, y] = [s >> c & 1 for c in range(4)]
    W = Wb.reshape(-1, 64)
    X = forms(W[:, :32])
    v = [0]

    def send(h, cf):
        for a, c in zip(h, cf):
            a = int(a) ^ int(pad[len(lam)])
            words.append(a)
            v[0] ^= mul1(c, a)
            lam.append(c)

    def rr(m, d, x, P, Ts, G):  # radix round on the top digit
        n = P.shape[0] // m
        sp = lambda t, L: xsum(mul(t.reshape((m, n) + t.shape[1:]), L.reshape((m,) + (1,) * t.ndim)), 0)
        ia = np.array([inv1(a) for a in AD[m]])
        ev = lambda z: (sp(P, mul(lag(m, z), ia)), [sp(t, lag(m, z)) for t in Ts])
        h = coef([int(xall(mul(a, G(b)))) for a, b in map(ev, PTS[: d * (m - 1) + 1])])
        send(
            h[1:],
            [
                pw1(x, i) ^ int(xall(mul(np.array(AD[m]), np.array([pw1(e, i) for e in D4[:m]]))))
                for i in range(1, len(h))
            ],
        )
        return ev(x)

    g = U0.copy()
    for j, (a, b) in enumerate(cs['seed']):
        g[j : j + k] ^= xsum(mul(S, np.array([mul1(a, pw1(b, i)) for i in range(w)])[:, None]), 0)
    eta = cs['eta']
    me = pw1(eta, 3) ^ eta ^ 1
    send([0, 0], [me, mul1(me, eta)])
    r = list(cs['r'])
    U = np.array(cs['kap'])
    U[15] = 0
    Gm = np.zeros((1 << NI, 64), int)
    for l in range(NLAY - 1, -1, -1):
        c = cs['lay'][l]
        tb = [X[l][0], X[l][1], X[l][2], Gm, W]
        f1 = lambda t, z: t[0::2] ^ mul(t[0::2] ^ t[1::2], z)
        for b in range(0, NI, 2):
            e = eq(r[b + 2 :])
            val = lambda t: int(xall(mul(e, xsum(mul(U, mul(t[0], t[1]) ^ t[2]), 1) ^ xsum(mul(t[3], t[4]), 1))))
            M = np.array([coef([val([f1(f1(t, xx), yy) for t in tb]) for xx in PTS[:3]]) for yy in PTS[:3]])
            M = np.array([coef(M[:, a]) for a in range(3)])
            xx, yy = c['q'][b : b + 2]
            ix = [(i % 3, i // 3) for i in range(1, 9)]
            send(
                [M[a, bb] for a, bb in ix],
                [mul1(pw1(xx, a), pw1(yy, bb)) ^ mul1(r[b] if a else 1, r[b + 1] if bb else 1) for a, bb in ix],
            )
            tb = [f1(f1(t, xx), yy) for t in tb]
        r = list(c['q'])
        A, B, C, gm = [t[0].copy() for t in tb[:4]]
        A[15] = pad[len(lam) + 18]
        P = U
        Ts = [A, B, C]
        for z in c['p']:
            P, Ts = rr(4, 3, z, P, Ts, lambda t: mul(t[0], t[1]) ^ t[2])
        E = np.outer(np.ones(1, int), mul(lag(4, c['p'][0])[:, None], lag(4, c['p'][1])[None, :]).ravel())[0]
        a = int(Ts[0][0])
        u = int(P[0])
        As.append((a, len(lam), int(E[15])))
        c0, c1, c2, c3, c4 = c['c']
        v[0] ^= mul1(c0, a)
        lam.append(mul1(c0, int(E[15])))
        U = np.zeros(16, int)
        rows, dd = CIR[l]
        for q in range(16):
            for j, cf in enumerate((c0, mul1(u, a), u)):
                t = mul1(cf, int(E[q]))
                for i in rows[q][j][0]:
                    U[i] ^= t
                for i in rows[q][j][1]:
                    gm[i] ^= t
            if q in dd:
                gm[dd[q]] ^= mul1(u, int(E[q]))
        if l:
            for q in CIR[l - 1][1]:
                U[q] ^= mul1(c1, int(E[q]))
        Gm = np.tile(gm, (1 << NI, 1))
        if l == NLAY - 1:
            for i, cf in enumerate((c2, c3)):
                Gm[0, i] ^= mul1(cf, inv1(int(eq(r)[0])))
                v[0] ^= cf * int(x[i])
    e = eq(r)
    P = gm.reshape(16, 4)
    Ts = [xsum(mul(e[:, None, None], Wb), 0)]
    for z in cs['a']:
        P, Ts = rr(4, 2, z, P, Ts, lambda t: t[0])
    s = Ts[0][0]
    R = mul(lag(4, cs['a'][0])[:, None], lag(4, cs['a'][1])[None, :]).ravel()
    sg = np.array([mul1(cs['sg'][j & 1], cs['sg'][2 + j // 2]) for j in range(4)])
    v[0] ^= int(xall(mul(P[0], s)))
    for j in range(4):
        v[0] ^= mul1(int(sg[j]), int(xall(mul(np.array(FB), fr(s, j)))))
    P = np.stack([mul(fr(R, j), sg[j]) for j in range(4)], 1)
    Ts = [np.stack([xsum(mul(fr(e, j)[:, None], Sy), 0) for j in range(4)], 1)]
    for z in cs['b']:
        P, Ts = rr(4, 2, z, P, Ts, lambda t: t[0])
    Cw = mul(lag(4, cs['b'][0])[:, None], lag(4, cs['b'][1])[None, :]).ravel()
    eh = eq(r[1:])
    Gu = xsum(mul(Sy, Cw[None, :]), 1)
    P, Ts = rr(
        2,
        2,
        cs['u'],
        np.stack([mul(fr(eq(r[:1]), j), P[0][j]) for j in range(4)], 1),
        [np.stack([xsum(mul(fr(eh, j)[:, None], Gu.reshape(-1, 2)), 0) for j in range(4)], 1)],
        lambda t: t[0],
    )
    Lu = lag(2, cs['u'])
    gam = np.concatenate([mul(Cw[:ND], Lu[0]), mul(Cw[:ND], Lu[1]), mul(Cw[ND : ND + NRING], Lu[0])])
    G = xsum(mul(S[:RP], gam[:, None]), 0)
    al = np.zeros(k, int)
    al[Z : Z + len(eh)] = xsum(np.stack([mul(fr(eh, j), P[0][j]) for j in range(4)]), 0)
    la = np.zeros(k, int)
    la[Z - 1] = lam[0]
    la[Z + 1 : Z + NP] = lam[1:]
    if mut == 'reuse':
        la[Z + 29] ^= la[Z + 30]
        la[Z + 30] = 0
    dot = lambda a, b: int(xall(mul(a, b)))
    v0 = dot(al, G) ^ dot(la, p)
    b = cs['beta']
    e1 = dot(al, p) ^ dot(la, m)
    if star:
        e1 ^= mul1(v[0] ^ v0, inv1(b))
    y = G ^ mul(p, b) ^ mul(m, mul1(b, b))
    op = []
    for xx in cs['x']:
        pw = np.array([pw1(xx, c) for c in range(k + RHO - 1)])
        op += list(xsum(mul(S, pw[None, :k]), 1)) + [dot(U0, pw)]
    good = (
        rank2(
            [
                mul1(int(R[ND + j]), int(e[2 * c]))
                for j in range(4)
                for c in range(4 if 'min' in sys.argv[-1] or sys.argv[-1][0] == 'L' else 8)
            ]
        )
        == 16,
        rank2([mul1(int(gam[y_]), b_) for y_ in range(4) for b_ in FB]) == 16,
        al[Z] != 0,
    )
    view = list(g) + words + [a for a, _, _ in As] + list(s) + [dot(la, G), e1, dot(al, m)] + list(y) + op
    return view, As, v[0] == v0, good


def masks(mut, As):
    idle = {Z + i for _, i, _ in As}
    M = []
    for i in range(w):
        for c in range(k):
            if not (c < Z or i >= RING):
                continue
            if RP <= i < RM and c in idle:
                continue
            if (
                mut == 'ring'
                and RING <= i < RP
                and c >= Z
                or mut == 'pad'
                and RP <= i < RM
                and c == Z + 40
                or mut == 'slack'
                and i < RP
                and (c == Z - 1 or c >= Z + 8)
                or mut[:3] == 'p32'
                and RP <= i < RM
                and c == Z
                or mut == 'm'
                and i >= RM
                and c >= Z
                or mut == 'low'
                and i == 3
                or mut == 'lowp'
                and RP <= i < RM
                and (c < Z - 1 or c >= Z + NP)
            ):
                continue
            if mut[-3:] == 'min' and RING <= i < RP and c >= Z + 4 or mut == 'slackmin' and i < RP and c == Z - 1:
                continue
            if mut[:1] == 'L' and (
                RING <= i < RP
                and c >= Z + 4
                or c == Z - 1
                and 4 <= i < RP
                or RP <= i < RM
                and c >= Z + NP
                or mut == 'Llowp'
                and RP <= i < RM
                and c < T
            ):
                continue
            M += [(i, c, b) for b in range(4)]
    if mut not in ('U0', 'LU0'):
        M += [(-1, c, b) for c in range(k + RHO - 1) for b in range(8)]
    return M


def space(W, x, cs, tgt, star=False, mut=''):
    f = table(W)
    U0 = np.zeros(k + RHO - 1, int)
    _, As, _, _ = run(f, U0, x, cs, star, mut)
    if mut != 'idle':
        for (a, i, E), t in zip(As, tgt):
            f[RP:RM, Z + i] = kcoord(mul1(a ^ t, inv1(E)))
    v0, As, ok, good = run(f, U0, x, cs, star, mut)
    b0 = pack(v0)
    rows = []
    for i, c, b in masks(mut, As):
        if i < 0:
            U1 = U0.copy()
            U1[c] = LB[b]
            vv, _, o, _ = run(f, U1, x, cs, star, mut)
        else:
            f1 = f.copy()
            f1[i, c] ^= 1 << b
            vv, _, o, _ = run(f1, U0, x, cs, star, mut)
        ok &= o
        rows.append(pack(vv) ^ b0)
    # affinity test on a random sum of masks
    f1 = f.copy()
    U1 = U0.copy()
    acc = b0
    for (i, c, b), rw in zip(masks(mut, As), rows):
        if rnd.getrandbits(1):
            acc ^= rw
            if i < 0:
                U1[c] ^= LB[b]
            else:
                f1[i, c] ^= 1 << b
    assert pack(run(f1, U1, x, cs, star, mut)[0]) == acc
    return b0, basis(rows), ok


if __name__ == '__main__':
    x = [1, 0]
    W0, W1 = witness(x), witness(x)
    while True:
        cs = coins()
        if all(run(table(W0), np.zeros(k + RHO - 1, int), x, cs)[3]):
            break
    tgt = [rnd.getrandbits(16) for _ in range(NLAY)]
    mut = sys.argv[2] if len(sys.argv) > 2 else ''
    if mut == 'deadring':
        cs['lay'][0]['q'][1:] = [FB[1], FB[2], FB[3]]
        cs['a'] = [LB[5], LB[6]]
    if mut == 't>Z':
        T = Z + 1
        cs['x'] = rnd.sample(PTS, T)
    a0, B0, ok0 = space(W0, x, cs, tgt, False, mut)
    a1, B1, ok1 = space(W1 if mut != 'star' and mut != 'zero' else 0 * W1, x, cs, tgt, mut == 'star', mut)
    exp = 16 * 4 + 16 * (NP - NLAY) + 48 + 16 * (k - 1) + 4 * T * (w - 4) + 8 * (k + RHO - 1)
    print(
        'leaf',
        mut or 'none',
        'complete',
        ok0,
        ok1,
        'dims',
        len(B0),
        len(B1),
        'predicted',
        exp,
        'same law',
        same(a0, B0, a1, B1),
    )
