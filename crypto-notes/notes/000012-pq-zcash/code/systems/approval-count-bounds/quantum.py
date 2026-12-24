# quantum.py: stage 1 supply (a), theft with approving seeds never revealed (b: cheap replies) or possibly revealed (r:
# replies at full cost), victims fixed first, at given loads. Ideal readings (values put in).
# cost = (runs, readers, Seek calls, Who steps). mode: 'p' timed (a step is a query), 't' timed + cells by class, 'c'
# calls by part.
from math import *

lg = log2
P = lambda x: 2.0 ** max(min(x, 1000), -1070)
p0 = P(-256)
ad = lambda *a: tuple(map(sum, zip(*a)))
mul = lambda k, a: (k * a[0], k * a[1], k * a[2], k * a[3])
LF = dict(
    ep=[P(-e) for e in (119.5, 125, 119.7, 120.7, 115.6, 116, 111.5)], b=[18] * 6 + [20], l=65536, t=40, lb=11, d=480
)
AP = dict(ep=[P(-e) for e in (133.2, 125.4, 125.8)], b=[0, 0, 0], t=37, lb=5, d=480)
T1 = (1, 0, 0, 0)
Tp = (1, 1, 0, 0)
S128 = pi / 2 * P(128)
tK = (5, 5, S128, 0)
TR = sum(P(b) for b in LF['b'])
ONE = {'top', 's1', 'sh1', 'nd', 'st', 'cm', 'x1', 'ca'}


class Ld:
    def __init__(s, x, rd, L):
        # rel: log2 of the wallet proofs made but never mined (2^25 steps each; a failed nonce reads only its grinding
        # bits)
        g = L.get
        s.rd = rd
        s.mode = g('mode', 'c')
        s.q = q = P(x)
        s.N = N = P(38 + lg(4 / 3))
        mu = P(g('mu', 0))
        A = s.A = P(g('A', -99))
        n = g('n', 2)
        real = g('real', 0)
        own = g('own', 0)
        s.L = L
        Z = P(g('rel', -99))
        U = P(g('U', -99))
        tr = 8 * U * P(39.4)
        mt = U * P(35)
        ch = 1.6 * U * N  # trials on 2^39.4 parts, 2^35 mints
        cs = (P(18) if real else P(15)) + (n - 2) * P(12)  # steps of an approval
        s.Tr = 8 * (
            q + N * mu * P(26) + P(40) + A * (P(18) + (n - 2) * P(12)) + tr * P(g('ts', 6)) + Z * P(25)
        )  # real run (hops)
        s.T = 8 * (q + N * mu * P(26) + P(40) + A * cs + tr * P(g('ts', 6)) + Z * P(25))
        s.R = 8 * P(70)
        s.qc = N * mu * (TR + P(12)) + 3 * A * real
        s.qca = s.qc
        if own:
            s.qc = N * mu * (TR + P(12))
            s.qca = N * mu * 16 + 3 * A * real
        hp = N * mu * P(22.5)
        s.qc += Z * (TR + P(12))
        s.qca += 0 if own else Z * (TR + P(12))
        if s.mode == 'p':
            y = s.T / 8 - q - N * mu * P(26) - P(40)
            qb = q + hp + y
            s.qc += y
            s.qca = s.qc
            s.res = 64 * 6.1 * p0 * qb**3
            s.kap = ((2 * q + sqrt(qb - q)) * P(-66.5) + sqrt(64 * P(13) * p0 * qb**3)) ** 2 + 29.3 * qb**3 * p0
            s.QG = qb
            s.Q4 = s.Tr
        else:
            y1 = N * mu * (TR + 64) + A * (3 + 6 * n + 12) + 3.25 * tr + Z * 71
            y3 = Z * P(10) + A * (40 + 25 * n * (1 + real)) + 1.25 * tr + N * mu * P(10)
            s.res = 16 * (q + max(s.qc, s.qca)) * ((2 * q + y1) * sqrt(6.1) + y3 * P(-11)) ** 2 * p0
            s.kap = (
                (2 * q + sqrt(hp)) * P(-66.5) + 4 * ((2 * q + N * mu * P(10)) * P(6.5) + hp) * sqrt(p0 * (q + hp))
            ) ** 2 + 3.7 * (2 * q + y1 + hp) ** 3 * p0
            s.QG = q + y1 + y3 + N * mu * P(17) + A * 40 + 3 * mt + 2 * tr + Z * (TR + P(17))
            s.Q4 = q + (N * mu + Z) * (TR + P(10)) + A * 40
        mu += Z / N
        a = [1024, 512, 256, 128, 64] if real else [37] * 5
        o = 0 if own else 1
        t64 = 20 * n + 16
        ps = tr / 4
        H = {
            's': 16 * N * mu + o * A,
            's1': 16 * N * mu,
            'sh': 16 * N * mu + o * A,
            'lc': N * mu * (65536 + 320) + o * (A * a[0] + N * mu * 1320),
            'st': 8 * N * mu,
            'cm': N * mu * 128 + 2 * n * A + ps,
            'nm': N * mu * P(13) + (6 * n + 3) * A + 3 * ps,
            'x1': N * mu * P(18.2) + t64 * A + 4 * mt + 4 * ps,
            'ac': A * a[0] + N * mu * 1320 + o * N * mu * (65536 + 320),
            'ma': A + 16 * N * mu,
            'dd': N * mu * TR + 3 * A,
        }
        for i, b in enumerate(LF['b']):
            H['top', i] = N * mu * (P(b) + 16)
        for i in range(3):
            H['ca', i] = A + 16 * N * mu
            H['sh1', i] = 16 * N * mu + o * H['ca', i]
        for k in range(1, 11):
            lf = N * mu * (65536 / 2**k + 320)
            am = (A * a[k] + N * mu * (1024 / 2**k + 296)) if k < 5 else 0
            H['nd', k] = lf + o * am
            H['nd', k + 20] = am + o * lf
        H['oth'] = H['x1'] + o * A * sum(a)
        H['fa'] = H['ac'] + sum(H['nd', k + 20] for k in range(1, 5))
        s.H = H
        tst = 48 + 135 * (n - 1) + 9 * n
        s.cap = N * mu * P(23) + A * ((4588 if real else 351) + tst) + tr * P(6) + 4 * mt + ch
        s.capr = s.cap + A * (0 if real else 4588 - 351)
        s.u = 2 if rd == 'D' else 1
        al = N * mu * (TR + P(18.3)) + A * ((2400 if real else 191) + 30 * n) + 4 * mt + ch + 2.5 * tr
        s.al = al + s.QG + hp + 2 * q
        s.xk = 0
        s.hp = hp

    def n(s, c, k):
        if s.mode != 'c':
            return (c[0] * s.T + c[1] * s.R + 8 * (c[2] + c[3])) * (2 if s.rd == 'D' else 1)
        sk = c[2] if k == 'st' else 0
        if s.rd in 'MD':
            return s.u * (c[0] * (s.q + s.cap + s.xk * (s.QG + s.hp)) + c[1] * s.N * P(13.3) + sk)
        return s.u * (c[0] * (s.q + (s.al - 3 * s.q if s.xk else s.H[k]) + P(24)) + c[1] * s.N * P(11) + sk) + 2

    def col(s, c, w, k):
        n = s.n(c, k)
        if s.rd in 'RY':
            return P(lg(4 / 3) + 3 * lg(n) - w)
        if s.mode != 'c':
            return 1.34 * P(3 * lg(n) + lg(P(-w) + P(-512)))
        return (
            1.34
            * (
                P(1.5 * lg(n) - w / 2)
                + (0 if (k[0] if type(k) is tuple else k) in ONE else P(1.5 * lg(s.n(c, 'st')) - 256))
            )
            ** 2
        )

    def clp(s, c1, c2, w, k):
        if s.rd == 'R':
            return P(1.5 * lg(s.n(c1, k) + s.n(c2, k)) - w / 2)
        if s.rd == 'D':
            c1 = c2 = ad(c1, c2)
        b = sqrt(s.col(c1, w, k) + 2 * P(-w))
        n2 = s.n(c2, k)
        if s.rd == 'Y':
            u = 3.03 * (n2 + 1) * P(-w / 2)
        elif s.mode != 'c':
            n1 = s.n(c1, k)
            A, B = sqrt(P(-w) + (n1 + n2) * P(-512)), sqrt(P(-w) + n1 * P(-512))
            u = 1.16 * n2 * (A * A + A * B + B * B) / (A + B)
        elif (k[0] if type(k) is tuple else k) in ONE:
            u = 1.74 * n2 * P(-w / 2)
        else:
            u = 1.74 * s.n(c2, 'st') * (P(-w / 2) + P(lg(s.n(c1, 'st') + s.n(c2, 'st')) / 2 - 256))
        return b * b + 6 * b * u + 3 * u * u


bp = lambda b: b * (1 - 1.1 * b)


def eng(S, X, par, rt, M, ck):
    y, e, de, z, C, bb, l0, J, dl, jw, dc = par
    ep, b, l, t, lb, d = (S[k] for k in ('ep', 'b', 'l', 't', 'lb', 'd'))
    A = rt == 'ap'
    E = rt == 'read'
    N = X.N
    N0 = 16 if A else N
    tm = X.mode != 'c'
    nu = y
    e1 = e + P(-10)
    e2 = e1 + de
    u0 = 1.63**-J
    z0 = 1 - e2 - t * u0 - z - P(-9)
    dl = P(-max(dl, 9))
    if z0 < 0.004 or de < 0.002 or e > 3 * l0 or nu < P(40) or z / 2.25 / J / l > u0 / 1000:
        return 9e99, 0
    jw = max(1, round(jw))
    kw = 1 - 0.75**jw if A and tm else 1
    Lam2 = (2 * X.q + sqrt((X.qca if A else X.qc) + 10 * N)) ** 2
    a = [1 + sqrt(nu * v / (1 + l0)) for v in ep]
    f = 1 + ck
    pp = [(1 + l0) * u * u + f * E * (i == 5) for i, u in enumerate(a)]
    eb = max(P(-k) * u / nu for k, u in zip(b, pp))
    if ck:
        pm = max(pp)
        bm = min(b)
        Lc = (
            sqrt(2 * X.q * pm * P(-bm / 2))
            + sqrt((X.qca if A else X.qc) * pm * P(-bm))
            + 1.58 * sqrt(N0 * sum(pp))
            + 1.6 * sqrt(X.res * pm)
        )
        dcv = dc * Lam2 * eb
        if dcv > 1 or sqrt(dcv) / Lc > P(-12.3):
            return 9e99, 0
        Ts = X.T / 8 if tm else X.al
        sg = P(28)
        # segment 2^28
        if 49.4 * nu * dcv * sg * (sqrt((X.qca if A else X.qc) + 10 * N) + sg) > Ts * Lc * Lc * sqrt(Lam2):
            return 9e99, 0
        rx = 2.03 * Lc / sqrt(dcv)
        tg = mul(1.25 * rx / sqrt(1 + l0) + 5, T1)
    else:
        rx = 2 * sqrt(nu)
        tg = mul(2 * (1.25 / sqrt(min(P(k) * eb / u for k, u in zip(b, a))) + 4), T1)
    t1 = mul(2 * f, Tp)
    if tm:
        g = sum(a) * X.clp(t1, tg, d, 0) + sum((2 * i + (1 if A else 4)) * u for i, u in enumerate(a)) * X.clp(
            t1, tg, 512, 0
        )
    elif A:
        g = sum(
            u * X.clp(t1, tg, d, ('ca', i)) + sum(a[i + 1 :]) * X.clp(t1, tg, 512, ('ca', i)) for i, u in enumerate(a)
        ) + sum((i + 1) * u for i, u in enumerate(a)) * X.clp(t1, tg, 512, 'ma')
    else:
        g = (
            sum(u * X.clp(t1, tg, d, ('top', i)) for i, u in enumerate(a))
            + sum(a) * X.clp(t1, tg, 512, 'sh')
            + sum(sum(a[i:]) * X.clp(t1, tg, 512, ('sh1', i)) for i in (1, 2))
            + sum((i + 1) * u for i, u in enumerate(a)) * X.clp(t1, tg, 512, 's')
            + sum((2 + max(0, i - 2)) * u for i, u in enumerate(a)) * X.clp(t1, tg, 512, 's1')
        )
    mn = Lam2 * eb
    if ck:
        h = sqrt(dcv * N0 * sum(pp) / 3) / Lc
        v = (sqrt(1.03 * (mn + dcv + max(a) * X.res + N0 * g)) + h) ** 2
        mn *= 1.03
    else:
        v = 1.002 * (1.0274 * (mn + max(a) * X.res) + N0 * g)
        mn *= 1.002 * 1.0274
    v /= e * kw
    mn /= e * kw
    v += max(0, M - mn)
    cut = mul(9 / 16 * (rx * log(36 / dl) / (sqrt(e2) - sqrt(e1)) + 32) + 4, T1)
    fl = mul((3.55 * J * J * l / z + P(12) * (J + 2)) * rx, T1)
    t2 = mul(12.7 * J * l / z * rx, T1)

    def prog(ent, W, k, ft):
        te = ad(ent, fl)
        tf = ad(te, ft)
        if tm:
            return f * (1.63 * J * lb * X.clp(te, t2, 512, 0) + k * X.col(tf, 512, 0)) / W
        return (
            f
            * (
                1.63
                * J
                * (
                    X.clp(te, t2, 512, 'ac' if A else 'lc')
                    + sum(X.clp(te, t2, 512, ('nd', j + 20 * A)) for j in range(1, lb))
                )
                + k * (X.col(tf, 512, 'fa' if A else 'oth') + (X.col(tf, 512, 'st') if tf[2] else 0))
            )
            / W
        )

    W0 = lambda v_: z0 * -expm1(C * log1p(-bp(v_))) * (1 - dl)
    if A:
        tW = (5, 5, 0, 4 * jw * S128)
        return (
            v
            + min(
                prog(ad(mul(2 * C * m, tW), cut), W0(w) / (1 + e / l0) * kw, 1, Tp)
                + (dl + P(-89)) / (W0(w) / (1 + e / l0) * kw)
                for m, w in ((1, 1 / 16), (2, 0.25))
            ),
            mn,
        )
    if rt == 'key':
        w = max(min(bb, 0.25), 1 / N)
        W = W0(w) / (1 + e / l0)
        return v + prog(ad(mul(16 * C * sqrt((3 * w * N + 1) / 4), tK), cut), W, 4, tK) + dl / W, mn
    yy = N * (1 + e / l0)
    w = max(min(bb, 0.25), 1 / yy)
    W = W0(w)
    return v + prog(mul(2 * C * sqrt((3 * w * yy + 1) / 4), ad(cut, t1)), W, 1, Tp) + C * w * yy * dl / W, mn


def opt(S, X, rt, M, ck):
    X.xk = ck  # on the clock a step is ANY call (h, R, G'): no parts
    f = lambda p: eng(S, X, p, rt, M, ck)[0]
    top = -lg(max(zip((v * P(-k) for v, k in zip(S['ep'], S['b'])), S['ep']))[1])
    tm = X.mode != 'c'
    v, p = min(
        (f(s), s)
        for s in (
            [P(top + c), *s[:4], g, s[4], s[5], 90, jj, dc]
            for c in range(12, -84, -4)
            for s in (
                (0.8, 0.05, 0.06, 3, 1, 19),
                (0.55, 0.04, 0.25, 1, 0.3, 17),
                (0.3, 0.1, 0.3, 1, 0.5, 15),
                (0.6, 0.02, 0.1, 3, 0.5, 11),
            )
            for g in ((0.25, P(-12), P(-24), P(-40)) if rt == 'key' and (tm or X.rd in 'MD') else (0.25,))
            for jj in ((4, 24) if rt == 'ap' and tm else (1,))
            for dc in ((0.06, 1) if ck else (1,))
        )
    )
    ix = (
        [0, 1, 2, 3, 6, 7, 8, (1, 3), (1, 2), 4]
        + [5] * (rt != 'ap')
        + [9] * (rt == 'ap' and tm)
        + [10, (0, 10, 0)] * ck
    )
    for st in (4, 2, 1.4, 1.15, 1.4, 1.1, 1.04):
        go = True
        while go:
            go = False
            for i in ix:
                for g in (st, 1 / st):
                    r = list(p)
                    if type(i) is tuple and len(i) == 3:
                        r[0] *= g
                        r[10] *= g
                    elif type(i) is tuple:
                        h = min(r[i[0]], r[i[1]]) * (min(g, 1.9) - 1)
                        r[i[0]] += h
                        r[i[1]] -= h
                    elif i in (4, 7):
                        r[i] += 1 if g > 1 else -1
                    else:
                        r[i] *= g
                    w = f(r) if min(r) > 0 else 9e99
                    if w < v * 0.999:
                        v, p, go = w, r, True
    return v, eng(S, X, p, rt, M, ck)[1], p


# a finder that runs once; mix: x superposed, y classical calls (1: random function, 2: permutation too)
def one(X, w, k):
    X.xk = 0
    v = X.col(Tp, w, k)
    if X.L.get('mix') and X.rd in 'RY':
        t = X.n(Tp, k)
        x = X.q * (8 if X.mode != 'c' else X.u)
        v = min(v, 18 * (2 * x + sqrt(t)) ** 2 * t * P(-w))
    if X.L.get('mix') == 2 and X.rd in 'MD':
        t = X.n(Tp, k)
        x = X.q * (8 * (1 + (X.rd == 'D')) if X.mode != 'c' else X.u)
        v = min(v, 1.001 * (4.6 * t * sqrt((x + 1) * P(-w)) + 3.1 * P(1.5 * lg(t) - 256) + 1.6 * t * t * P(-w)) ** 2)
    return v


def hop(X, th):
    A = X.A + X.N
    U = P(30)
    q = X.q
    c = X.mode == 'c'
    M = X.rd in 'MD'
    D = 2 if X.rd == 'D' else 1
    mix = X.L.get('mix') and not M

    def sq(t, x):
        return min(4 * t * t, 2 * (2 * x + sqrt(t)) ** 2) if mix else 4 * t * t

    if not c:
        t = X.Tr * D
        s1 = s2 = s3 = s4 = sq(t, 8 * q)
    elif M:
        s1 = s3 = 4 * (X.u * (q + X.capr)) ** 2
        s2 = 2 * s1 if th == 'r' else 8 * (X.u * (q + X.cap + X.A * 812)) ** 2
        s4 = 4 * (q + 16 * A) ** 2
    else:
        u = X.u
        z = u * q
        s1 = sq(z + u * 464 * (A if th == 'r' else X.N), u * q)
        s2 = sq(z + u * X.H['ac'], u * q)
        s3 = sq(z + u * A, u * q)
        s4 = sq(z + 16 * A, u * q)
    if M and X.L.get('mix') == 2:
        x = q * (X.u if c else 8 * D)
        g = lambda s, k, j: min(s, k * (j * x + (s / 4) ** 0.25) ** 2)
        tt = sqrt(s1 / 4)
        s1, s3, s4 = g(s1, 2, 2), g(s3, 2, 2), g(s4, 2, 2)
        s2 = min(s2, g(s2, 12, 3) + 6 * 18 * x * tt * sqrt(tt) * P(-256) / (A * 1024 * p0))
    s2 *= 1 + 812 / 1024 * (th == 'b')  # four hops of the cheap reply, read at 32 B
    d1 = 3 * X.Q4 * P(-238) if X.L.get('fresh') else 3 * X.Q4 * P(-240) + s3 * p0
    return (
        2 * sqrt(3 * A) * (sqrt(d1) + P(7) * sqrt(X.Q4) * P(-160))
        + A * (s1 + 1024 * s2) * p0
        + U * s4 * p0
        + 256 * X.QG**2 * U * p0
        + 4 * X.QG**2 * (X.Tr if X.mode == 'p' else X.QG) * P(-290)
        + P(-89)
        + 3 * one(X, 480, 'dd')
        + (X.Tr if X.mode == 'p' else X.QG) ** 2 * P(-250)
        + 2 * X.res
    )


def tot(th, L, x, rd):
    X = Ld(x, rd, L)
    N = X.N
    ck = L.get('ck', 0)
    k2 = mul(2, tK)
    nm = one(X, 255, 'nm')
    lev = (
        16 * N * X.col(k2, 512, 'st')
        + 4 * N * X.col(k2, 496, 'cm')
        + min(N * N / 2 * X.col(k2, 512, 'x1'), 4 * sqrt(N) * X.col(mul(2.5 * sqrt(N), tK), 512, 'x1'))
    )
    r = X.kap + nm + lev
    h = hop(X, th) if th != 'a' else 0
    if r + h > 1:
        return r + h
    bl = lambda M: min(opt(LF, X, rt, M, k) for rt in ('key', 'read') for k in ({0, ck}))
    ba = lambda M: min(opt(dict(AP, l=l), X, 'ap', M, k) for l in (1024, 4096, 16384) for k in ({0, ck}))
    vl, ml, pl = bl(0)
    if th == 'a':
        return r + vl
    va, ma, pa = ba(0)
    v = vl + va
    if not L.get('own'):
        v = min(v, bl(ma)[0] + va - ma if ml < ma else vl + ba(ml)[0] - ml)
    else:  # own letter: the quantum part of the main term once; classical parts add
        cl = lambda qc: 1 - (2 * X.q / (2 * X.q + sqrt(qc + 10 * N))) ** 2
        v = min(v, (bl(ma)[0] + va - ma if ml < ma else vl + ba(ml)[0] - ml) + max(ma, ml) * max(cl(X.qc), cl(X.qca)))
    return r + v + h


def lv(a):
    th, L, rd, s = a
    if s == 0:
        return round(lg(min(tot(th, L, z, rd) for z in (20, 30))), 1)
    if tot(th, L, 30, rd) > s:
        return '-'
    lo, hi = 30, 65
    for _ in range(10):
        m = (lo + hi) / 2
        lo, hi = (lo, m) if tot(th, L, m, rd) > s else (m, hi)
    return floor(lo * 100) / 100


def run(rows, n):
    from multiprocessing import Pool

    J = [(th, L, rd, s) for th, L in rows for s in (0.5, 2**-10, 2**-20, 0) for rd in 'RYMD']
    with Pool(n) as p:
        row = []
        i = 0
        for r in p.imap(lv, J):
            row.append(r)
            if len(row) == 16:
                print(
                    rows[i][0],
                    str(rows[i][1]).replace("'", ''),
                    ' | '.join(' '.join(map(str, row[4 * j : 4 * j + 4])) for j in range(4)),
                    flush=True,
                )
                row = []
                i += 1
