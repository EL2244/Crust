#!/usr/bin/env python3
# lg of the quantum queries at which the stage-1 bound reaches 1/2, 2^-10, 2^-20, and its floor; ideal-model readings.
# Usage: JOB, one of base, lift, piles, capped, wide. Lines (a) are for supply integrity and lines (b) for theft.
# Each line has four fields (1/2, 2^-10, 2^-20, lg of the bound's least value), each in the readings R, Y, M, D below.
# The formulas and their constants are those of S9 in logged-ledger-theorems-stages and of the pages on
# quantum-ledger-reductions.
# The round errors and grinding bits of G and AP are from the table in S10. The time spent on approvals is left out.
# Readings of collision and collapsing terms: R square-root bound, Y random function, M sponge (a unit is a call), D
# sponge at two calls a unit and one time.
# Routes of the extractor: key search, read, approvals (ap). A load is (lg groups, units a step, lg steps a group, lg
# steps of the reader).
from math import *
import sys

lg = log2
P = lambda x: 2.0 ** max(min(x, 1000), -1070)
r1 = lambda v: round(lg(v), 1)
CAP = 512
col = lambda c, s, rd: (
    1.34 * P(3 * lg(c) + 3 * (rd == 'D') + lg(P(-s) + P(-CAP))) if rd in 'MD' else P(lg(4 / 3) + 3 * lg(c) - s)
)


def clp(c1, c2, s, rd):
    if rd == 'D':
        c1 = c2 = c1 + c2
    if rd == 'R':
        return P(1.5 * lg(c1 + c2) - s / 2)
    b = sqrt(col(c1, s, rd) + 2 * P(-s))
    u = 3.03 * (c2 + 1) * P(-s / 2)
    if rd in 'MD':
        k = 1 + (rd == 'D')
        A, B = sqrt(P(-s) + k * (c1 + c2) * P(-CAP)), sqrt(P(-s) + k * c1 * P(-CAP))
        u = 1.16 * k * c2 * (A * A + A * B + B * B) / (A + B)
    return b * b + 6 * b * u + 3 * u * u


bp = lambda b: b * (1 - 1.1 * b)
amp = lambda y, t, s, rd: y * col(t, s, rd)  # a finder of weight y at time t


def run(S, x, L):
    ln, oc, ls, lt = L
    N = P(ln)
    Q = P(x)
    qb = Q + N * P(22.5) + 1
    T = Q + N * P(ls) + P(40) + 1
    Tp = T + P(lt)
    return N, Q, oc * T, oc * Tp, N * S['qc'] + 1, qb, oc * pi / 2 * P(128) + 5 * oc * Tp


MN = [0]


def eng(S, x, L, rd, par, rt):
    y, e, de, z, C, bb, l0, J, dl, md = par
    N, Q, T, Tp, qc, qb, tK = run(S, x, L)
    ep, b, l, t, io, lb, d = (S[k] for k in ('ep', 'b', 'l', 't', 'io', 'lb', 'd'))
    Tc = 2 * T
    Lam2 = (2 * P(x) + sqrt(qc + 10 * N)) ** 2
    res = 64 * S['gam'] * P(-256) * qb**3
    dl = P(-max(dl, 9))
    n0 = S.get('n0', 16)
    jw = max(1, round(md)) if rt == 'ap' else 0
    kw = 1 - 0.75**jw if jw else 1
    nu = y / max(zip((v * P(-k) for v, k in zip(ep, b)), ep))[1]
    e1 = e + P(-10)
    e2 = e1 + de
    u0 = 1.63**-J
    z0 = 1 - e2 - t * u0 - z - P(-9)
    fl = 3.55 * J * J * l / z + P(12) * (J + 2)
    if z0 < 0.004 or de < 0.002 or rt != 'read' and e > 3 * l0 or nu < P(40) or z / 2.25 / (J * l) > u0 / 1000:
        return 9e99
    a = [1 + sqrt(nu * v / (1 + l0)) for v in ep]
    eb = max(
        P(-k) * ((sqrt(v) + sqrt((1 + l0) / nu)) ** 2 + (rt == 'read') * (i == io) / nu)
        for i, (v, k) in enumerate(zip(ep, b))
    )
    tm = min(P(k) * eb / u for k, u in zip(b, a))
    K0 = 1.25 / sqrt(tm) + 3
    N0 = n0 if rt == 'ap' else N
    wd, wl = N0 * sum(a), N0 * sum((S['ln'][0] * (i + 1) + S['ln'][1]) * u for i, u in enumerate(a))
    tg = (K0 + 1) * Tc  # ln: links a round
    v = 1.0274 * (Lam2 * eb + max(a) * res) + wd * clp(2 * Tp, tg, d, rd) + wl * clp(2 * Tp, tg, 512, rd)
    mn = MN[0] = 1.002 * 1.0274 * Lam2 * eb / e / kw
    ps = 1.002 * v / kw + e * max(0, S['M'] - mn)  # one main term M for both columns
    cut = (9 / 16 * (sqrt(nu) * log(36 / dl) / (sqrt(e2) - sqrt(e1)) + 16) + 2) * Tc
    wt = lambda v: z0 * -expm1(C * log1p(-bp(v))) * (1 - dl)

    def prog(ent, W, k=1, ft=Tp):  # Fill and Find after an entry of cost ent, weight 1/W
        te = ent + fl * sqrt(nu) * Tc
        return (1.63 * J * lb * clp(te, 12.7 * J * l / z * sqrt(nu) * Tc, 512, rd) + k * col(te + ft, 512, rd)) / W

    if rt == 'ap':
        tW = jw * 4 * L[1] * pi / 2 * P(128) + 5 * Tp
        o = []
        for m, v in [(1, 1 / n0)] + [
            (sqrt((3 * w * n0 + 1) / 4) + 0.2, w) for w in (0.25, 1 / 16, 1 / 64, 1 / 256) if w * n0 > 1
        ]:
            W = wt(v) / (1 + e / l0) * kw
            o.append(prog(2 * C * m * tW + cut, W) + dl / W)
        return ps / e + min(o)
    if rt == 'key':
        v = max(min(bb, 0.25), 1 / N)
        W = wt(v) / (1 + e / l0)
        return ps / e + prog(2 * C * sqrt((3 * v * N + 1) / 4) * S['sk'] * tK + cut, W, 4, tK) + dl / W
    yy = N * (1 + e / l0)
    v = max(min(bb, 0.25), 1 / yy)
    W = wt(v)
    return ps / e + prog(2 * C * sqrt((3 * v * yy + 1) / 4) * (cut + 2 * Tp), W) + C * v * yy * dl / W


def rest(
    S, x, L, rd
):  # seals, repeats, names and the leveraged finders (x2: searches of the second, x3: copies of the third)
    N, Q, T, Tp, qc, qb, tK = run(S, x, L)
    om = S['om']
    lev = (
        amp(4 * N, S.get('x2', 2) * tK, om, rd)
        + S.get('x3', 0) * amp(N, tK, om, rd)
        + amp(16 * N, 2 * tK, 512, rd)
        + min(amp(N * N / 2, 2 * tK, 512, rd), amp(4 * sqrt(N), 2.5 * sqrt(N) * tK, 512, rd))
    )
    return (
        ((2 * P(x) + sqrt(qb - Q)) * P(-133 / 2) + sqrt(64 * P(S['n1'] - 256) * qb**3)) ** 2
        + 29 * qb**3 * P(-S['rp'])
        + col(Tp, 255, rd)
        + lev
    )


# free numbers: y, e, e2-e1, zeta, C, b, l, J, -lg delta, repeats of the approval test
def opt(S, x, L, rd, rt):
    f = lambda p: eng(S, x, L, rd, p, rt)
    v, p = min(
        (f(s), s)
        for s in (
            [P(c), *s[:4], g, s[4], s[5] - 1, 90, jj]
            for c in range(12, -84, -4)
            for s in ((0.8, 0.05, 0.06, 3, 1, 20), (0.55, 0.04, 0.25, 1, 0.3, 18), (0.3, 0.1, 0.3, 1, 0.5, 16))
            for g in ((0.25, P(-12), P(-24), P(-40)) if rt == 'key' else (0.25,))
            for jj in ((4, 24) if rt == 'ap' else (1,))
        )
    )
    for st in (4, 2, 1.4, 1.15, 1.4, 1.1, 1.04):
        go = True
        while go:
            go = False
            for i in [0, 1, 2, 3, 5, 6, 7, 8, (1, 3), (1, 2), 4] + [9] * (rt == 'ap'):
                for g in (st, 1 / st):
                    r = list(p)
                    if type(i) is tuple:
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
    return v, p


def best(S, x, L, rd, rts, M=0):
    o = []
    for rt, w in rts:
        S2 = dict(S, M=M, **w)
        v, p = opt(S2, x, L, rd, rt)
        eng(S2, x, L, rd, p, rt)
        o.append((v, MN[0]))
    return min(o)


LR = (('key', {}), ('read', {}))
AR = tuple(('ap', dict(l=l)) for l in (4096, 16384))


def tot(S, A, x, L, rd, na=44):  # 2^na approvals
    r = rest(S, x, L, rd)
    if r > 1:
        return r
    vl, ml = best(S, x, L, rd, LR)
    if not A:
        return r + vl
    N, Q, T, Tp, qc, qb, tK = run(S, x, L)
    t = T * (2 if rd == 'D' else 1)
    hop = (
        2 * sqrt(3 * P(na)) * (2 * t * P(-128) + P(8) * sqrt(t) * P(-160))
        + 4 * t * t * P(-256) * (P(na + 10) + P(34))
        + 128 * qb * qb * P(na - 256)
        + P(-80)
        + 3 * col(Tp, 480, rd)
        + t * t * P(-250)
    )
    va, ma = best(A, x, L, rd, AR)
    M = max(ma, ml)
    return (
        r
        + hop
        + min(
            vl + va,
            (best(S, x, L, rd, LR, M)[0] if ml < M else vl) + (best(A, x, L, rd, AR, M)[0] if ma < M else va) - M,
        )
    )


def lv(a):
    S, A, L, rd, s = a
    if s == 0:
        return r1(min(tot(S, A, z, L, rd) for z in (20, 30, 38)))
    lo, hi = 30, 65
    if tot(S, A, 36, L, rd) > s and tot(S, A, 30, L, rd) > s:
        return '-'
    for _ in range(10):
        m = (lo + hi) / 2
        lo, hi = (lo, m) if tot(S, A, m, L, rd) > s else (m, hi)
    return floor(lo * 100) / 100


B7 = [18] * 6 + [20]
QC = sum(P(b) for b in B7) + P(12)
mk = lambda ep, b, t, l, lb, ln, **w: dict(
    ep=[P(-e) for e in ep],
    b=b,
    l=l,
    t=t,
    io=len(b) - 2,
    lb=lb,
    d=480,
    om=496,
    ln=ln,
    qc=QC,
    gam=P(26),
    rp=235.9,
    n1=14.1,
    **w,
)
G = mk([119.5, 125, 119.7, 120.7, 115.6, 116, 111.5], B7, 40, 65536, 11, (2, 2), sk=8)
AP = mk([133.2, 125.4, 125.8], [0, 0, 0], 37, 0, 5, (2, -1))  # group proof, approval
GL = dict(G, ln=(2, 3), x3=2)
GP = dict(GL, x2=3)
AQ = dict(AP, n0=8192)
ld = lambda k, m, base=4 / 3: (
    lg(P(38) * base + k * P(25)),
    8,
    26 + lg(m),
    70 + lg(m),
)  # k more proofs a block, loads times m
ab = lambda nm, S, A, L: [('(a) ' + nm, S, None, L), ('(b) ' + nm, S, A, L)]
JOBS = {
    'base': ab('base', G, AP, ld(0, 1)),
    'lift': ab('lift, 64 proofs, loads +4%', GL, AP, ld(64, 1.04)),
    'piles': ab('32 piles, loads +1.5%', GP, AQ, ld(32, 1.015))
    + ab('32 piles, loads +2%', GP, AQ, ld(32, 1.02))
    + [('(a) three zero bits fewer', dict(GP, b=[15] * 6 + [17]), None, ld(32, 1.015))],
    'capped': ab('2^38 groups, loads +4%', GP, AQ, ld(32, 1.04, 1)),
    'wide': ab('64 piles, loads +6%', GP, AQ, ld(64, 1.06)),
}
if __name__ == '__main__':
    from multiprocessing import Pool

    with Pool() as p:
        for nm, S, A, L in JOBS[sys.argv[1]]:
            r = p.map(lv, [(S, A, L, rd, s) for s in (0.5, 2**-10, 2**-20, 0) for rd in 'RYMD'])
            print(nm, '|', ' | '.join(' '.join(map(str, r[4 * i : 4 * i + 4])) for i in range(4)), flush=True)
