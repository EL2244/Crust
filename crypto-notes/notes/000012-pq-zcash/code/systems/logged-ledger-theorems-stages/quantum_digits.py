#!/usr/bin/env python3
"""Figures for the quantum bound on the first stage of the logged design (Theorem S9.6).

Collision probabilities and collapsing advantages take the values of an ideal hash, by four bounds:
R, a cautious square-root value for collapsing; Y, a two-stage bound for a random function;
M, a sponge on an ideal permutation, at one call per unit of time; D (M2 in the notes), the same at two calls
per unit and one time for both stages.
Routes to a false group: key (Seek finds the witness key), read (the key is read from the proof);
for approvals: ap (Who looks the commitment up among the honest keys).
Usage: python3 quantum_digits.py [processes]"""

import sys
from math import ceil, expm1, floor, log, log1p, log2 as lg, pi, sqrt

P = lambda x: 2.0 ** max(min(x, 1000), -1070)
CAP, p0, READINGS = 512, P(-256), 'RYMD'


def col(c, s, rd):
    """Chance of a collision on s bits in time c."""
    if rd in 'MD':
        return 1.34 * P(3 * lg(c) + 3 * (rd == 'D') + lg(P(-s) + P(-CAP)))
    return P(lg(4 / 3) + 3 * lg(c) - s)


def clp(c1, c2, s, rd):
    """Collapsing gap on s bits, in time c1 before the measurement and c2 after it."""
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
# Estimated honest work (S3 of quantum-ledger-reductions-segments): lg groups, units per step, lg steps per group, lg
# steps of the reader.
LN, OC, LS, LT = 38 + lg(4 / 3), 8, 26, 70
QC = 6 * P(18) + P(20) + P(12)  # classical queries a group


def run(x, y):
    """2^x superposed queries beside 2^y other classical steps."""
    Y, N, Q = P(y), P(LN), P(x)
    T = Q + (N * P(LS) + P(40)) + Y
    Tp = T + P(LT)
    return N, Q, OC * T, OC * Tp, N * QC + Y, Q + N * P(22.5) + Y, OC * pi / 2 * P(128) + 5 * OC * Tp


def eng(S, x, y_, rd, par, rt, M=0):
    """Bound of one route at free numbers par, and its main term; the main term is raised to M if below it."""
    y, e, de, z, C, bb, l0, J, dl, md = par
    N, Q, T, Tp, qc, qb, tK = run(x, y_)
    ep, b, l, t, lb, d = (S[k] for k in ('ep', 'b', 'l', 't', 'lb', 'd'))
    io, Tc = len(b) - 2, 2 * T
    Lam2 = (2 * P(x) + sqrt(qc + 10 * N)) ** 2
    cube = 64 * p0 * qb**3
    dl = P(-max(dl, 9))
    jw = max(1, round(md)) if rt == 'ap' else 0
    kw = 1 - 0.75**jw if jw else 1
    nu = y / max(zip((v * P(-k) for v, k in zip(ep, b)), ep))[1]
    e1 = e + P(-10)
    e2 = e1 + de
    u0 = 1.63**-J
    F, G = J * J * l, J * l
    z0 = 1 - e2 - t * u0 - z - P(-9)
    fl = 3.55 * F / z + P(12) * (J + 2)
    if z0 < 0.004 or de < 0.002 or rt != 'read' and e > 3 * l0 or nu < P(40) or z / 2.25 / G > u0 / 1000:
        return 9e99, 0
    # energy
    a = [1 + sqrt(nu * v / (1 + l0)) for v in ep]
    eb = max(
        P(-k) * ((sqrt(v) + sqrt((1 + l0) / nu)) ** 2 + (rt == 'read' and i == io) / nu)
        for i, (v, k) in enumerate(zip(ep, b))
    )
    tg = (1.25 / sqrt(min(P(k) * eb / u for k, u in zip(b, a))) + 4) * Tc
    N0 = 16 if rt == 'ap' else N
    wd, wl = N0 * sum(a), N0 * sum((2 * (i + 1) + S['links']) * u for i, u in enumerate(a))
    v = 1.0274 * (Lam2 * eb + max(a) * cube) + wd * clp(2 * Tp, tg, d, rd) + wl * clp(2 * Tp, tg, 512, rd)
    mn = 1.002 * 1.0274 * Lam2 * eb / e / kw
    ps = (1.002 * v / kw + e * max(0, M - mn)) / e
    cut = (9 / 16 * (sqrt(nu) * log(36 / dl) / (sqrt(e2) - sqrt(e1)) + 16) + 2) * Tc
    weight = lambda v: z0 * -expm1(C * log1p(-bp(v))) * (1 - dl)

    def prog(ent, W, k=1, ft=Tp):  # Fill and Find after an entry of cost ent, weight 1/W
        te, t2 = ent + fl * sqrt(nu) * Tc, 12.7 * G / z * sqrt(nu) * Tc
        return (1.63 * J * lb * clp(te, t2, 512, rd) + k * col(te + ft, 512, rd)) / W

    if rt == 'ap':
        tW = jw * 4 * OC * pi / 2 * P(128) + 5 * Tp
        Ws = [(m, weight(v) / (1 + e / l0) * kw) for m, v in ((1, 1 / 16), (2, 0.25))]
        return ps + min(prog(2 * C * m * tW + cut, W) + dl / W for m, W in Ws), mn
    if rt == 'key':
        v = max(min(bb, 0.25), 1 / N)
        W = weight(v) / (1 + e / l0)
        return ps + prog(2 * C * sqrt((3 * v * N + 1) / 4) * S['seeks'] * tK + cut, W, 4, tK) + dl / W, mn
    yy = N * (1 + e / l0)
    v = max(min(bb, 0.25), 1 / yy)
    W = weight(v)
    return ps + prog(2 * C * sqrt((3 * v * yy + 1) / 4) * (cut + 2 * Tp), W) + C * v * yy * dl / W, mn


def rest(x, y, rd):
    """Block proofs and lookups, names, and the three finders that run Seek."""
    N, Q, T, Tp, qc, qb, tK = run(x, y)
    kappa = ((2 * Q + sqrt(qb - Q)) * P(-133 / 2) + sqrt(64 * p0 * P(13) * qb**3)) ** 2 + 29 * qb**3 * p0
    a = ceil(sqrt(N))
    lev = (
        4 * N * col(2 * tK, 8 * 62, rd)
        + 16 * N * col(2 * tK, 512, rd)
        + min(N * N / 2 * col(2 * tK, 512, rd), 4 * a * col((2.5 * a + 1) * tK, 512, rd))
    )
    return kappa + col(Tp, 255, rd) + lev


def opt(S, x, y, rd, rt, M):
    """Coordinate search over the free numbers (y, e, e2 - e1, zeta, C, b, l, J, -lg delta, copies of Who)."""
    f = lambda p: eng(S, x, y, rd, p, rt, M)[0]
    v, p = min(
        (f(s), s)
        for s in (
            [P(c), *s[:4], g, s[4], s[5], 90, j]
            for c in range(12, -84, -4)
            for s in ((0.8, 0.05, 0.06, 3, 1, 19), (0.55, 0.04, 0.25, 1, 0.3, 17), (0.3, 0.1, 0.3, 1, 0.5, 15))
            for g in ((0.25, P(-12), P(-24), P(-40)) if rt == 'key' else (0.25,))
            for j in ((4, 24) if rt == 'ap' else (1,))
        )
    )
    ix = [0, 1, 2, 3, 5, 6, 7, 8, (1, 3), (1, 2), 4] + [9] * (rt == 'ap')
    for st in (4, 2, 1.4, 1.15, 1.4, 1.1, 1.04):
        go = True
        while go:
            go = False
            for i in ix:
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
    return eng(S, x, y, rd, p, rt, M)


def mk(ep, b, t, lb, links, **w):
    """Round errors in bits, grinding bits, columns read, links of a chain; round i has 2i + links links; 60-byte digests."""
    return dict(ep=[P(-e) for e in ep], b=b, t=t, lb=lb, links=links, d=480, **w)


ERR, ZERO = [119.5, 125, 119.7, 120.7, 115.6, 116, 111.5], [18] * 6 + [20]
# The bound only needs upper bounds on sizes. Its condition on the number of columns is easier to meet for longer
# tables, so total() charges 4,096 or 16,384 columns for the approval's 1,024.
OCTET = mk(ERR, ZERO, 40, 11, 2, l=65536, seeks=8)
SINGLE = mk(ERR, ZERO, 40, 11, -1, l=65536, seeks=1)
APPROVAL = mk([133.2, 125.4, 125.8], [0, 0, 0], 37, 5, -1)


def total(x, rd, S=OCTET, A=None, y=0, na=44, routes=('key', 'read')):
    """Supply bound; with an approval type A the theft bound at 2^na approvals."""
    r = rest(x, y, rd)
    if r > 1:
        return r
    group = lambda M=0: min(opt(S, x, y, rd, rt, M) for rt in routes)
    vl, ml = group()
    if not A:
        return r + vl
    appr = lambda M=0: min(opt(dict(A, l=l), x, y, rd, 'ap', M) for l in (4096, 16384))
    N, Q, T, Tp, qc, qb, tK = run(x, y)
    t = T * (2 if rd == 'D' else 1)
    hop = (
        2 * sqrt(3 * P(na)) * (2 * t * P(-128) + P(8) * sqrt(t) * P(-160))
        + 4 * t * t * p0 * (P(na + 10) + P(34))
        + 128 * qb * qb * P(na - 256)
        + P(-80)
        + 3 * col(Tp, 480, rd)
        + t * t * P(-250)
    )
    va, ma = appr()
    M = max(ma, ml)  # one main term serves both types
    v = min(vl + va, (group(M)[0] if ml < M else vl) + (appr(M)[0] if ma < M else va) - M)
    return r + v + hop


def cell(a):
    """lg q at which the bound meets s; s = 0 gives lg of the floor, rounded up."""
    k, rd, s = a
    if s == 0:
        return ceil(10 * lg(min(total(z, rd, **k) for z in (20, 30, 38)))) / 10
    if all(total(z, rd, **k) > s for z in (30, 36, 44, 50)):
        return '-'
    lo, hi = 30, 65
    for _ in range(10):
        m = (lo + hi) / 2
        lo, hi = (lo, m) if total(m, rd, **k) > s else (m, hi)
    return floor(lo * 100) / 100


def mixed(a):
    """lg of the most other classical work beside 2^60 queries at 1/2."""
    k, rd = a
    lo, hi = 64, 82
    for _ in range(8):
        y = (lo + hi) / 2
        lo, hi = (lo, y) if total(60, rd, y=y, **k) > 0.5 else (y, hi)
    return int(lo * 10) / 10


T_ = dict(A=APPROVAL)
ROWS = [
    ('supply, no approval timed', {}),
    ('supply, one group a stub', dict(S=SINGLE)),
    ('supply, no read', dict(routes=('key',))),
    ('supply, 2^44 approvals of 2^18 steps', dict(y=62)),
    ('supply, 2^53 approvals of 2^18 steps', dict(y=71)),
    ('supply, scans of 2^68', dict(y=68)),
    ('supply, scans of 2^78', dict(y=78)),
    ('supply, classical work of 2^78.7', dict(y=78.7)),
    ('theft, 2^44 approvals, untimed', T_),
    ('theft, 2^44 approvals of 2^18 steps', dict(T_, y=62)),
    ('theft, 2^53 approvals of 2^18 steps', dict(T_, y=71, na=53)),
    ('theft, scans of 2^78', dict(T_, y=78)),
    ('theft, approvals with 0, 6, 6 grinding bits', dict(A=dict(APPROVAL, b=[0, 6, 6]))),
]

if __name__ == '__main__':
    from multiprocessing import Pool

    with Pool(int(sys.argv[1]) if len(sys.argv) > 1 else None) as p:
        print('lg q at 1/2 | 2^-10 | 2^-20 | lg floor; readings', *READINGS)
        for nm, k in ROWS:
            o = p.map(cell, [(k, rd, s) for s in (0.5, 2**-10, 2**-20, 0) for rd in READINGS], 1)
            print(nm + ':', ' | '.join(' '.join(map(str, o[i : i + 4])) for i in range(0, 16, 4)), flush=True)
        for nm, k in (('supply', {}), ('theft', T_)):
            print(
                'lg classical work beside 2^60 queries at 1/2,',
                nm + ':',
                *p.map(mixed, [(k, rd) for rd in READINGS], 1),
            )
