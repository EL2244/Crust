#!/usr/bin/env python3
"""integer_certificate.py [rows]: eps_1, eps_gamma and the query error of every layer of layers.json (with rows: a short list of layers, with all terms) in integers only.
A number is (m, e) = m 2^e with m cut to 96 bits, upward for bounds and downward for divisors. bounds.py only hints rho, eps', eps'', cap."""
import json, sys, collections
from math import log2, floor, comb, prod
from multiprocessing import Pool
import bounds
def U(m, e=0):
    s = m.bit_length() - 96
    return ((m >> s) + 1, e + s) if s > 0 else (m, e)
def D(m, e=0):
    s = m.bit_length() - 96
    return (m >> s, e + s) if s > 0 else (m, e)
mu = lambda a, b: U(a[0] * b[0], a[1] + b[1]); md = lambda a, b: D(a[0] * b[0], a[1] + b[1])
du = lambda a, b: U((a[0] << 200) // b[0] + 1, a[1] - b[1] - 200); dd = lambda a, b: D((a[0] << 200) // b[0], a[1] - b[1] - 200)
def ad(a, b):
    if not a[0]: return b
    if not b[0]: return a
    if a[1] + a[0].bit_length() < b[1] + b[0].bit_length(): a, b = b, a
    s = a[1] - 100 - b[1]                       # put both on the grid 2^(a.e-100)
    return U((a[0] << 100) + ((b[0] >> s) + 1 if s > 0 else b[0] << -s), a[1] - 100)
def le(a, b):
    x, y = a[1] + a[0].bit_length(), b[1] + b[0].bit_length()
    if x != y: return x < y
    e = min(a[1], b[1]); return a[0] << a[1] - e <= b[0] << b[1] - e
mn = lambda a, b: a if le(a, b) else b
def pw(a, t):
    r = (1, 0)
    while t:
        if t & 1: r = mu(r, a)
        a = mu(a, a); t >>= 1
    return r
dy = lambda b: (int(2.0**(b - floor(b) + 40)) - 1, floor(b) - 40)      # a dyadic number just below 2^b
bits = lambda a: -(log2(a[0]) + a[1])
SHOW = {(624, 904, 691), (233, 326, 249), (448, 609, 440), (1165, 2582, 804)}
def run(x):
    n, k, L, s, A, c, l, wp, kind = (x[t] for t in 'n k L s A c l wp kind'.split()); d = k - 1; Ab = A - d; Q = 1 << L; lK = L * c; lA = x['lA']
    sh = bounds.Sh(n, k, L, s, A); o = bounds.prep(sh, bits(x['tg']), x['r0'], x['cp'])
    h = bounds.eps1(sh, bounds.Law(kind, L, c, l, lA if kind == 'strata' else lA[0], wp, kind != 'long', wp == 0, kind != 'long'), o, x['step'])
    rho = h[1]; e1, e2 = dy(h[4]), dy(h[5]); z = (n, -L * s); w0 = ad(ad((1, 0), z), mu(z, z)); cap = w0 if h[6] >= 0 else e1 if h[6] == h[4] else dy(h[6])
    assert n <= Q**s and rho <= Ab and le(e1, cap) and le(cap, w0)
    fu, fd, ff, nu_ = [(1, 0)], [(1, 0)], [(1, 0)], [(1, 0)]
    for i in range(1, A + 1): fu.append(mu(fu[-1], (i, 0))); fd.append(md(fd[-1], (i, 0))); ff.append(mu(ff[-1], (n - i + 1, 0))); nu_.append(mu(nu_[-1], (n, 0)))
    Cn = [du(ff[d + j], fd[d + j]) for j in range(Ab + 1)]; Cd = lambda a, b: dd(fd[a], mu(fu[b], fu[a - b])); q1 = du((Q, 0), (Q - 1, 0))
    de = (wp - 1 if wp else 1, -lK); tot = U(sum(1 << t for t in lA)); cnt = collections.Counter(lA)
    def col(m, y):
        y = ad(de, y)
        if kind == 'iid':
            p = (1, 0)
            for t in range(l): p = mu(p, ad((m + c * t, -lA[0]), y))
            return p
        p = pw(du(ad((m, 0), mu(y, tot)), (l, 0)), l); return (p[0], p[1] - sum(lA))
    def Ep(j):                                   # packed rows
        if kind == 'iid': return col(j, (1, -lK))
        p = (1, 0)
        for t, v in cnt.items(): p = mu(p, pw(ad((j, -t), (wp, -lK)), v))
        return p
    wu = [du(mu(w0, nu_[u]), fd[u]) for u in range(rho)]; a = []
    for i in range(rho):
        t = (0, 0)
        for u in range(rho - i):
            b = None
            for j in range(min(2 * i + 1, Ab - u), max(i, min(2 * i + 1, Ab - u) - x['tj']), -1):
                g = 2 * i + 1 - j; v = du(Cn[j], Cd(A - u, d + j))
                if g: v = mu(v, (q1[0], q1[1] + L * g))
                b = mn(b, v) if b else v
            t = ad(t, mu(b, mn(cap, (wu[u][0], wu[u][1] - L * s * (i + u)))))
        a.append(t)
    if c >= rho:
        t = (0, 0)
        for v in a: t = ad(t, v)
        P = mu(mu(t, t), col(d + 2 * rho - 2, (0, 0)))
    else:
        om = du((w0[0], w0[1] - s * lK), cap); assert le(om, (1, 0)); P = (0, 0)
        for m in range(2 * rho - 1):
            t = (0, 0)
            for i in range(max(0, m - rho + 1), min(rho - 1, m) + 1): t = ad(t, mu(a[i], a[m - i]))
            P = ad(P, mu(t, col(d + m, om)))
    S = (0, 0); ka = 2 * c * c - 2 * c; E = {}
    for v in range(min(rho - 1, Ab - 2) + 1):
        t = mu(mu(mu(q1, q1), col(v, (0, 0))), du(Cn[v + 2], Cd(A - v - 2, d))); t = (t[0], t[1] + 2 * v * L)
        for j in ({min(2 * v + ka + 1, Ab - i) for i in range(3)} if x['step'] else ()):
            if j < v + 2: continue
            if j not in E: E[j] = mu(mu(Ep(j), pw(q1, l + 2)), Cn[j])
            y = du(mu(E[j], ((l + 1) * (v + 2), L * max(v, 3 * v - j + ka + 1))), Cd(A - v - 2, Ab - j)); t = mn(t, y)
        S = ad(S, (t[0], t[1] - s * v * L))
    p1 = ad(du(P, md(e1, e1)), du(S, e2))
    if kind == 'long': p1 = ad(p1, (2, -(lK // 2)))
    t = du(Cn[rho], Cd(A - rho, d)); pg = ad(ad((t[0], t[1] - s * rho * L), ad(e1, e2)), (w0[0], w0[1] - s * L * min(x['r0'] + 1, x['cp'])))
    q, st = x['q'], x['st']                       # st: [n0] distinct points, or sizes whose product divides ((A-1)/q)^q, or (A-1)^q if iid
    a_, b_ = (comb(A - 1, q), comb(st[0], q)) if x['qk'] == 'distinct' else ((A - 1)**q, prod(st) * (1 if x['qk'] == 'iid' else q**q))
    row = ' '.join(map(str, ('row', {u: x[u] for u in 'grp n k L s c l wp A r0 cp q qk'.split()}, 'r', rho - 1, "bits of eps', eps'', cap, eps_1, eps_gamma, points; allowed", *('%.1f' % bits(u) for u in (e1, e2, cap, p1, pg, du(U(a_), D(b_)), x['t1'], x['tg'], x['tq']))))) if (k, A, c * l) in SHOW else ''
    return x['grp'], k, rho, le(p1, x['t1']), le(pg, x['tg']), bits(p1) - bits(x['t1']), a_ << -x['tq'][1] <= b_ * x['tq'][0], c * l / k, A / k, row
R = json.load(open('layers.json'))
if len(sys.argv) > 1: R = [x for x in R if (x['k'], x['A'], x['c'] * x['l']) in SHOW and x['wp'] in (0, 114, 46, 44)]
for x in R: x['t1'], x['tg'] = tuple(x['t1']), tuple(x['tg'])
R.sort(key=lambda x: x['k'] - x['A']); G = collections.defaultdict(list)
with Pool() as P:
    for r in P.imap(run, R, 1):
        G[r[0]].append(r)
        if r[9]: print(r[9], flush=True)
        if not (r[3] and r[4] and r[6]): print('MISS', r, flush=True)
assert R and all(r[3] and r[4] and r[6] for v in G.values() for r in v), 'MISS'
for g in sorted(G): v = G[g]; print('group', g, 'layers', len(v), 'eps_1 ok', sum(x[3] for x in v), 'eps_gamma ok', sum(x[4] for x in v), 'points ok', sum(x[6] for x in v), *('%s %.2f-%.2f' % (t, min(x[i] for x in v), max(x[i] for x in v)) for t, i in (('margin bits', 5), ('k', 1), ('e/k', 7), ('A/k', 8))))
