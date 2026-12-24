"""The cost model of Rime under two counts beside a joint term: tables at one rate, their damped error, and the search over widths, shares and signs."""
import json
from functools import lru_cache
from itertools import product
from math import ceil, comb, exp, log, log2, pi, sqrt
from pathlib import Path

import numpy as np
from scipy.interpolate import RegularGridInterpolator
from scipy.optimize import brentq, lsq_linear, minimize
from scipy.special import gammaln, ndtr, ndtri

import _rime_capped as RC
from _capped_noise import edges, mass
from _rime_capped import G2, LN2, NS, SAMPLES, a1_of, hints, levels, omega, parts, passing, pz, q, rip, schedule, widen

import _rime_levers as RL
from _rime_levers import allowed, picked

here = Path(__file__).resolve().parent
# ---- tables: the least damped error at a shift B and the rate exp(-lm), by bounded least squares on Hermite coefficients ----
def moments(B, J):
    """row j, cell k: the integral over the cell of phi(theta) h_j(theta + B)"""
    x = np.clip(edges, -40, 40); h = [np.ones_like(x), x]
    for i in range(1, J): h.append((x*h[i] - sqrt(i)*h[i-1])/sqrt(i+1))
    ph = np.exp(-x*x/2)/sqrt(2*pi); F = [None] + [-ph*h[i-1]/sqrt(i) for i in range(1, J+1)]; d = np.array([mass(edges[:-1], edges[1:])] + [np.diff(F[i]) for i in range(1, J+1)])
    j = np.arange(J+1); C = np.tril(np.exp(np.where(j[:, None] >= j, gammaln(j[:, None]+1)/2 - gammaln(j+1)/2 - gammaln(np.maximum(j[:, None]-j, 0)+1) + (j[:, None]-j)*log(B), -700)))
    return C @ d
def solve(B, v, lm, cap=1.2):
    J = min(40, int(44/-log2(v)) + 14); p = exp(-lm); w = mass(edges[:-1], edges[1:]); tg = mass(edges[:-1] + B, edges[1:] + B); m = moments(B, J)
    use = (w > 1e-22) & (np.arange(202) < 201); W0 = p*tg/w; hi = np.minimum(1, cap*W0); s = np.sqrt(tg[use])
    A = m[1:, use]*W0[use]/p/s*(v**(np.arange(1, J+1)/2))[:, None]; best = None
    for mu in (1e-4, 1e-6, 1e-8):
        big = 1e2; M = np.vstack([A, big*(w[use]*W0[use]/p/s)[None], mu*np.eye(use.sum())]); y = np.concatenate([np.zeros(J), [big], mu*s])
        r = lsq_linear(M, y, bounds=(0*s, np.maximum(hi[use]/W0[use]*s, 1e-300)), method="bvls", tol=1e-15, max_iter=2000)
        W = np.zeros(202); W[use] = np.clip(r.x/s*W0[use], 0, 1); W[(~use) & (edges[:-1] < 0)] = 1
        free = use & (W > 1e-6) & (W < hi*.98)
        W[free] *= 1 + (p - W @ w)/(W[free] @ w[free]); err = float(((A @ (W[use]/W0[use]*s))**2).sum())
        if best is None or err < best[0]: best = (err, W)
    return best[1], log2(best[0])
# ---- for the search: the same error read off a sweep of slopes ----
SW = json.loads((here/"_term_rivals_slopes.json").read_text()); BB, VV, LL, KK = SW["B"], SW["v"], np.arange(-84, -7, 2.0), np.arange(-0.2, 9.01, 0.05); A = np.zeros((len(BB), len(VV), len(KK)))
for i, b in enumerate(BB):
    for j, v in enumerate(VV):
        k = np.minimum.accumulate(np.array(SW["slope"][i][j])/1e3 + .02) - 1e-9*np.arange(len(LL)); A[i, j] = np.minimum(np.where(KK > k[0], LL[0] - (KK - k[0])/.075, np.interp(KK, k[::-1], LL[::-1])), log2(np.expm1(v*b*b)))
TAB = RegularGridInterpolator((np.log(BB), np.log(VV), KK), A, bounds_error=False, fill_value=None)
def chi2(B, v, lm):
    """log2 of the least damped chi^2 of a table with rate exp(-lm) at shift B"""
    B = np.asarray(B, float); k = np.clip((lm - B*B/2)/B, KK[0], KK[-1]); Bc = np.clip(B, BB[0], BB[-1])
    return TAB(np.stack(np.broadcast_arrays(np.log(Bc), np.log(np.clip(v, VV[0], VV[-1])), k), -1)) + 2*np.log2(B/Bc)
# ---- signs: the Fisher information of a unit normal plus k weighted signs of variance rho, at the best weights ----
ZG = np.linspace(-30, 30, 601)
atoms = lambda w: np.array([np.dot(s, w) for s in product((-1, 1), repeat=len(w))])
def fisher(at): r = ZG[None] - at[:, None]; p = np.exp(-r*r/2); return float(((p*r).mean(0)**2/(p.mean(0) + 1e-300)).sum()*.1/sqrt(2*pi))
def weights(k, rho): return (lambda x: np.abs(x)*sqrt(rho/(x @ x)))(min((minimize(lambda x: fisher(atoms(np.abs(x)*sqrt(rho/(x @ x)))), b**np.arange(k), method="Nelder-Mead") for b in (1.3, 2.0)), key=lambda r: r.fun).x)
RHO = (0, .25, .5, 1, 1.5, 2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 26)
INFO = {2: (1, .8002, .6683, .5077, .4173, .3646, .3110, .2858, .2722, .2660, .2735, .3043, .3509, .4553, .5035, .5183), 3: (1, .8001, .6673, .5030, .4057, .3421, .2676, .2267, .2007, .1833, .1635, .1544, .1501, .1462, .1386, .1359),
        4: (1, .8001, .6670, .5016, .4029, .3374, .2566, .2100, .1799, .1587, .1310, .1143, .1039, .0925, .0850, .0794), 5: (1, .8000, .6669, .5010, .4017, .3357, .2533, .2046, .1725, .1499, .1200, .1012, .0883, .0724, .0635, .0552),
        6: (1, .8000, .6668, .5007, .4012, .3349, .2521, .2025, .1698, .1464, .1156, .0960, .0824, .0651, .0547, .0452)}
_J = lru_cache(None)(lambda k, r: float(np.exp(np.interp(np.log(1 + r/50), np.log(1 + np.array(RHO)), np.log(INFO[k])))))
J = lambda k, rho: 1/(1 + rho) if k == 0 else _J(k, int(rho*50))
# ---- the loss of the step to ideal tests ----
ORD = ((128, 4), (181, 4), (181, 8), (256, 3), (256, 4), (256, 8), (362, 2), (362, 4), (362, 8), (512, 2), (512, 4), (512, 8), (1024, 8), (2048, 8), (4096, 16))
def nats(nu, lm, Q, Qa, lv, zeta, cases):
    """cases: pairs (h, damping). Flags are exact. A release costs the least of the table's bound and the cut's. Orders over 512 need tables capped at 1.02, which costs two bits."""
    x, _, p = lv; M = exp(lm); best = (1e9,); w = np.append(1, p) - np.append(p, 0); B = nu*np.sqrt(x/(1 - zeta))
    c2 = [(h, 2.0**chi2(B, v, lm)) for h, v in cases if v <= .8]
    ep = np.minimum(parts(nu*np.sqrt(x), lm, 2, zeta)[0], .5)
    for _ in range(2): ep = np.minimum(parts(nu*np.sqrt(x), lm + np.log1p(-ep), 2, zeta)[0], .5)      # a cut that keeps the rate 1/M
    for a, r in ORD:
        cut = -a*np.log1p(-ep); mg = np.minimum(np.exp(np.minimum(2*a*ep, 50))*parts(nu*np.sqrt(x), lm, a, zeta)[1], cut)
        rel = np.zeros_like(x)
        for h, v in cases:
            t = mg if v > .8 else np.minimum(cut, np.log1p((1.37 if a <= 512 else 5.5)*a*a/2*[c for hh, c in c2 if hh == h][0]) + np.where(a*np.sqrt([c for hh, c in c2 if hh == h][0]) > 1, 1e3, 0))
            rel = np.maximum(rel, h*t)
        rel = np.maximum.accumulate(rel)
        tau = np.geomspace(max(rel[2], 1e-300), max(rel[18], 2e-300), 36); ex = np.expm1(np.minimum(r*np.maximum(rel[None] - tau[:, None], 0), 300))
        t = Q*tau/a + Qa*(ex @ w/M)/(r*a); i = int(np.argmin(t))
        best = min(best, (t[i]/LN2 + 204/(a*(1 - 1/r)), a, r, tau[i]/a, 0))
    return best
def least_m(nu, Q, qa, L, lv, zeta, near, cases):
    f = lambda kap: log(nats(nu, kap*nu, Q, qa(kap*nu), lv, zeta, cases)[0]/L)
    lo, hi = (near - .12, near + .12) if near else (.6, 10.0)
    if near and not f(lo) > 0 > f(hi): lo, hi = .6, 10.0
    if hi == 10 and f(hi) > 0: return 99.0, (0,)*5
    kap = lo if lo == .6 and f(lo) < 0 else brentq(f, lo, hi, xtol=5e-3)
    return kap*nu, nats(nu, kap*nu, Q, qa(kap*nu), lv, zeta, cases)
def grids(T, va, vb, nb, eta, draws, vc=0):
    """vc: the variance on a centred row, which takes a grid of its own."""
    n0 = next(n for n in NS if 256*rip(vc - eta*vb, n) <= .25) if vc else 0; cnt, k = (1280, 256*rip(vc - eta*vb, n0)) if vc else (1536, 0)
    na = next(n for n in NS if cnt*rip(va, n) <= log(draws) - k and cnt*rip(va - eta*vb, n) <= log(16) - k); b1 = cnt/8*log2(16*na) + (32*log2(16*n0) if vc else 0); best = (0, b1, 0, 1, na, 0, 0)
    if not nb: return b1, 0, 1, (na,)
    v = vb*(1 - eta)*(va - vb)/(va - eta*vb)
    for n in NS:
        if n % na or n == na: continue
        keep = exp(-T*nb*rip(v, n))
        for z in (4.0, 4.4, 4.8):
            nd = ceil(2*z*sqrt(T*(va - vb))*n/(2*G2)); ok = keep*(1 - 2*ndtr(-z))**nb; b2 = nb*log2(nd)/8
            if ok/(b1 + b2) > best[0]: best = (ok/(b1 + b2), b1, b2, ok, na, n, nd)
    return best[1], best[2], best[3], best[4:]
DEF = dict(lim=8.05, m=1.0, div=1, diva=1, shares=0, n=None, nd=0, cx=0.0, sign=0.0, ks=(0,), hintgain=True, partial=True, attempts=False, coset=0, top=3, stages=(0, 1), zeta=2**-6,
           rhos1=(0, 2, 4, 7, 11, 16, 23, 32), rhos2=(0, 2, 4, 7, 11, 16, 23, 32), omega=True, filt=.969, losses=(1.0, 1.5, 2.0, 2.5), resp=3680, only=None, sure=None, v1=1.0, base=0, stock=False, flood=True, pick=(1, 1, 0), bare=False)      # coset = 256: a centred row and one fixed coefficient; bare: no term on that row
PAIRS = [(a1_of(x), x) for x in (1.40, 1.45, 1.475, 1.55, 1.62, 1.70, 1.8, 1.9, 2.0, 2.15, 2.3, 2.5, 2.65)]
@lru_cache(None)
def shapes(stage, coset):
    out = []
    if coset == 256:
        x = [(sa, sb, nb, sr, RL.fits(sa, sb, 0, sr, nb, 0, 256, log(65536), 0)) for sa in range(34000, 54001, 2000) for sb in range(17000, 28001, 1000) for nb in (130, 170, 205, 240) for sr in (55000, 60000, 65000)]
        return [y for y in x if y[4] >= .35] if stage else []
    for sa, sb, nb in ([(sa, sb, nb) for sa in range(30000, 50001, 2000) for sb in range(14000, 26001, 1000) for nb in (132, 168, 204, 240, 276) if sb < sa] if stage else [(h, h, 0) for h in range(19000, 31001, 500)]):
        for sr in ((60000, 70000) if coset else (0,)):
            ph = hints(sa, sb, nb/(1536 - coset), log(65536), 1536 - coset, round(2*coset*ndtr(-G2/sqrt(8500**2 + sr*sr + RC.S0**2)), 2)) if coset else hints(sa, sb, nb/1536, log(65536))
            if ph >= .4: out.append((sa, sb, nb, sr, ph))
    return out
def price(T, lq, **kw):
    o = dict(DEF, **kw); m, nd, stock = o["m"], o["nd"], o["stock"]; pairs, wide = ([(sqrt(20/3),)*2]*6, lambda L: 1) if stock else (PAIRS, widen); eta = .25 if o["partial"] and lq <= 27 and not o["attempts"] else 0
    Q0 = 2.0**lq*o["div"]*(1.05 if not o["attempts"] else 2e-3); kw0 = wide(1.8); hs = range(1, T + 1) if nd else (1,)
    def geom(sa, sb, nb, sr, s1, r1, r2):
        v1 = s1*s1/(T + r1); vb = sb*sb/(T + r2); t2 = r2*vb; va = (sa*sa - t2)/T; vc = (sr*sr - t2*(not o["bare"]))/T if sr else 0
        return v1, va, vb, vc, t2
    def shift(g, nb, sr, k1, k2, r1, r2, k, Q, pair, ns=4):
        v1, va, vb, vc, t2 = g; a1, a2 = pair[0]*k, pair[1]*k; cs = o["coset"]; nA = 1536 - nb - cs
        sub = [(1280/v1, r1, k1), (nA/va, t2/va, k2)] + ([(nb/vb, t2/vb, k2)] if nb else []) + ([(cs/vc, t2/vc*(not o["bare"]), k2)] if cs else [])
        f1 = f2 = 1; u1 = u2 = 0
        if eta:
            gain = lambda r: 1 + r if o["hintgain"] and not o["sign"] else 1
            P1 = 1/(v1*gain(r1)); P2 = sum(u/gain(r) for u, r, _ in sub[1:])/1536; pk = 1/(vb*gain(t2/vb))
            u1, u2 = 1/(P1*49*m*a1*a1*(Q*(1 + 5/sqrt(Q)) + 160*ns/eta)), 1/(P2*49*m*a2*a2*(Q*(1 + 18/sqrt(Q)) + 160*ns/eta*pk/P2))
            f1, f2 = ((1 - min(r, .99))**2/(1 - min(r, .99)**2/r) for r in (u1, u2))
        e = [u*(a1*a1*f1 if i == 0 else a2*a2*f2) for i, (u, r, kk) in enumerate(sub)]; tot = sum(e)
        if min(u1, u2) > 1.02: return 0, 0, 0, u1, u2, (), 0, 0
        w1 = e[0]/tot; w2 = 1 - w1; R = sum(u for u, r, _ in sub[1:])/1536; extra = nb*(1/vb - 1/va)/1536/R if nb else 0
        sd = sqrt(.976*(w1*w1/5 + w2*w2/6)/128 + ((w2*extra)**2*2*(1 - nb/1536)/nb if nb else 0))
        rows = 1/6
        if cs == 256:      # five rows with refined places, and one wide row
            r5, r0 = (256 - nb/5)/va + nb/5/vb, 256/vc; rows = (5*r5*r5 + r0*r0)/(5*r5 + r0)**2
            sd = sqrt(.976*(w1*w1/5 + w2*w2*rows)/128 + w2*w2*2*((1280 - nb)*(1/va - r5/256)**2 + nb*(1/vb - r5/256)**2)/(5*r5 + r0)**2)
        cases = []
        for h in hs:
            left = (nd - min(h - 1, nd))/nd if nd else 1
            if o["sure"] and h > 1:
                wa, wb = 1/(h*va + t2*left), 1/(h*vb + t2*left); z2 = a2*a2*f2
                uni, onI = e[0]/(h + r1*left) + 1536*z2*wa, nb*z2*(wb - wa)
                cases.append((h, (o["sure"][0]*(1 + o["cx"]*(h - 1))*uni + o["sure"][1]*h*onI)/tot))
            else: cases.append((h, o["v1"]*(1 + o["cx"]*(h - 1))*sum(x/tot*(J(kk, r) if not nd else 1/(h + r*left)) for x, (u, r, kk) in zip(e, sub))))
        return sqrt((49 - (cs == 256))*m*tot), sd, sqrt((.77 if stock else 2)*(w1*w1/1280 + w2*w2*rows/256)), u1, u2, tuple(cases), w1, extra
    lerr = -(log2(Q0) + 8.2 - 2*log2(max(o["losses"])*.693))
    pre = []
    for stage in o["stages"]:
        pub = []
        for sa, sb, nb, sr, ph in shapes(stage, o["coset"]):
            R = ((1536 - nb)/sa**2 + nb/sb**2) if o["coset"] < 256 else (1280 - nb)/sa**2 + nb/sb**2 + 256/sr**2; pub.append((R, -ph, sa, sb, nb, sr))
        keepers, top = [], 0
        for R, ph, *x in sorted(pub):
            if -ph > top*(1.0 if not stage else .97): top = max(top, -ph); keepers.append((*x, -ph))
        for sa, sb, nb, sr, ph in keepers:
            for r2 in o["rhos2"]:
                if nd and r2 > nd*1.01: continue
                for s1 in range(108000 if stock else 116000, 144001, 4000):
                    c = ph*(pz(s1)**830*pz(np.hypot(s1, 20000))**450 if sr else pz(s1)**1280) - .005
                    if o["coset"] == 256: c = picked(ph, o["pick"][2])*pz(s1)**1024*pz(np.hypot(s1, 41400))**256 - .005
                    if c < .35: continue
                    for r1 in o["rhos1"]:
                        if nd and r1 > nd*1.01 or (r1 == 0 and r2 == 0): continue
                        g = geom(sa, sb, nb, sr, s1, r1, r2)
                        if g[1] <= g[2]*(1 if nb else 0) or (sr and g[3] <= 0): continue
                        pre.append((sa, sb, nb, sr, s1, r1, r2, c, g))
    sc = []
    KS = [(a, b) for a in o["ks"] for b in o["ks"] if abs(a - b) <= 1] if o["sign"] else [(0, 0)]
    G = {}
    for sa, sb, nb, sr, s1, r1, r2, c, g in pre:
        key = (sa, sb, nb, r2, sr)
        if key not in G: G[key] = grids(T, g[1], g[2], nb, eta, 8, g[3]*(o["coset"] == 256))
        b1, b2, ok, gr = G[key]; b1 -= o["coset"] % 256*(b1/192 - 4)/8
        nu, sd, sk, u1, u2, cases, w1, ex, pr = min(shift(g, nb, sr, 0, 0, r1, r2, kw0, Q0/c, p) + (p,) for p in (pairs[2], pairs[5]))
        for k1, k2 in KS:
            if (r1 == 0 and k1 != k2) or (r2 == 0 and k2 != k1): continue
            if o["sign"]: cases = shift(g, nb, sr, k1, k2, r1, r2, kw0, Q0/c, pr)[5]
            term = o["sign"]*(k1*1280*(r1 > 0) + k2*(1536 - 256*o["bare"])*(r2 > 0)) + o["base"]
            sc.append([nu*(1 + 1.8*sd + .5*sk), max(v*h**.15 for h, v in cases) if cases else 0, (b1 + b2)/ok/c, (o["resp"] + term)/c, len(sc), (sa, sb, nb, sr, s1, r1, r2, c, g, b1, b2, ok, gr, k1, k2, term)])
    B = np.array([x[0] for x in sc]); V = np.array([x[1] for x in sc]); lo, hi = np.zeros(len(sc)) + .3, np.zeros(len(sc)) + 9
    for _ in range(14):
        mid = (lo + hi)/2; big = chi2(np.maximum(B, 1e-4), np.minimum(V, .8), mid*np.maximum(B, 1e-4)) > lerr; lo, hi = np.where(big, mid, lo), np.where(big, hi, mid)
    val = 1.3*np.array([x[2] for x in sc])*np.exp(np.minimum(T*hi*B, 40)) + np.array([x[3] for x in sc]); val[V > .8] = 1e30
    best = None; zs = [-ndtri(.1/o["shares"])] if o["shares"] else (1.3, 1.9) if stock else (1.0, 1.6); picks = []
    for part in (V > 0, V == 0)[:1 + o["flood"]]:      # forms that flood on the screen (V = 0) are picked apart, since the full price floods more forms than the screen
        seen = set()
        for i in np.argsort(np.where(part, val, np.inf))[:part.sum()]:
            x = sc[i][5]; key = (x[5], x[6], x[2] > 0, x[13], x[14])
            if key in seen: continue
            seen.add(key); picks.append(x)
            if len(seen) >= o["top"]: break
    near = 0
    for x in picks:
        sa, sb, nb, sr, s1, r1, r2, c, g, b1, b2, ok, gr, k1, k2, term = x
        for L, z, ns in product(o["losses"], zs, (2, 4) if eta and lq < 23 else (4,)):
            A_, rel = 30.0, 1/c; last = A_; lm0 = 0
            for it in range(8 if o["attempts"] else 3):
                Q = (2.0**lq/A_/o["diva"] if o["attempts"] else 2.0**lq)*o["div"]*rel*(1 if o["attempts"] else 1.02); k = wide(.02)
                nu, sd, sk, u1, u2, cases, w1, ex, pr = min(shift(g, nb, sr, k1, k2, r1, r2, k, Q, p, ns) + (p,) for p in set(pairs)); lm, info, n, Lt, pp = 0.0, (0,)*5, 0, .02, 1
                if nu:
                    k = wide(L); nu, sd, sk, u1, u2, cases, w1, ex, pr = min(shift(g, nb, sr, k1, k2, r1, r2, k, Q, p, ns) + (p,) for p in set(pairs))
                    n, Lt, pp = o["n"] if o["n"] is not None else min(10**9, SAMPLES(T, lq)*(10 if stock else 1)), L, 1 if o["shares"] else passing(z, sk, .28*sd); left = L + log2(pp) - .0125
                    base = lambda l: exp(T*l)/(ok*o["filt"]*c); over = 1.3 if it == 0 else last/base(lm0); chi = round(min(100, 60/max(w1, 1 - w1))); om = round(chi*(1.13 + z*sk), 1)
                    if o["omega"] and nb and not sr:
                        xx = [sqrt(g[1]), sqrt(g[2]), nb] + [0]*9 + [sqrt(g[0])]
                        chi, om = omega(stock, T, xx, [a/sqrt(1 - min(r, .99)**2/r) if r else a for a, r in zip(pr, (u1, u2))], (min(u1, .99), min(u2, .99)), z*sk)
                    elif o["omega"] and o["coset"] == 256:      # stock rows, with no partial test
                        xx = dict(nc=0, wide=256, sa=sqrt(g[1]), sb=sqrt(g[2]), sc=0, sr=sqrt(g[3]), nb=nb, s1=sqrt(g[0]), R0=((1280 - nb)/g[1] + nb/g[2] + 256/g[3])/1536)
                        chi, om = RL.omega(stock, xx, list(pr), (0, 0), z*sk)
                    elif o["omega"]: chi, om = (70, 85.3) if stock else (120, round(120*1.165 + 120*z*sk + .2, 1))
                    qa = lambda l: Q/o["div"]*o["diva"]/rel*over*base(l)*4.0*o["pick"][1]/o["pick"][0]
                    lv = levels(round(1 + z*sk + .28*sd, 3), round(sd, 4), n, chi, om, ceil(log2(Q/rel*A_*4*o["diva"]*o["pick"][1])) if o["omega"] else 54)
                    lm, info = least_m(nu, Q, qa, left, lv, o["zeta"], near, cases) if left > .1 else (99, 0)
                    if T*lm > 19: break
                    near = lm/nu
                lm0 = lm; s = schedule(ok*o["filt"]*exp(-T*lm), c, ns, b1 + b2, o["resp"] + term, 224, o["lim"], 1); last, rel = s[2], s[3]; A_ = sqrt(A_*last) if o["attempts"] else last
            else:
                dealer = rel*(192*log2(q/sqrt(max(g[4], 1)/max(nd, 1))*.62) + 3680 + 96)/1e3 if nd else 0
                if (best is None or s[0]/1e3 < best["kB"]) and allowed(lm)[2] >= o["pick"][2]:
                    best = dict(kB=s[0]/1e3, att=s[2], rounds=s[1], K=s[4], ns=s[5], rel=s[3], lnM=lm, nu=nu, slope=lm/nu if nu else 0, L=Lt, a=info[1], s1=s1, sa=sa, sb=sb, nb=nb, sr=sr, r1=r1, r2=r2, k=(k1, k2), term=term*s[3]/1e3,
                                v=max(v for h, v in cases) if cases else 0, c=c, keep=ok, bytes=b1 + b2, ups=(round(min(u1, .99), 3), round(min(u2, .99), 3)), pair=(round(pr[0]*k, 2), round(pr[1]*k, 3)), dealer=dealer, lQ=log2(Q), grid=gr, lv=lv if nu else None, Q=Q, Qa=qa(lm) if nu else 0, left=left if nu else 0, R=info[2], g0=info[3], cases=cases, g=[round(sqrt(y)) for y in g])
    return best
show = lambda r: "-" if r is None else "%.4g kB (att %.4g, term %.0f kB k%s, rho %g,%g, v %.3f, nu %.4f slope %.2f, L %.1f a %d, s1 %d sa %d sb %d nb %d, c %.2f, B/att %.0f, ups %s, pair %s, lQ %.1f, dealer %.1f, r %.1f)" % (
    r["kB"], r["att"], r["term"], r["k"], r["r1"], r["r2"], r["v"], r["nu"], r["slope"], r["L"], r["a"], r["s1"], r["sa"], r["sb"], r["nb"], r["c"], r["bytes"], r["ups"], r["pair"], r["lQ"], r["dealer"], r["rounds"])
REST = {(4, 7): 1.699, (5, 9): 1.853, (6, 11): 1.974, (7, 13): 2.075, (9, 17): 2.235, (7, 10): 1.86, (13, 25): 2.456, (17, 25): 2.40, (14, 20): 2.2}
ANGLE = {(4, 7): .045, (5, 9): .034, (6, 11): .025, (7, 13): .021}
def job(kind, T, N, cap, coset=0, stock=0, **more):
    """cap: log2 of the signatures, or 0 for a proof that covers 2^44 attempts."""
    k = dict(attempts=not cap, coset=coset)
    if N > T: k.update(m=2.21 if coset and N == 25 and T == 17 else REST[T, N], shares=N*comb(N - 1, T - 1), n=10**8 if N < 10 else 10**7 if N <= 13 else 0, omega=None)
    if kind.startswith("dealt"): k.update(nd=N - T, diva=1.5, partial=False, rhos1=(0, 1, 2, 3, 4, 5, 6, 8, 11), rhos2=(1, 2, 3, 4, 5, 6, 8, 11), top=5, **(dict(cx=ANGLE[T, N], sure=(1.41, 1.25)) if kind == "dealt, sure" else dict(cx=.1 if N < 17 else .02)))
    else:
        if N > T: k.update(div=N - T + 1, diva=N - T + 1)
        if kind != "free": k.update(ks=(2, 3, 4, 5, 6), rhos1=(0, 4, 7, 11, 16), rhos2=(4, 7, 11, 16, 23), v1=1.05, sign={"transfers": (T - 1)/2*55/8*8/7, "modules": 28.0, "ring": 20.5, "silent": 7.5}[kind], base=1.9e6*(T - 1)/2048*(kind == "transfers"))
        if kind == "transfers": k.update(ks=(2, 3, 4, 5), rhos1=(0, 2, 4, 7, 11), rhos2=(4, 7, 11, 16))
    if stock: k.update(stock=True, partial=False, filt=.972, losses=(stock,))
    return price(T, cap or 44, **dict(k, **more))
