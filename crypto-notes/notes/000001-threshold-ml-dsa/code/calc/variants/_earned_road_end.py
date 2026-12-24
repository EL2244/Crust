"""Hooks for _earned_nearer.py that free the tails of the shift, and the rows of the ladder in earned_nearer_road_end.py."""
from functools import lru_cache
from itertools import product
from math import log, pi, sqrt

import numpy as np
from scipy.special import erfcx, gammaln, ndtri

import _earned_nearer as NR
import _rime_earned as RE

KEY = ((.7, .45), 222.1)
def typical(check, bits, mean, sd, n, chi, om, lp, ad, lu):
    """The true tail over challenges and sets, for a rest of mean length."""
    return RE.levels(1.0, sd, 0, chi, om, lp, admit=ad, lu=lu)
def flat(check, bits, mean, sd, n, chi, om, lp, ad, lu):
    """Each shift has its mean length."""
    return 1 + 1e-7*np.arange(31), np.zeros(30), np.zeros(30)
STEPS = {"none": dict(check="none", filters=RE.FILTERS[1:4], admit=(.96,)),
         "all norms": dict(check="true", filters=RE.FILTERS[:2], admit=(.987,)),
         "mean norm": dict(check="true", sets=1, filters=RE.FILTERS[:2], admit=(.987,), tails=typical),
         "flat": dict(check="true", sets=1, filters=RE.FILTERS[:1], admit=(1.0,), tails=flat),
         "flat, 60 rounds": dict(check="true", sets=1, filters=RE.FILTERS[:1], admit=(1.0,), tails=flat, lim=60)}
def row(step, m0, lost, key=KEY, **more):
    r = NR.price(87, 17, 25, 44, ((key[0], lost),), key[1], m0=m0, wide=320, **dict(STEPS[step], **more))
    return {k: v for k, v in r.items() if k != "at"}
# ---- the bound: Psi_a on the forced deficit, its envelope over rates, and the mean over keys ----
LN2, mills = log(2), lambda x: sqrt(pi/2)*erfcx(x/sqrt(2))
def forced(nu, k, a):
    """E[(e^(-a Th) - 1 + a (1 - e^(-Th))) 1(Th > 0)] for Th = nu (N - k)."""
    return np.maximum(np.exp(-k*k/2)/sqrt(2*pi)*(mills(k + a*nu) - mills(k) + a*(mills(k) - mills(k + nu))), 0)
K = np.concatenate([np.arange(-10.5, 4, .1), np.arange(4, 9, .004), np.arange(9, 14.01, .1)])
@lru_cache(8)
def table(nubar, a):
    nu = np.concatenate([nubar*np.geomspace(.003, .6, 60), nubar*np.geomspace(.6, 1.7, 90)[1:], np.geomspace(1.7*nubar, 21, 90)[1:]])
    return nu, np.log1p(forced(nu[:, None], K, a))
def line(nubar, a, mu):
    """kappa and ln A with sup_lam e^(-lam) (1 - mu ln(1 + g)) <= A e^(-kappa nu) for all nu. At lam = nu k + nu^2 / 2, g rises with nu and falls with k, so each cell of the grid is read on its safe side."""
    nu, g = table(nubar, a); left = 1 - mu*g[:, 1:]; pay = np.where(left > 0, -np.log(np.maximum(left, 1e-300)), np.inf); pay[:, -1] = 0
    env = (nu[:, None]*K[:-1] + pay).min(1) + nu*nu/2; up = (nu[1:, None]*K[:-1] + pay[:-1]).min(1) + nu[:-1]**2/2; i = int(np.searchsorted(nu, nubar))
    kap = (env[i + 4] - env[i - 4])/(nu[i + 4] - nu[i - 4]); return kap, float(max((kap*nu - env).max(), (kap*nu[1:] - up).max(), kap*nu[0]))
def mean_exp(s, shape):
    """E exp(-s sqrt(G)) for G gamma with mean 1."""
    x = np.linspace(1e-9, 3, 30001); return float(np.trapezoid(2*np.exp(-s*x + shape*log(shape) + (2*shape - 1)*np.log(x) - shape*x*x - gammaln(shape)), x)) + 1e-9
def least(T, nubar, B, P, L, Q, shape, cv=1.0, steps=30):
    """The least mean count of attempts for a signature, over all orders a > P / L. B sums the mean shifts, Q counts the attempts on which a cost is paid, and the verifier takes a share cv of ideal releases."""
    a = np.geomspace(P/L, 120*P/L, steps + 1); worst = (1e99,)
    for lo, hi in zip(a, list(a[1:]) + [np.inf]):
        lam = (lo - 1)*LN2*(L if hi == np.inf else (L*hi - P)/(hi - 1)); best = 1.0      # D_a grows with a
        for x in (.04, .07, .11):
            n = best if best > 1 else np.exp(6*B)
            for _ in range(5):      # if n attempts suffice, the costs add at most x / n to the chance of a signature
                kap, ln_a = line(nubar, lo, x*Q/(T*lam*n)); got = (1 - x - 1e-3)/(cv*np.exp(T*ln_a)*mean_exp(kap*B, shape)); n, last = got, n
            kap, ln_a = line(nubar, lo, x*Q/(T*lam*1.001*n)); got = (1 - x - 1e-3)/(cv*np.exp(T*ln_a)*mean_exp(kap*B, shape)); best = max(best, min(got, 1.001*n))
        worst = min(worst, (best, lo, kap))
    return worst
@lru_cache(None)
def front(lnj=log(65536), wider=1.0, tau=59, pick=.457, fit=1.0, more=0.0, three=False):
    """For each shape beside a centred row: b_0^2 for unit key widths in both parts, the weight of the narrowest place, and the model's chance that the verifier accepts, at a pick of 7 in 10.
    fit widens the noise of the scored rows (1.02 in the model of hints, beside a centred row; left out unless a caller gives it), more is added to the chance, and three takes the three widths of the third stage."""
    out, extra = [], lambda sr: round(512*RE.ndtr(-RE.G2/sqrt(57000**2 + sr*sr)) + .05, 2)
    if three:
        RL, s0 = RE.RL, sqrt(60*2**26/12); RL._H = lambda s: RE.ndtr(-RE._d/np.hypot(s, s0)) + RE.ndtr(-(2*RE.G2 - RE._d)/np.hypot(s, s0))
        coarse = product(range(44000, 60001, 4000), range(24000, 36001, 4000), range(14000, 22001, 2000), (48, 62, 76), (14, 20, 27))
        for sa, sb, sc, m, m2 in sorted({*coarse, *product(range(47000, 59001, 1000), range(24000, 34001, 1000), range(12000, 20001, 1000), (53, 58, 62, 66, 71), (7, 10, 12, 14, 17, 20))}):
            mu, var = RL.solve3(fit*sa, fit*sb, fit*sc, m/256, m2/256, lnj, 1792); h = float(RE.ndtr((75.5 - mu - .9 - extra(65000))/sqrt(var + extra(65000))))
            if h > .05: out += [(s1, sa, sb, m, 65000, tau*1792/s1**2, tau*(256/65000**2 + 7*((256 - m)/sa**2 + (m - m2)/sb**2 + m2/sc**2)), tau/sc**2, RL.picked(h, pick)*RE.box(87, s1), sc, m2) for s1 in range(106000, 142001, 3000)]
        return out
    for sa, sb, m, sr in product(range(26000, 66001, 2000), range(12000, 30001, 1000), (0, 13, 27, 41, 55, 69, 83), (55000, 65000, 80000)):
        if sb > sa or (m == 0) != (sa == sb): continue
        h = RE.hints(87, round(fit*sa), round(fit*sb), max(m, 1)/256, 1792, extra(sr), lnj)
        if h > .05: out += [(s1, sa, sb, m, sr, tau*1792/s1**2, tau*(256/sr**2 + 7*((256 - m)/sa**2 + m/sb**2))/wider**2, tau/(sb*wider)**2, min(1, RE.RL.picked(h, pick)*RE.box(87, s1) + more), sb, 0) for s1 in range(97000, 160001, 3000)]
    return out
TOPS, SS = np.geomspace(1e-4, .3, 60), np.arange(0, 14.01, .25)
@lru_cache(None)
def spread(): return np.log([[mean_exp(s, 1/(2*t)) for s in SS] for t in TOPS])      # convex in s, so chords lie above
def over_shapes(pair, P, L, Q, whole, point, peak, T=17, steps=24, **k):
    """The least attempts, and the least kB of commitments on normal noise, over all shapes and orders. The shifts sum to whole b_0, and the tangent stands at point b_0."""
    f = np.array(front(**k)); b2 = pair[0]**2*f[:, 5] + pair[1]**2*f[:, 6]; b0, cv = np.sqrt(b2), f[:, 8]; tau = k.get("tau", 59)
    row = np.minimum(np.searchsorted(TOPS, peak*np.maximum(pair[1]**2*f[:, 7], pair[0]**2*f[:, 5]/1792)/b2), len(TOPS) - 1); wide = k.get("wider", 1.0)
    bits = lambda s: np.log2(8380417*sqrt(T)/(s*wide*sqrt(2*pi*np.e))); by = (256*bits(f[:, 4]) + 7*((256 - f[:, 3])*bits(f[:, 1]) + (f[:, 3] - f[:, 10])*bits(f[:, 2]) + f[:, 10]*bits(f[:, 9])))/8
    j = int(np.argmin(6.3*whole*b0 - np.log(cv))); nubar, cap, a = round(point*b0[j], 5), np.exp(6.3*whole*b0[j])/cv[j], np.geomspace(P/L, 120*P/L, steps + 1)
    def read(cap):
        out = np.full(len(f), np.inf)
        for lo, hi in zip(a, list(a[1:]) + [np.inf]):
            lam, best = (lo - 1)*LN2*(L if hi == np.inf else (L*hi - P)/(hi - 1)), 0
            for x in (.04, .07, .11):
                kap, ln_a = line(nubar, lo, x*Q/(T*lam*cap)); s = np.minimum(kap*whole*b0, 13.99); u = (s/.25).astype(int); w = s/.25 - u
                best = np.maximum(best, (1 - x - 1e-3)/(cv*np.exp(T*ln_a + (1 - w)*spread()[row, u] + w*spread()[row, u + 1])))
            out = np.minimum(out, best)
        return np.minimum(out, cap)
    n = read(1.15*read(cap).min()); i = int(np.argmin(n*by)); return n.min(), (n*by).min()/1e3, by[i], tuple(f[i, [0, 1, 2, 9, 3, 10, 4]].astype(int)), b0[i], cv[i]
def along(T, nubar, m0, L, Q, top, cv):
    """The bound for any key-free simulation of tests along one held rest, in squared Hellinger distance. top bounds the eigenvalues of the squared shift over their sum."""
    best, e = 1.0, 1.001*L*LN2/Q
    for k, th in product(np.arange(4, 7, .05), (1.5, 2, 2.5, 3, 3.5, 4, 5)):
        q = RE.ndtr(-k); G = (1 + top)/(1 - top)**2*(1 + th*(m0 - 1)); zeta = T*np.exp(-(th - 1 - log(th))/(2*top)); lam = np.exp(-k*k/2)/sqrt(2*pi)/q      # u(chi) <= exp(-lam chi)
        for x in (.001, .002, .004, .008):
            p = mean_exp(lam*T*nubar, 1/(2*top))/(1 - x)**T + zeta + T*(1 + q**-.5)**2*G*e/x; best = max(best, 1/(cv*p + 2*T*sqrt(G*e)))
    return best
# ---- rests of unequal lengths, on whole matrices ----
def unequal(T, N, pick, turns=60):
    """A local minimum of the mean over sets of (sum_h n_h^(1/3))^(3/2) / T^(3/2), from a start at which the signer pick(S) is cheap to lengthen; also the largest over least n_h."""
    from itertools import combinations
    X, S = list(combinations(range(N), N - T + 1)), list(combinations(range(N), T)); on = [np.array([i for i, x in enumerate(X) if h in x]) for h in range(N)]
    w, G, d = {(s, h): .02 if h == pick(s) else 1.0 for s in S for h in s}, np.eye(len(X)), np.ones(len(X))
    for _ in range(turns):
        Pi = np.linalg.inv(G); inv = [np.linalg.inv(Pi[np.ix_(o, o)]) for o in on]; Km, p = 1e-10*np.eye(len(X)), {}
        for s in S:
            A = np.zeros_like(G)
            for h in s: A[np.ix_(on[h], on[h])] += inv[h]/w[s, h]
            lam = np.linalg.solve(A, np.ones(len(X)))
            for h in s: v = np.zeros(len(X)); v[on[h]] = inv[h] @ lam[on[h]]/w[s, h]; p[s, h] = v; Km += w[s, h]*np.outer(v, v)
        for _ in range(8): r = np.sqrt(d); e, U = np.linalg.eigh(r[:, None]*Km*r); G = (U*np.sqrt(np.maximum(e, 1e-18))) @ U.T/r[:, None]/r; d = d*np.diag(G)**2
        G = G/np.sqrt(np.outer(np.diag(G), np.diag(G))); Pi = np.linalg.inv(G); n = {k: v @ Pi @ v for k, v in p.items()}; tot = {s: sum(n[s, h]**(1/3) for h in s) for s in S}
        w = {(s, h): sqrt(tot[s])*n[s, h]**(-2/3) for s, h in n}
    return float(np.mean([v**1.5 for v in tot.values()])/T**1.5), max(n.values())/min(n.values())
# ---- weights that miss their sums by at most e ----
def boxed(A, y, e):
    """The x within e of 0 in each place that brings A x nearest to y. The solver on active sets can divide by zero at a tie, and then the other one runs."""
    from scipy.optimize import lsq_linear
    with np.errstate(all="ignore"): x = lsq_linear(A, y, bounds=(-e, e), method="bvls", tol=1e-15, max_iter=2000).x
    return x if np.isfinite(x).all() else lsq_linear(A, y, bounds=(-e, e), method="trf", tol=1e-15).x
def missed(key, e, turns=200):
    from math import comb
    ts, terms = key.terms(key.t); a, b, share = np.array([x[2] for x in terms], float).T, 1/np.array(ts, float), {z: 1/key.m for z in key.omega}
    for _ in range(turns):
        d = np.array([x[1]*comb(key.m, x[0][0])*key.omega[x[0][0]]/share[x[0][0]] for x in terms]); U, s, Vt = np.linalg.svd(a/np.sqrt(d), full_matrices=False); Li = U.T/s[:, None]
        r = boxed(Li, Li @ b, e) if e else 0*b; w = Vt.T @ (Li @ (b - r))
        part = {z: sqrt(share[z]*sum(x*x for (p, *_), x in zip(terms, w) if p[0] == z)) for z in share}; share = {z: max(part[z]/sum(part.values()), 1e-7) for z in share}
    return float(w @ w)/.9993
