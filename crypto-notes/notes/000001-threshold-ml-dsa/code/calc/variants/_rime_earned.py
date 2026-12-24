"""The model of _rime_levers.py at a test of the whole shift, for ML-DSA-65 and -87, with responses that attempts earn: rates of combining, tails of the shift, loss and search."""
from functools import lru_cache
from itertools import combinations, product
from math import ceil, comb, exp, hypot, lgamma, log, log2, pi, sqrt

import numpy as np
from numba import njit
from scipy.optimize import brentq
from scipy.special import ndtr, ndtri

import _rime_capped as RC
import _rime_levers as RL
from _rime_capped import G2, LN2, NS, _G, _blur, _d, a1_of, all_pass, levels, parts, passing, rip, schedule, widen

F = {65: dict(k=6, l=5, tau=49, om=55, top=524092, wider=1.04, stock=20/3, kurt=.77), 87: dict(k=8, l=7, tau=60, om=75, top=524168, wider=1.02, stock=2.0, kurt=.7)}
# ---- challenges: fixed coefficients, and bounds on the peak and the spread of the squared spectrum over the number of terms ----
FILTERS = [(1, 10, 1.31), (1, 4.5, 1.0), (0, 4.0, .95), (1, 4.0, .95), (0, 3.6, .9)]
PICKS, NEAR = RL.PICKS[:5], 16
SUBSETS = [list(s) for s in sorted((s for r in range(6) for s in combinations(range(NEAR), r)), key=lambda s: (sum(s) + 3*len(s), s))[:4096]]
most = lambda share, g: min(4096, 2**ceil(log2((g + 4*sqrt(g) + 5)/share)))      # candidates on the list
@lru_cache(None)
def fit_pool(fm, fix, peak, spread, n=120000, keep=2000):
    """Fit challenges less their fixed coefficient, their share among all challenges, and their squared spectra."""
    t = F[fm]["tau"] - fix; rng = np.random.default_rng(t); c = np.zeros((n, 256)); np.put_along_axis(c, fix + np.argsort(rng.random((n, 256 - fix)), axis=1)[:, :t], rng.choice([-1., 1.], (n, t)), axis=1)
    p = (c @ RC.COS.T)**2 + (c @ RC.SIN.T)**2; ok = (p.max(1) <= peak*t) & (((p - t)**2).mean(1) <= (spread*t)**2)
    return c[ok][:keep].astype(np.int64), ok.mean()*(F[fm]["tau"]/512 if fix else 1), p[ok][:600]
@lru_cache(None)
def spread(fm, fl): return float(((fit_pool(fm, *fl)[2][:400]/(F[fm]["tau"] - fl[0]) - 1)**2).mean())
# ---- the chance that the hints fit: k - 1 rows in two stages beside a centred row ----
@lru_cache(None)
def hints(fm, sa, sb, f, n, extra, lnj=log(65536)):
    s0 = sqrt(F[fm]["tau"]*2**26/12); H = lambda s: ndtr(-_d/np.hypot(s, s0)) + ndtr(-(2*G2 - _d)/np.hypot(s, s0))
    pa, pb = H(sa), _blur(H(sb), sqrt(sa*sa - sb*sb)); order = np.argsort(pb - pa); w = np.ones(_G)
    for _ in range(5):
        j = int(np.searchsorted(np.cumsum(w[order])/_G, f)); inn = np.zeros(_G, bool); inn[order[:j]] = True
        V = np.where(inn, pb, pa); S = np.where(inn, pb + (pa - pb)[order[min(j, _G - 1)]], pa); tilt = lambda t: (lambda u: u/u.mean())(np.exp(-t*(S - S.min())))
        w = tilt(brentq(lambda t: (tilt(t)*np.log(tilt(t))).mean()*n - (lnj - log(4*pi*lnj)/2 + .577), 0, 60, xtol=1e-4))
    mu = n*(w*V).mean() + extra + .6; var = n*(w*(V - V*V)).mean() + n*((w*V*V).mean() - (w*V).mean()**2)*.35 + extra
    return float(ndtr((F[fm]["om"] + .5 - mu)/sqrt(var)))
def fits(fm, sa, sb, sr, m, more=0, key=0):
    k = F[fm]["wider"]; return hints(fm, round(k*hypot(sa, key)), round(k*hypot(sb, key)), m/256, 256*(F[fm]["k"] - 1), round(512*ndtr(-G2/sqrt(57000**2 + sr*sr + key*key)) + more, 2))
MORE = {k: (0, .05) if k[0] else (.3, .35) for k in FILTERS}      # hints that moved places add, alone and with a pick, net of the term that c t0 loses (rime_earned_rates.py)
hint_rate = lambda fm, sa, sb, sr, m, filt, pick, key=0: RL.picked(fits(fm, sa, sb, sr, m, MORE[filt][pick[1] > 1], key), pick[2])
def box(fm, s1, key=0):
    pz = lambda s: 1 - 2*ndtr(-F[fm]["top"]/hypot(s, key)); return pz(s1)**(256*F[fm]["l"] - 256)*pz(hypot(s1, 41400))**256
# ---- Omega on fit challenges and uniform sets, in units of the mean squared shift ----
@njit
def one_omega(p, I, dl, m, k, l, tau, w1, wa, w0, mu2, chi, th, COS):
    s, kk, L = 0.0, np.zeros(256), np.empty((m, m))
    for t in range(128):
        y1, y0, yw = 1 - 2*chi*(p[t] - th*tau)*w1, 1 - 2*chi*(p[t]*wa - th*mu2), 1 - 2*chi*(p[t]*w0 - th*mu2)
        if y1 <= 0 or y0 <= 0 or yw <= 0: return 1e9
        s += 2*(l*log(y1) + (k - 1)*log(y0) + log(yw)); kk += p[t]/y0/128*COS[t]
    for row in range(k - 1):
        for i in range(m):
            for j in range(i + 1):
                v = (1.0 if i == j else 0.0) - 2*chi*dl*kk[abs(I[row, i] - I[row, j])]
                for u in range(j): v -= L[i, u]*L[j, u]
                if i > j: L[i, j] = v/L[j, j]
                elif v <= 0: return 1e9
                else: L[i, i] = sqrt(v); s += log(v)
    return th*chi - s/2
@njit
def all_omega(P, I, dl, m, k, l, tau, w1, wa, w0, mu2, chi, th, COS): return np.array([one_omega(P[i], I[i], dl, m, k, l, tau, w1, wa, w0, mu2, chi, th, COS) for i in range(len(P))])
@lru_cache(None)
def omegas(fm, share, rb, rw, m, filt, th, count=200, near=0):
    """For each chi, the sorted values of Omega over sampled pairs."""
    k, l, tau = F[fm]["k"], F[fm]["l"], F[fm]["tau"] - filt[0]; p = fit_pool(fm, *filt)[2][:count]; wa = (1 - share)/(tau*((k - 1)*(256 - m + m*rb) + 256*rw)); out = []
    I = np.ascontiguousarray(np.argsort(np.random.default_rng(m).random((len(p), k - 1, 256)), axis=2)[:, :, :m])
    for chi in range(near - 40, near + 21, 10) if near else range(50, 331, 10 if filt[1] > 9 else 20):
        o = np.sort(all_omega(p, I, wa*(rb - 1), m, k, l, tau, share/(tau*256*l), wa, wa*rw, (1 - share)/(256*k), chi, th, RC.COS))
        if o[len(o)//2] > 1e8: break
        out.append((chi, o))
    return out
def admitted(r, count=600):
    """The share of fresh pairs that a row admits, at its own weights, and the bound that its aimed share needs."""
    f, fl, m = F[r["fm"]], tuple(r["filt"]), r["m"]; k, l, tau = f["k"], f["l"], f["tau"] - fl[0]; c = fit_pool(r["fm"], *fl)[0][-count:]; p = (c @ RC.COS.T)**2 + (c @ RC.SIN.T)**2; rb, rw, w1 = (r["sa"]/r["sb"])**2, (r["sa"]/r["sr"])**2, r["w1"]
    th = float(r["check"] != "none" and not r["stock"]); wa = (1 - w1)/(tau*((k - 1)*(256 - m + m*rb) + 256*rw)); I = np.ascontiguousarray(np.argsort(np.random.default_rng(1).random((len(p), k - 1, 256)), axis=2)[:, :, :m])
    o = all_omega(p, I, wa*(rb - 1), m, k, l, tau, w1/(tau*256*l), wa, wa*rw, (1 - w1)/(256*k), r["chi"], th, RC.COS) + th*r["chi"]*r["z"]*sqrt(2*(w1*w1/(256*l) + (1 - w1)**2*r["rows"]/256))
    return float((o <= r["om"]).mean()), float(np.quantile(o, r["admit"]))
def markov(chi, om, bits, lpool):
    """Levels with no sample: p_z = 2^bits times the mean over keys, from the level where this falls under 1 to the one where the abort has chance 2^-126."""
    d = np.concatenate([np.arange(0, 12, .5), np.linspace(12, (127 + lpool)*LN2, 17)]); x = (om + (bits + 1)*LN2 + d)/chi; return x, np.zeros(40), np.exp(-d[:-1])
tails = lambda check, bits, mean, sd, n, chi, om, lp, ad, lu: markov(chi, om, bits + lu, lp) if check == "none" else levels(mean, sd, n, chi, om, lp, admit=ad, lu=lu)
# ---- the step to ideal tests ----
ORD = [(a, r) for a in (4, 6, 8, 10, 12, 16, 20, 24, 32, 48, 64, 96, 128, 256, 512, 1024, 2048, 4096, 8192) for r in ((3, 4, 6) if a < 200 else (4, 8, 16, 32))]
def nats(nu, lm, Q, Qa, lv, P, orders, hs):
    """Bits lost at the price P: Lambda / (a ln 2) + P / a_0 at the best order, split and threshold, for Q responses and Qa = Q_a J p_ok g / k."""
    x, _, p = lv; M = exp(lm); best = (1e9,); w = np.append(1, p) - np.append(p, 0)
    for a, r in orders:
        ep, mg = parts(nu*np.sqrt(x), lm, a, 2**-8); ep = np.minimum(ep, .5)
        rel = np.minimum(np.exp(np.minimum(2*a*ep, 50))*mg, -a*np.log1p(-ep)); fl = a*a*ep*ep/(2*(M - 1))*np.exp(np.minimum(a*ep*max(1, 1/(M - 1)), 50)); tau = np.geomspace(rel[0], rel[22], 48); more = 0
        for h in hs:
            Fl = np.expm1(np.minimum(h*r*fl, 300)); more = np.maximum(more, (np.expm1(np.minimum(h*r*np.maximum(rel[None] - tau[:, None], 0), 300)) @ (w*(1 + Fl))/M**h + w @ Fl)/h)
        t = Q*tau/a + Qa*more/(r*a); i = int(np.argmin(t)); best = min(best, (t[i]/LN2 + P/(a*(1 - 1/r)), a, r, tau[i]))
    return best
def least_m(nu, Q, Qa, L, lv, P, hs, near):
    orders = [(a, r) for a, r in ORD if L/30 < P/(a*(1 - 1/r)) < L]; f = lambda kap: log(nats(nu, kap*nu, Q(kap*nu), Qa, lv, P, orders, hs)[0]/L)
    lo, hi = (near - .12, near + .12) if near else (2.0, 16.0)
    if near and not f(lo) > 0 > f(hi): lo, hi = 2.0, 16.0
    if f(hi) > 0: return 99, 0
    kap = brentq(f, lo, hi, xtol=2e-3); return kap*nu, nats(nu, kap*nu, Q(kap*nu), Qa, lv, P, orders, hs)
# ---- the search ----
@lru_cache(None)
def shapes(fm, T):
    k = F[fm]["k"]; n = 256*(k - 1); pub = []
    for sa, sb, m, sr in product(range(28000, 54001, 2000), range(12000, 25001, 1000), (20, 27, 34, 41, 48, 55), (55000, 65000)):
        if sa < 1.3*sb or (ph := fits(fm, sa, sb, sr, m)) < .35: continue
        n0 = RL.row_grid(T, sr, 0, sb); kd = exp(256*rip(sr*sr/T, n0)); na = next(x for x in NS if n*rip(sa*sa/T, x) <= log(8/kd)); b1 = n*log2(16*na)/8 + 32*log2(16*n0); b2, ok, n2, nd = RL.step(T, na, sa, sb, sb, 0, m*(k - 1), b1)
        row = np.array([256/sr**2] + [(256 - m)/sa**2 + m/sb**2]*(k - 1)); tot = row.sum(); sv = 2*(k - 1)*((256 - m)*(1/sa**2 - row[1]/256)**2 + m*(1/sb**2 - row[1]/256)**2)/tot**2
        pub.append((tot*(1 + 1.3*sqrt(sv)), -ph*ok/(b1 + b2), dict(sa=sa, sb=sb, sr=sr, m=m, b=b1 + b2, ok=ok, grid=(na, n2//na, nd, n0), tot=tot, rows=((row/tot)**2).sum(), sv=sv, draws=kd*exp(n*rip(sa*sa/T, na)))))
    top, out = 0, {}
    for _, v, x in sorted(pub, key=lambda y: y[:2]):      # for each count of refined places, the forms that no wider form beats
        if -v > out.get(x["m"], [(0,)])[-1][0]: out.setdefault(x["m"], []).append((-v, x))
    return [x for y in out.values() for _, x in y]
RATED = (((5.28, 1.748), 1.5), ((5.19, 1.721), 1.0), ((5.83, 1.640), 1.0))      # pairs on ML-DSA-65 that margins.md prices, with the bits that each repays
def price(fm, T, N, la, keys, P, check="sample", n=10**9, m0=1.0, sets=0, wide=0.0, stock=False, ratio=1.25, per=0, bits=130, filters=FILTERS[:1], admit=(.987,), top=4, lim=8.05, only=None, fine=0):
    """The best row for 2^la attempts of each party. keys: pairs of widths with the bits that may be lost. check: sample, none or true (the true tail, no theorem).
    A response costs D attempts, the mean count over ratio. With per > 0 there is no credit, and a session gives at most per responses. wide: the variance of the whole key over that of a hard part.
    The search reads Omega on rounded weights. With only, a shape, and fine, a value of chi, it reads 600 pairs on the shape's own weights."""
    f = F[fm]; k, l, g = f["k"], f["l"], N - T + 1; sets = sets or comb(N - 1, T - 1); resp, fixed, th = 32*l*(20 if g > 1 else 19), 224 + 32*(T - 1)*(g > 1), float(check != "none" and not stock); cand, best, near = [], None, 0
    zs, room, lu, hs = ((1.3, 1.9) if stock else (1.0, 1.6)), 1, 0, (1,)
    if g > 1: zs, room, lu, hs = [round(u + .01*(u*u - 1), 2) for q in (.15, .04) for u in [-ndtri(q/(N*sets))]], 1.5, ceil(log2(g*sets)), (1, min(T, g))
    if check == "none": zs = (0,)
    def shift(x, pr, fl):
        e1, e2 = 256*l*(pr[0]/x["s1"])**2, x["tot"]*pr[1]**2; w1 = e1/(e1 + e2); w2 = 1 - w1
        return sqrt((f["tau"] - fl[0])*T*m0*(e1 + e2)), sqrt(spread(fm, fl)*(w1*w1/l + w2*w2*x["rows"])/128 + w2*w2*x["sv"]), sqrt((f["kurt"] if stock else 2)*(w1*w1/(256*l) + w2*w2*x["rows"]/256)), w1
    rate = lambda x, pr, fl, pk: hint_rate(fm, x["sa"], x["sb"], x["sr"], x["m"], fl, pk, round(sqrt(f["tau"]*wide)*pr[1], -2))*box(fm, x["s1"], sqrt(f["tau"]*wide)*pr[0]) - .005
    def tail(x, w1, fl, ad, lift):
        o = [(c, round(v[int(ad*len(v)) - 1] + th*c*lift + .2, 1)) for c, v in (omegas(fm, w1, (x["sa"]/x["sb"])**2, (x["sa"]/x["sr"])**2, x["m"], fl, th, 600, fine) if fine else omegas(fm, round(w1*25)/25, round(2*(x["sa"]/x["sb"])**2)/2, round(20*min(1, (x["sa"]/x["sr"])**2))/20, x["m"], fl, th))]
        return min(o, key=lambda y: (y[1] + (90 if check != "none" else (bits + lu + 12)*LN2))/y[0])
    for x0, s1, (pr, L) in product(shapes(fm, T), range(97000, 148001, 3000), keys):
        x = dict(x0, s1=s1); nu, sd, sk, w1 = shift(x, pr, filters[0])
        if only and only != (s1, x["sa"], x["sb"], x["sr"], x["m"]): continue
        lm = (6.6 if L < 5 else 5.8)*nu*(1 + 1.8*sd + .5*sk + (.3 + 1.2*sqrt(x["sv"])*x["sa"]/x["sb"] if check == "none" else .1*(g > 1))); c = rate(x, pr, filters[0], allowed(lm))
        if c > .3: cand.append((log(1.3*x["b"]*exp(T*lm)/x["ok"]/c + resp/c), pr, L, x))
    cand.sort(key=lambda v: v[0]); seen = {}
    for v in cand: seen.setdefault(v[3]["m"] if check == "none" else 0, []).append(v)
    for _, pr, L, x in sorted([v for y in seen.values() for v in y[:top if len(seen) == 1 else 2]], key=lambda v: v[0])[:top + 2*(check == "none")]:
        for z, fl, ad in product(zs, filters, admit):
            nu, sd, sk, w1 = shift(x, pr, fl); pp = 1 if check == "none" else all_pass(z, sk, .28*sd, room, N*sets, not stock) if g > 1 else passing(z, sk, .28*sd); left = L + log2(pp) - .0125 - g*2.0**(la - 68)/LN2
            if left < .1: continue
            chi, om = tail(x, w1, fl, ad, z*sk); pk, tried, live = PICKS[0], [], x["ok"]*ad*.982
            while pk not in tried:
                c, Qa = rate(x, pr, fl, pk), 2.0**la*g; pool = 4.0*pk[1]/pk[0]; lp = ceil(log2(Qa*4*pk[1])); over, rel, top_ = 1.3, 1/c, 12
                at = (check, bits, round(1 + z*sk + room*.28*sd, 3), round(sd, 4), n*(check == "sample"), chi, om, lp, ad, lu); lv = tails(*at)
                for it in range(4):
                    base = lambda lm: exp(T*lm)/(live*c); lm, info = least_m(nu, lambda lm: Qa*(top_ if per else ratio*rel)/(over*base(lm)), Qa*pool, left, lv, P, hs, near)
                    if T*lm > 16: break
                    near = lm/nu; s = schedule(live*exp(-T*lm), c, per or 4, x["b"], resp, fixed, lim, 1); over, rel, top_ = s[2]/base(lm), s[3], s[5]*s[6]
                else:
                    D = s[4]/s[5] if per else max(1, int(s[2]/(ratio*s[3])))
                    for it in range(3):      # with D fixed, Q is Q_a / D
                        lm, info = least_m(nu, lambda lm: Qa/D, Qa*pool, left, lv, P, hs, near); s = schedule(live*exp(-T*lm), c, per or 4, x["b"], resp, fixed, lim, 1)
                        if (s[4]/s[5] if per else s[2]/(ratio*s[3])) >= D: break
                        D = s[4]/s[5] if per else max(1, int(s[2]/(ratio*s[3])))
                    if allowed(lm)[2] >= pk[2] and (best is None or s[0] < best["kB"]*1e3):
                        best = dict(x, fm=fm, T=T, N=N, la=la, kB=s[0]/1e3, down=s[6]*((x["b"] + 2.1)*s[4] + T*224 + fixed - 24)/1e3, rounds=s[1], attempts=s[2], K=s[4], ask=s[5], rel=s[3], sessions=s[6], D=D, lm=lm, nu=nu, sd=sd, L=L, P=P, pp=pp, a=info[1], R=info[2], g0=info[3],
                                    pick=pk[:2], chi=chi, om=om, z=z, c=c, pair=pr, w1=w1, filt=fl, admit=ad, live=live, G=most(fit_pool(fm, *fl)[1], pk[1]), check=check, n=n*(check == "sample"), lu=lu, bits=bits, m0=m0, at=at, stock=stock)
                tried.append(pk); pk = allowed(lm) if lm < 50 else pk
    return best
allowed = lambda lm: max((x for x in PICKS if x[0] == x[1] or exp(lm) >= x[1]/x[0] and x[0]*(exp(lm) - 1) - 1 > .04), key=lambda x: x[2])
# ---- a row by the formulas of the theorems ----
ST = {65: 211.5, 87: 275.0}      # the prices of SelfTargetMSIS in margins.md
def smooth(r, z1=.14, z=2**-8):
    """log2 of eps_1 for all sets but with chance 2^-200, and of eps_n, as smooth() of _rime_levers.py with the shape of the format."""
    import importlib
    from scipy.special import log_ndtr, logsumexp
    importlib.import_module("_rime_capped_parts"); ln_ideal = importlib.import_module("_renyi").ln_ideal; k, l, m, q = F[r["fm"]]["k"], F[r["fm"]]["l"], r["m"], RC.q
    dw = lambda w: q/(sqrt(2*pi)*w*sqrt(z1/r["T"])); lc = lambda n, j: lgamma(n + 1) - lgamma(j + 1) - lgamma(n - j + 1)
    t = [lc(256, j) + l*(ln_ideal(dw(r["s1"]), j) - (256 - j)*log(q)) + min(x + log(-np.expm1(-x)) if x > 0 else -np.inf, k*m*log(r["sa"]/r["sb"]) + k*ln_ideal(dw(r["sa"]), j)) for j in range(256) for x in [k*ln_ideal(dw(r["sb"]), j)]]
    e, g = logsumexp(t) + k*lc(256, m) + 200*LN2, np.arange(1, 500, .25)
    return e/LN2, (np.logaddexp(e + z1*g*g/(2*(1 - z1)), LN2 + log_ndtr(-g*sqrt(z))).min() - log(z)/2)/LN2
def exact(r, la=None, draw=-59, eps=(-1500, -20)):
    """At 2^la attempts of each party and Q = Q_a / D: bits lost on MLWE and, with the flip, on SelfTargetMSIS; a, R, log2 Gamma_0 / a; nu_Z, the clipped mass there, log2 of the terms of the key; Lambda_s at 2^draw for an attempt."""
    from mpmath import mp, mpf
    from _rime_capped_bound import costs, ln_cdf, two
    la, g, (kp, gp), bits = la or r["la"], r["N"] - r["T"] + 1, r["pick"], r["bits"] + r["lu"]; Qa = two(la)*g; chi, om, (x, cz, _) = r["chi"], r["om"], tails(*r["at"]); x, p = list(x[:-1]), []
    x.append(max(x[-1], (om + (bits + 128)*LN2 + log(Qa*4*gp))/chi)); far = lambda v: mp.ln2 + om - chi*mpf(v)
    for v, c in zip(x[:-1], cz):
        lo, hi = mp.log(max(mpf(c)/max(r["n"], 1), two(-400))), min(0, far(v) + bits*mp.ln2)
        for _ in range(26 if r["n"] else 0):
            mid = (lo + hi)/2; lo, hi = (lo, mid) if ln_cdf(r["n"], c, mp.exp(mid)) - max(0, mid - far(v)) <= -bits*mp.ln2 else (mid, hi)
        p.append(mp.exp(max(hi, lo) if r["n"] else hi))
    hs = range(1, min(r["T"], g) + 1); _, a, R, g0 = nats(r["nu"], r["lm"], float(Qa/r["D"]), float(Qa)*4*gp/kp, (np.array(x), 0, np.array(p, float)), r["P"], ORD, hs)
    lm, e1 = mpf(r["lm"]), two(eps[0]); M, en = mp.exp(lm), (1 + two(eps[1]))/(1 - e1); c = [costs(mpf(r["nu"])**2*v, lm, a, en, e1, two(-57)) for v in x]; worst = 0
    for h in hs:
        psi = [(1 - M**-h)*mp.exp(h*R*f) + M**-h*mp.exp(h*R*f + h*R*max(y - g0, 0)) - 1 for _, f, y in c]; worst = max(worst, (psi[0] + sum(p[z]*(psi[z + 1] - psi[z]) for z in range(len(p))))/(h*R))
    ls = float(Qa*two(draw)); lam = float((Qa/r["D"]*g0 + (1 + two(-72))*Qa*4*gp/kp*worst)/(a*mp.ln2)) - log2(r["pp"]) + (ls + 2**-13)/LN2; inv = 1/(a*(1 - 1/R)) + 2**-14
    key = float(mp.log(len(x)*two(-r["bits"]) + 8*Qa*gp*two(bits)*mp.exp(far(x[-1])), 2)); flip = RL.flip(r["lm"], r["pick"])
    return dict(mlwe=lam + r["P"]*inv, st=lam + ST[r["fm"]]*inv + flip, flip=flip, a=a, R=R, g0=log2(g0/a), nuz=r["nu"]*sqrt(x[-1]), clip=float(c[-1][0]), key=key, ls=ls)
# ---- the credit ----
@njit
def credit(seed, count, K, slots, p, c, D, cap, stock):
    """Signatures in a row from a start at zero. Before each session the coordinator fills its stock to stock opened sessions, in no round of their own. If the credit is short it opens more, side by side in two rounds, and keeps them.
    Gives the share of signatures that wait, mean rounds after the message, the mean and the largest number of opened sessions in hand, and responses times D over opened attempts."""
    np.random.seed(seed); cr, have, waits, rounds, held, top, opened, given = 0, 0, 0, 0, 0, 0, 0, 0
    for _ in range(count):
        waited, done = 0, False
        while not done:
            while have < stock: have += 1; opened += K; cr = min(cr + K, cap*D)
            held += have; top = max(top, have); have -= 1; rounds += 2
            for s in range(slots):
                if np.random.random() < 1 - (1 - p)**((K - s + slots - 1)//slots):
                    if cr < D:
                        waited = 1; rounds += 2
                        while cr < D: have += 1; opened += K; cr += K
                    cr -= D; given += 1; rounds += 1
                    if np.random.random() < c: done = True; break
        waits += waited
    return waits/count, rounds/count, held*K/(opened - have*K), top, given*D/opened
