"""The cost of a release that only shows the sum of h clipped responses, and a row read by the formulas at each h."""
from _earned_nearer import *
from _rime_capped import mills
Z, CUT, D0, U = 2**-8, 2.0**-10, 2.0**-57, np.linspace(-8, 22, 301)
plus = lambda t: np.where(t < 2, np.exp(-t*t/2)/sqrt(2*pi) - t*ndtr(-t), np.exp(-t*t/2)/sqrt(2*pi)*(1 - np.maximum(t, 2)*mills(np.maximum(t, 2))))      # the mean of (N - t)^+
ST = {65: 211.5, 87: 275.0}      # the prices of SelfTargetMSIS in margins.md
_seen, base_tails = {}, tails
tails = lambda check, bits, *rest: base_tails(check, 130, *rest[:-1], rest[-1] + bits - 130)      # kappa_0 = bits, also on rows with a sample
def pair(nus, lm, h):
    """The root of the mean of Theta^+ Theta'^+ for two copies at the correlation 1/h, with the term of d_0."""
    k = (h, lm, len(nus), nus[0], nus[-1])
    if k not in _seen:
        if len(_seen) > 4000: _seen.clear()
        s, r = nus[:, None]/sqrt(1 - Z), 1/h; g = s*sqrt(1 - r)*plus(((lm - nus[:, None]**2/2)/s - sqrt(r)*U)/sqrt(1 - r))
        _seen[k] = np.sqrt(np.trapezoid(np.exp(-U*U/2)/sqrt(2*pi)*g*g, U, axis=1))*(1 + 2**-19) + D0*exp(lm)*np.exp(nus*nus/2)
    return _seen[k]
def masked(nus, lm, a, h):
    """The clipped mass, and gamma_h: for h >= 2 the first-order cost f, or the lesser of f and the cost under masks where 9 f is at most the cut (g = 9)."""
    ep, alone_ = alone(nus, lm, a, h)
    if h == 1: return ep, alone_
    first = -a*np.log1p(-ep)
    return ep, np.where(9*first <= CUT, np.minimum(first, h*a*a/2*exp(CUT)*pair(nus, lm, h)**2), first)
def printed(r):
    """A stored row at its M rounded up to four places."""
    return r and dict(r, at=tuple(r["at"]), lm=log(ceil(1e4*exp(r["lm"]))/1e4))
fits_pick = lambda r: r["pick"][1]/r["pick"][0] <= exp(r["low"]*r["lm"]) and (r["pick"][0] == r["pick"][1] or r["pick"][0]*(exp(r["low"]*r["lm"]) - 1) > 1)
def narrow(r, z1=.28, z=2**-8):
    """log2 of eps_1, and of eps_n at half of the covariance, where 2 zeta_1 stands for zeta_1."""
    from scipy.special import log_ndtr
    e, g = smooth(r)[0]*LN2, np.arange(1, 500, .25)
    return e/LN2, (np.logaddexp(e + z1*g*g/(2*(1 - z1)), LN2 + log_ndtr(-g*sqrt(z))).min() - log(z)/2)/LN2
def parts_of(r, a, R, la=None, mask=True, split=True, eps=(-1500, -20)):
    """For a row at the order a and the split R: Gamma_0 / D and the second term, for one attempt of a holder and over a, as a list of pairs for 48 thresholds, each at the worst h; the terms of the key; the clipped mass at the last level."""
    from mpmath import mp, mpf, quad
    from _rime_capped_bound import costs, ln_cdf, two
    la, g, T, N, (kp, gp), chi, om = la or r["la"], r["g"], r["T"], r["N"], r["pick"], r["chi"], r["om"]; Qa = two(la)*g; far = lambda v: mp.ln2 + om - chi*mpf(v)
    lm, e1 = mpf(r["lm"]), two(eps[0]); M, en = mp.exp(lm), (1 + two(eps[1]))/(1 - e1); out, key, clip = {}, 0, 0
    for h in range(r["low"], min(T, g) + 1):
        lu = union(N, T, g, h) if split else r["lu"]; bits = r["bits"] + lu; x, cz, _ = tails(*r["at"][:-1], lu if r["check"] == "none" else r["at"][-1]); x, p = list(x[:-1]), []
        x.append(max(x[-1], (om + (bits + 128)*LN2 + log(Qa*4*gp))/chi))
        for v, c in zip(x[:-1], cz):
            lo, hi = mp.log(max(mpf(c)/max(r["n"], 1), two(-400))), min(0, far(v) + bits*mp.ln2)
            for _ in range(26 if r["n"] else 0):
                mid = (lo + hi)/2; lo, hi = (lo, mid) if ln_cdf(r["n"], c, mp.exp(mid)) - max(0, mid - far(v)) <= -bits*mp.ln2 else (mid, hi)
            p.append(mp.exp(max(hi, lo) if r["n"] else hi))
        nus = r["nu"]*np.sqrt(np.array(x, float)); c = [costs(mpf(v)**2, lm, a, en, e1, two(-57)) for v in nus]; n2 = pair(nus, r["lm"], h)**2 if h > 1 else nus
        first = [-a*mp.log1p(-y[0]) for y in c]; rel = [y[2] if h == 1 or not mask else min(f, h*a*a/2*mp.exp(CUT)*en**2*mpf(n)) if 9*f <= CUT else f for y, f, n in zip(c, first, n2)]
        out[h] = ([y[1] for y in c], rel, p); key = max(key, 8*Qa*gp*two(bits)*mp.exp(far(x[-1]))); clip = max(clip, c[-1][0]); top = len(x)
        assert nus[-1]**2 < 2*r["lm"]
    def second(g0):
        psi = lambda h, f, y: (1 - M**-h)*mp.exp(h*R*f) + M**-h*mp.exp(h*R*f + h*R*max(y - g0, 0)) - 1
        return max((lambda s: (s[0] + sum(p[z]*(s[z + 1] - s[z]) for z in range(len(p))))/(h*R))([psi(h, f, y) for f, y in zip(fl, rel)]) for h, (fl, rel, p) in out.items())*(1 + two(-72))*4*gp/kp
    grid = np.geomspace(float(out[r["low"]][1][0])/4, float(max(v[1][22] for v in out.values())), 48)
    return [(float(g0/r["D"]/a), float(second(mpf(g0))/a)) for g0 in grid], (float(top*two(-r["bits"])), float(key)), float(clip)
def lost(rows, a, R, la=44, draw=-59, common=False, **how):
    """Bits lost on MLWE, and on SelfTargetMSIS with the flip, by a menu of rows: the largest sum of both terms, or under one common credit the sum of the largest terms, at the best threshold of each row."""
    c = [parts_of(r, a, R, la, **how) for r in rows]; r = rows[0]; Qa = 2.0**la*r["g"]
    cap = min(max(x for x, _ in [min(((u, v) for u, v in t[0] if v <= top), default=(1e9, 0)) for t in c]) + top for top in sorted({v for t in c for _, v in t[0]})) if common else max(min(u + v for u, v in t[0]) for t in c)
    lam = Qa*cap/LN2 - sum(log2(x["pp"]) for x in rows) + (Qa*2.0**draw + 2**-13)/LN2; inv = 1/(a*(1 - 1/R)) + 2**-14
    flip = max(log2(1 + 1/min(exp(x["lm"]) - 1, x["pick"][0]*(exp(x["low"]*x["lm"]) - 1) - 1 if x["pick"][0] < x["pick"][1] else 9)) for x in rows)
    return dict(mlwe=lam + r["P"]*inv, st=lam + ST[r["fm"]]*inv + flip, key=log2(sum(t[1][0] for t in c) + max(t[1][1] for t in c)), clip=max(t[2] for t in c))
