"""Hooks for _earned_nearer.py: levels of the sampled check on all sets, by classes of norm, beside a spectral sample, and for a late check."""
from functools import lru_cache
from math import log, sqrt

import numpy as np
from scipy.special import rel_entr
from scipy.stats import gamma

import _rime_earned as RE
from _rime_capped import LN2

LIFT = .005      # the check reads the refined part on a rounded rest, and adds a bound on the difference
def solve(x, mean, sd, n, chi, om, admit, nats):
    """Counts for a rest at the edge, and the least p with Bin(n, c; p) min(1, mean over keys / p) <= e^-nats at each level."""
    a = 1/(2*sd)**2; p = admit*gamma.sf(a + sqrt(a)*(x/mean - 1)/sd, a); c = np.ceil(n*p + 2*np.sqrt(n*p) - .05); r = np.minimum(c/n, 1 - 1e-12); lo, hi, far = np.maximum(r, 1e-70), np.ones_like(p), LN2 + om - chi*x
    for _ in range(40):
        m = np.sqrt(lo*hi); big = n*(rel_entr(r, m) + rel_entr(1 - r, 1 - m)) + np.maximum(0, np.log(m) - far) > nats; lo, hi = np.where(big, lo, m), np.where(big, m, hi)
    return c, hi
def grid(mean, sd, n, chi, om, lp, lu):
    top, bend = (om + (257 + lp + lu)*LN2)/chi, (om + (130 + lu)*LN2 + log(n))/chi; x = mean*(1 + sd*np.arange(-.6, 6.3, .5))
    return np.concatenate([x, np.linspace(x[-1], bend + .05, 23)[1:], bend + np.array([.1, .17, .27, .4]), [top]])      # 41 levels
@lru_cache(None)
def plain(check, bits, mean, sd, n, chi, om, lp, ad, lu):
    mean += LIFT; x = grid(mean, sd, n, chi, om, lp, lu); return (x, *solve(x[:-1], mean, sd, n, chi, om, ad, (130 + lu)*LN2))
def classes(low, sk, th):
    """low lists (z_j, n_j / n) for the classes under the top one. Levels leave a lower class five deviations for its spread."""
    @lru_cache(None)
    def tails(check, bits, mean, sd, n, chi, om, lp, ad, lu):
        z = (mean - 1 - 1.5*.28*sd)/sk; mean += LIFT; x = grid(mean, sd, n, chi, om, lp, lu); nats = (130 + lu)*LN2 + log(len(low) + 1); c, p = solve(x[:-1], mean, sd, n, chi, om, ad, nats)
        for zj, f in low: p = np.maximum(p, solve(x[:-1], min(mean, 1 + LIFT + zj*sk + 5*.28*sd), sd, n*f, chi, om - th*chi*(z - zj)*sk, ad, nats)[1])
        return x, c, p
    return tails
def refined(w1, rb, rw, m, filt, count=200):
    """For each chi, the logarithm of the mean over keys for the refined part less its mean over sets, at the share 0.99 of pairs."""
    k, l, tau = 8, 7, 60 - filt[0]; p = RE.fit_pool(87, *filt)[2][:count]; dl = (rb - 1)*(1 - w1)/(tau*((k - 1)*(256 - m + m*rb) + 256*rw)); out = []
    I = np.ascontiguousarray(np.argsort(np.random.default_rng(m).random((len(p), k - 1, 256)), axis=2)[:, :, :m])
    for chi in range(100, 601, 25):
        o = np.sort(RE.all_omega(p, I, dl, m, k, l, tau, 0., -dl*m/256, 0., 0., chi, 0., RE.RC.COS))[int(.99*len(p)) - 1]
        if o < 1e8: out.append((chi, o))
    return out
def spectral(n2, sd2, part):
    """A sample of n2 challenges on the part that reads the spectrum alone (deviation sd2), joined to the mean over keys on the rest."""
    @lru_cache(None)
    def tails(check, bits, mean, sd, n, chi, om, lp, ad, lu):
        x, c, p = plain(check, bits, mean, sd, n, chi, om, lp, ad, lu + 1); s = mean*(1 + sd2*np.arange(0, 12, .5)); ps = solve(s, mean, sd2, n2, chi, 1e4, ad, (131 + lu)*LN2)[1]
        both = [min(a + min(2*np.exp(min(o + (132 + lu)*LN2 - u*(v - b), 0)) for u, o in part) for a, b in zip(ps, s)) for v in x[:-1]]
        return x, c, np.minimum(p, both)
    return tails
def late(lift):
    """The levels of a check whose counts are set for a rest that is longer by lift in the squared shift."""
    return lru_cache(None)(lambda check, bits, mean, *a: plain(check, bits, round(mean + lift, 3), *a))
def exact(r, low=()):
    """Bits lost on MLWE and, with the flip, on SelfTargetMSIS by the formulas of the theorems, the clipped mass at the last level and log2 of the terms of the key. low is as in classes()."""
    from mpmath import mp, mpf
    from _rime_capped_bound import costs, ln_cdf, two
    import _earned_nearer as NR
    g, (kp, gp), at, chi, om = r["g"], r["pick"], r["at"], r["chi"], r["om"]; Qa, nats = two(r["la"])*g, (r["bits"] + r["lu"])*LN2 + log(len(low) + 1); mean = at[2] + LIFT; x = grid(mean, at[3], r["n"], chi, om, at[7], r["lu"]); p = np.zeros(len(x) - 1)
    x[-1] = max(x[-1], (om + nats + 128*LN2 + log(Qa*4*gp))/chi); sk = sqrt(2*(r["w1"]**2/1792 + (1 - r["w1"])**2*r["rows"]/256))
    for u, n, o in [(mean, r["n"], om)] + [(min(mean, 1 + LIFT + zj*sk + 5*.28*at[3]), int(r["n"]*f), om - r["th"]*chi*(r["z"] - zj)*sk) for zj, f in low]:
        for z, (v, c) in enumerate(zip(x[:-1], solve(x[:-1], u, at[3], n, chi, o, r["admit"], nats)[0])):
            far = LN2 + o - chi*v; lo, hi = mp.log(max(mpf(c)/n, two(-400))), min(0, far + nats)
            for _ in range(24):
                mid = (lo + hi)/2; lo, hi = (lo, mid) if ln_cdf(n, int(c), mp.exp(mid)) - max(0, mid - far) <= -nats else (mid, hi)
            p[z] = max(p[z], float(mp.exp(max(hi, lo))))
    hs = range(r["low"], min(r["T"], g) + 1); _, a, R, g0 = NR.nats(r["nu"], r["lm"], float(Qa/r["D"]), float(Qa)*4*gp/kp, {h: (x, 0, p) for h in hs}, r["P"], RE.ORD)
    lm, e1 = mpf(r["lm"]), two(-1500); M, en = mp.exp(lm), (1 + two(-60))/(1 - e1); c = [costs(mpf(r["nu"])**2*v, lm, a, en, e1, two(-57)) for v in x]; worst = 0
    for h in hs:
        psi = [(1 - M**-h)*mp.exp(h*R*f) + M**-h*mp.exp(h*R*f + h*R*max(y - g0, 0)) - 1 for _, f, y in c]; worst = max(worst, (psi[0] + sum(p[z]*(psi[z + 1] - psi[z]) for z in range(len(p))))/(h*R))
    lam = float((Qa/r["D"]*g0 + Qa*4*gp/kp*worst)/(a*mp.ln2)) - np.log2(r["pp"]) + (float(Qa*two(-59)) + 2**-13)/LN2; inv = 1/(a*(1 - 1/R)) + 2**-14
    key = float(mp.log(len(x)*two(-r["bits"]) + 8*Qa*gp*mp.exp(nats + LN2 + om - chi*x[-1]), 2))
    return dict(mlwe=lam + r["P"]*inv, st=lam + 275.0*inv + RE.RL.flip(r["lm"], r["pick"]), a=a, R=R, g0=np.log2(g0/a), nuz=r["nu"]*sqrt(x[-1]), clip=float(c[-1][0]), key=key)
