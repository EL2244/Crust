"""The terms of Theorem 1 of proofs/rime-capped-levers.md at a row in integers, for both forms. Each rounding goes to the safe side, at 300 bits unless a float is named."""
from math import ceil, comb, log, log2, sqrt

import numpy as np
from mpmath import mp, mpf
from numba import njit

import _rime_capped as RC
import _rime_capped_any_bound as AB
from _rime_capped_any_bound import ORDERS, classes, count_v, den, draws, eta, holders, lambda_1, ledger, m0, most, precision, rest, sets, sigma2, smoothing
from _rime_capped_bound import costs, exp_error, lg, ln_cdf, omega0, rip, round_bound, round_direct, two, widths
from _rime_levers_mirror import G, centred, q, score

fixed = lambda o: o["n"] == o["t"]
ell = lambda o: 0 if fixed(o) else AB.ell(o)
def normalisers(o):
    """N over the bound on the normaliser on the coarse grid, on the grid of row 0, and on the fine grid at eta' = 0 and eta; the chances to keep at (V_A, V_W) and at both less eta V_B; the chance to keep at Refine."""
    VA, VB, V2, dA, dB = widths(o); VW, dW, e = two(40)/o["bw"], G//o["l0"], eta(o); N = lambda c, v: two(64)/(c*mp.sqrt(2*mp.pi*v)); NA, NW, NB = N(o["ca"], VA), N(o["cw"], VW), N(o["cb"], V2(0))
    hat = lambda v, d: (1 + rip(v - e*VB, d))*(1 + two(-30))/d; keep = lambda a, w: (16*o["l"]/(q*a))**1280*(16*o["l0"]/(q*w))**256
    return NA*dA/(1 + rip(VA, dA)), NW*dW/(1 + rip(VW, dW)), [NB*dB/(1 + rip(V2(x), dB)) for x in (0, e)], [keep(NA, NW), keep(hat(VA, dA), hat(VW, dW))], (1/(NB*dB))**(5*o["m"])
@njit
def convolve(vals, w, s0, places):
    f = np.zeros(s0 + 1); f[0] = 1.0
    for n in range(places):
        g = w[0]*f
        for i in range(1, len(vals)):
            v, x = vals[i], w[i]
            for s in range(v, min(s0, (n + 1)*vals[-1]) + 1): g[s] += x*f[s - v]
        f = g
    return f
def p_ok(o, places=1280):
    """An upper bound on the chance that the scores of the five rows meet the bound, by a tilted convolution of positive floats, whose relative error is under 10^-10."""
    vals, n = np.unique(score(o), return_counts=True); th = 3.8/(np.std(score(o))*sqrt(places)); w = n*np.exp(-th*vals); z = w.sum()
    return float((convolve(vals, w/z, o["s0"], places)*np.exp(th*np.arange(o["s0"] + 1) + places*log(z/o["l"]))).sum()*(1 + 1e-9) + 1e-200)
def hats(o):
    pi = (1 - mpf(o["f1"])/1024)**2*o["b1"]*o["big1"]*two(-48), (1 - mpf(o["f2"])/1024)**2*o["big2"]*two(-40)
    return [mp.sqrt(1/(two(20)/x + holders(o)*p) - two(-18)) for x, p in zip((o["x1"], o["x2"]) if fixed(o) else (o["p1"], o["p2"]), pi)], pi
heavy = lambda o: ((256 - o["m"])*o["ba"] + o["m"]*o["bb"])/256      # the mean weight of a place in a scored row
def mean_shift(o): return 48*(1280*o["f1"]**2*o["b1"]*o["x1"] + 256*o["f2"]**2*o["x2"]*(o["bw"] + 5*heavy(o)))/2**80
def nu_delta(o):
    """A bound on the shift of a vector whose entries are at most 2^-11 in size, for challenges that pass. A piece of the first form is not rounded."""
    return mpf(0) if fixed(o) else mp.sqrt((o["f1"]**2*o["b1"]*490*1280 + o["f2"]**2*(490*(1280*o["ba"] + 256*o["bw"]) + (o["bb"] - o["ba"])*min(490*1280, 5*o["m"]*48**2)))*two(-82))
levels = lambda o, pool: AB.levels(o, pool*o["ng"], shift=nu_delta(o), lc=ell(o))      # pool is g Q_a J p_ok, and the abort at nu_Z takes the factor ng
def search(o, lv, pool, lm): return RC.nats(1.0, float(lm), holders(o)*o["q"], float(pool)*o["ng"]/o["nk"], (np.array(lv[0], float), 0, np.array(lv[1], float)), 2**-8, orders=ORDERS, most=most(o))
def loss(o, lv, pool, eps, lm=None, d0=two(-57)):
    """Lambda / (a ln 2) + 204 / a_0 with all terms, at the order, split and threshold that a search in floats names; then these three and the clipped mass at nu_Z."""
    x, p, _ = lv; lm = o["lm"]*two(-16) if lm is None else lm; e1, en = two(ceil(eps[0])), (1 + two(ceil(eps[1])))/(1 - two(ceil(eps[0])))
    _, a, R, g0, _ = search(o, lv, pool, lm); g0 = mpf(g0*a); M = mp.exp(lm); c = [costs(v, lm, a, en, e1, d0) for v in x]; worst = 0
    for h in range(1, most(o) + 1):
        psi = [(1 - M**-h)*mp.exp(h*R*f) + M**-h*mp.exp(h*R*f + h*R*max(r - g0, 0)) - 1 for _, f, r in c]
        worst = max(worst, (psi[0] + sum(p[z]*(psi[z + 1] - psi[z]) for z in range(len(p))))/(h*R))
    L = holders(o)*o["q"]*g0 + (1 + two(-72))*pool*o["ng"]/o["nk"]*worst + a*lambda_1(o, eps)
    return L/(a*mp.ln2) + 204/(a*(1 - mpf(1)/R)), a, R, g0, c[-1][0]
lambda_s = lambda o: (o["qa"]*two(21) + 2816)*two(-80) if fixed(o) else AB.lambda_s(o)
spare = lambda o, eps: 204*two(-14) + (lambda_s(o) + lambda_1(o, eps) + two(-14) + 2816*two(-112.8))/mp.ln2
def terms(o, passing, pk, eps):
    """Levels, the loss, the terms of the key check, the bits lost and Lambda_s."""
    pool = holders(o)*o["qa"]*65536*mpf(pk); lv = levels(o, pool); L = loss(o, lv, pool, eps); r = 1 - two(-14); far = 2*pool*o["ng"]*lv[2]
    key = 41*two(-130) + far if fixed(o) else mp.exp(2816*count_v(o)*two(-80))*(41*two(-130))**r + mp.exp(lambda_s(o))*far**r
    return lv, L, key, L[0] - log2(passing) + spare(o, eps), lambda_s(o)
def flip(o):
    M = mp.exp(o["lm"]*two(-16)); return float(mp.log(1 + 1/(M - 1 if o["nk"] == o["ng"] else min(M - 1, o["nk"]*(M - 1) - 1)), 2))
