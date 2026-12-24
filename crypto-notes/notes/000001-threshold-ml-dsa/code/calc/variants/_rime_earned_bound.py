"""The integer functions of specs/rime-earned.md that its rows need, and the terms of the theorems in proofs/rime-earned.md at such a row. Each rounding goes to the safe side, at 300 bits unless a float is named."""
from fractions import Fraction as Fr
from math import ceil, comb, isqrt, lcm, log, log2, sqrt

import numpy as np
from mpmath import mp, mpf

import _rime_capped_any_bound as AB
import _rime_earned as RE
from _rime_capped_bound import costs, lg, ln_cdf, omega0, rip, round_bound, round_direct, two, widths
from _rime_capped_mirror import COS, Factor, G, Grid, auto, ceil_div, enc_len, product, q, room, score, spec, top
from _rime_levers_bound import convolve
from _rime_levers_mirror import centred, reach, tri

ORDER = "number kind format t n h b1 bw ba bb l0 l ratio fine m hw ha hb cw ca cb d0 cap s0 ng nk listed peak squares k price ceiling lm x1 x2 p1 p2 gam nb1 nb2 chi a1 a2 nr fm fe nc lv dl".split()
QA = 2**44
l1 = lambda o: 5 if o["format"] == 65 else 7
scored = l1      # k - 1 equals l in both formats
terms_of = lambda o: 48 if o["format"] == 65 else 59
fixed, pieces, groups = (lambda o, k=k: o["kind"] == k for k in (1, 2, 3))
holders = lambda o: o["n"] - o["t"] + 1
most = lambda o: min(o["t"], holders(o))
sets = lambda o: comb(o["n"] - 1, o["t"] - 1)
ell = lambda o: (holders(o)*sets(o) - 1).bit_length()
def den(o): return 1 if fixed(o) else AB.den(o) if pieces(o) else lcm(*range(1, holders(o) + 1))
# ---- grids and the score ----
def normalisers(o):
    """N over the bound on the normaliser on the coarse grid, on the grid of row 0 and on the fine grid; the chance to keep a nonce; the chance to keep at Refine."""
    VA, VB, V2, dA, dB = widths(o); VW, dW, s = two(40)/o["bw"], G//o["l0"], scored(o); N = lambda c, v: two(64)/(c*mp.sqrt(2*mp.pi*v)); NA, NW, NB = N(o["ca"], VA), N(o["cw"], VW), N(o["cb"], V2(0))
    hat = lambda v, d: (1 + rip(v, d))*(1 + two(-30))/d; keep = lambda a, w: (16*o["l"]/(q*a))**(256*s)*(16*o["l0"]/(q*w))**256
    return NA*dA/(1 + rip(VA, dA)), NW*dW/(1 + rip(VW, dW)), NB*dB/(1 + rip(V2(0), dB)), [keep(NA, NW), keep(hat(VA, dA), hat(VW, dW))], (1/(NB*dB))**(s*o["m"])
def tail_of_scores(o, upto):
    """Upper bounds on the chance that the scores sum to at most 0, 1, ..., upto, by a tilted convolution of positive floats, whose relative error is under 10^-10."""
    n = 256*scored(o); vals, c = np.unique(score(o), return_counts=True); th = 3.8/(np.std(score(o))*sqrt(n)); w = c*np.exp(-th*vals); z = w.sum()
    return np.cumsum(convolve(vals, w/z, upto, n)*np.exp(th*np.arange(upto + 1) + n*log(z/o["l"])))*(1 + 1e-9) + 1e-200
p_ok = lambda o: float(tail_of_scores(o, o["s0"])[-1])
# ---- filters and admission ----
def passes(o, c): return sum(x*x for x in auto(c)[1:]) <= o["squares"] and max(spec(c)) <= o["peak"]
def slopes(o): return [ceil_div(o["chi"]*b*x, 2**19) for b, x in ((o["b1"], o["x1"]), (o["ba"], o["x2"]), (o["bb"] - o["ba"], o["x2"]), (o["bw"], o["x2"]))]
def admit_product(o, places, S, margin=36):
    """The pair (v, x) that Admit compares, with the scale taken out of x, or None at a refusal."""
    m, s, (be1, beA, beD, beW) = o["m"], scored(o), slopes(o); y1 = [2**48 + o["a1"]*2**33 - be1*x for x in S]; y0, yW = ([2**48 + o["a2"]*2**33 - b*x for x in S] for b in (beA, beW))
    if min(y1 + y0 + yW) <= 0: return None
    g = [ceil_div(2**24*beD*x, y) for x, y in zip(S, y0)]
    if sum(g) >= 2**31: return None
    kr, dg = [32*sum(g[t]*COS[j*(2*t + 1) % 512] for t in range(128)) for j in range(256)], []
    for row in places:
        d = Factor([[(a == b)*(2**60 - m*2**margin) - kr[abs(a - b)] for b in row] for a in row], m)
        if d is None: return None
        dg += d
    (v1, x1), (v0, x0), (vW, xW) = product(y1), product(y0), product(yW); v, x = product([v1]*l1(o) + [v0]*s + [vW] + dg)
    return v, x + l1(o)*x1 + s*x0 + xW - 48*128*(l1(o) + s + 1) - 30*s*m
def admit(o, places, S):
    r = admit_product(o, places, S)
    return r is not None and (r[0] << max(r[1] + o["fe"], 0)) >= (o["fm"] << max(-r[1] - o["fe"], 0))
len_a = lambda o: 128*(scored(o) + 1) + enc_len(o["l0"], 256) + enc_len(o["l"], 256*scored(o))
len_b = lambda o: enc_len(o["fine"], scored(o)*o["m"])
rb = lambda r: isqrt(400*r - 1) + 1      # the least integer at or above 20 sqrt(R)
# ---- shifts and levels ----
heavy = lambda o: ((256 - o["m"])*o["ba"] + o["m"]*o["bb"])/256      # the mean weight of a place in a scored row
def mean_shift(o): return terms_of(o)*256*(l1(o)*o["b1"]*o["x1"] + o["x2"]*(o["bw"] + scored(o)*heavy(o)))/2**60
def nu_delta(o):
    """A bound on the shift of a vector of rounding errors, for challenges that pass. The check on replicated pieces rounds to 2^-10, and small groups round to 2^-10 / den. Other rows round nothing."""
    P, s = mpf(o["peak"])/256, scored(o)
    if fixed(o) or pieces(o) and not o["nc"]: return mpf(0)
    if groups(o): return mp.sqrt(P*(1792*o["b1"] + 2048*o["bb"])*two(-62))/den(o)
    return mp.sqrt((P*256*(l1(o)*o["b1"] + s*o["ba"] + o["bw"]) + (o["bb"] - o["ba"])*min(P*256*s, s*o["m"]*terms_of(o)**2))*two(-62))
def levels(o, pool, Z=40):
    """The squared levels with nu_Z last, the bounds p_z, and 2^(131 + l_c) exp(Omega_0 - chi nu_Z^2). pool is g Q_a J p_ok ng. With no check p_z comes from Lemma 2, and a rounded rest is read nu_delta higher."""
    if o["nc"]: return AB.levels(o, pool, Z, nu_delta(o), ell(o))
    om, chi, b = omega0(o), o["chi"], (131 + ell(o))*mp.ln2; end = 127*mp.ln2 + mp.log(pool); d = [mpf(i)/2 for i in range(24)] + [12 + (end - 12)*mpf(i)/(Z - 24) for i in range(Z - 23)]
    return [(mp.sqrt((om + b + x)/chi) + nu_delta(o))**2 for x in d], [mp.exp(-x) for x in d[:-1]], mp.exp(-d[-1])
# ---- the step to ideal tests ----
PRICE = lambda o: 204 if o["format"] == 65 else 242.8 if o["number"] == 9 else 222.1      # as the proof prints them
def smoothing(o): k = sqrt(o["t"]*2.0**40); return RE.smooth(dict(fm=o["format"], T=o["t"], m=o["m"], s1=k/sqrt(o["b1"]), sa=k/sqrt(o["ba"]), sb=k/sqrt(o["bb"])))
lambda_1 = lambda o, eps: 2**24*holders(o)*QA*two(ceil(eps[0]) + 2)
def loss(o, lv, pool, eps, lm=None, d0=two(-57)):
    """Lambda / (a ln 2) + P / a_0 with all terms, at the order, split and threshold that a search in floats names; then these three and the clipped mass at nu_Z. pool is g Q_a J p_ok."""
    x, p, _ = lv; lm = o["lm"]*two(-16) if lm is None else lm; e1, en = two(ceil(eps[0])), (1 + two(ceil(eps[1])))/(1 - two(ceil(eps[0]))); Q = holders(o)*(QA//o["price"]); hs = range(1, most(o) + 1)
    _, a, R, g0 = RE.nats(1.0, float(lm), float(Q), float(pool)*o["ng"]/o["nk"], (np.array(x, float), 0, np.array(p, float)), PRICE(o), [y for y in RE.ORD if y[0] >= 256] + [(16384, 16), (16384, 32), (16384, 64)], hs)
    g0 = mpf(g0); M = mp.exp(lm); c = [costs(v, lm, a, en, e1, d0) for v in x]; worst = 0
    for h in hs:
        psi = [(1 - M**-h)*mp.exp(h*R*f) + M**-h*mp.exp(h*R*f + h*R*max(r - g0, 0)) - 1 for _, f, r in c]
        worst = max(worst, (psi[0] + sum(p[z]*(psi[z + 1] - psi[z]) for z in range(len(p))))/(h*R))
    L = Q*g0 + (1 + two(-72))*pool*o["ng"]/o["nk"]*worst + a*lambda_1(o, eps)
    return L/(a*mp.ln2) + PRICE(o)/(a*(1 - mpf(1)/R)), a, R, g0, c[-1][0]
both = lambda o: 256*(l1(o) + scored(o) + 1)
def lambda_s(o): g = holders(o); return g*QA*two(-59) + (both(o)*two(-80) if fixed(o) else two(-71.5) if groups(o) else both(o)*2**g*two(-80) + 256*(scored(o) + 1)*g*g*two(-105))
spare = lambda o, eps: PRICE(o)*two(-14) + (lambda_s(o) + lambda_1(o, eps) + two(-14) + two(-89))/mp.ln2
def terms(o, passing, pk, eps):
    """Levels, the loss, the terms of the key, the bits lost and Lambda_s."""
    pool = holders(o)*QA*65536*mpf(pk); lv = levels(o, pool*o["ng"]); L = loss(o, lv, pool, eps); r = 1 - two(-14); far = 2*pool*o["ng"]*lv[2]; good = 41*two(-130) + (two(ell(o) - 275) if pieces(o) and not o["nc"] else 0)
    key = good + far if fixed(o) else (mpf(101)/100*good**r + two(-252) if groups(o) else mp.exp(both(o)*AB.count_v(o)*two(-80))*good**r) + mp.exp(lambda_s(o))*far**r
    return lv, L, key, L[0] - log2(passing) + spare(o, eps), lambda_s(o)
def flip(o):
    M = mp.exp(o["lm"]*two(-16)); return float(mp.log(1 + 1/(M - 1 if o["nk"] == o["ng"] else min(M - 1, o["nk"]*(M - 1) - 1)), 2))
