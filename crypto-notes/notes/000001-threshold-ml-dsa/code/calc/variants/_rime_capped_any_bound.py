"""The terms of Theorem 1 of proofs/rime-capped-any.md at a row in integers. Each rounding goes to the safe side, at 300 bits unless a float is named."""
from fractions import Fraction as Fr
from math import ceil, comb, lcm, log2, sqrt

import numpy as np
from mpmath import mp, mpf

import _rime_capped as RC
from _rime_capped_bound import Qn, costs, lg, ln_cdf, omega0, p_ok, rip, round_bound, round_direct, exp_error, smooth, two, widths, mean_shift
from _rime_capped_mirror import G, q

stock = lambda o: o["gam"] == 0
ledger = lambda o: (o["f1"], o["f2"]) != (1024, 1024)
eta = lambda o: mpf(1)/4 if ledger(o) else mpf(0)
holders = lambda o: o["n"] - o["t"] + 1
most = lambda o: min(o["t"], holders(o))
sets = lambda o: comb(o["n"] - 1, o["t"] - 1)
ell = lambda o: (holders(o)*sets(o) - 1).bit_length()
def den(o): x = lcm(*range(1, most(o) + 1)); return x//(x & -x) << 12
# ---- the sharing ----
def classes(o):
    """For each number h of holders among the signers: the pieces of a signer with this h, and their weight in its rest. Then the same for each kind (k, k') of group."""
    T, N, g = o["t"], o["n"], holders(o)
    pieces = [(comb(T - 1, h - 1)*comb(N - T, g - h), Fr(1, h) - sum(Fr(w, 2**12)*comb(h - 1, j)*comb(g - h, k - 1 - j) for k, _, ws in o["sizes"] for j, w in enumerate(ws))) for h in range(1, most(o) + 1)]
    return pieces, [(k, v, comb(T - 1, j)*comb(N - T, k - 1 - j), Fr(w, 2**12)) for k, v, ws in o["sizes"] for j, w in enumerate(ws)]
def m0(o):
    p, gr = classes(o); return (1 if stock(o) else Fr(o["gam"], 256))*sum(c*w*w for c, w in p) + sum(Fr(v, 256)*c*w*w for _, v, c, w in gr)
precision = lambda o: 1 if stock(o) else Fr(256, o["gam"]) + sum(Fr(256*comb(holders(o), k), v) for k, v, _ in o["sizes"])
sigma2 = lambda o: [Fr(20 << 20, 3)]*2 if stock(o) else [Fr(o["p1"]), Fr(o["p2"])]      # in units of 2^-20
rest = lambda o: [ceil(m0(o)*x) for x in sigma2(o)]
draws = lambda o: [] if stock(o) else [(v*p, 256) for v in [o["gam"]] + [v for _, v, _ in o["sizes"]] for p in (o["p1"], o["p2"])]      # the variances of pieces and noises, part by part
count_v = lambda o: comb(o["n"], o["t"] - 1) + sum(comb(o["n"], k) for k, _, _ in o["sizes"])
# ---- grids ----
def normalisers(o):
    """N over the bound on the normaliser, at the coarse grid and at the fine grid for eta' = 0 and eta; the chances to keep at V_A and at V_A - eta V_B; the chance to keep at Refine."""
    VA, VB, V2, dA, dB = widths(o); NA, NB = two(64)/(o["ca"]*mp.sqrt(2*mp.pi*VA)), two(64)/(o["cb"]*mp.sqrt(2*mp.pi*V2(0))); e = eta(o)
    hat = (1 + rip(VA - e*VB, dA))*(1 + two(-30))/dA
    return NA*dA/(1 + rip(VA, dA)), [NB*dB/(1 + rip(V2(x), dB)) for x in (0, e)], [(16*o["l"]/(q*x))**1536 for x in (NA, hat)], (1/(NB*dB))**(6*o["m"])
def smoothing(o): return smooth(1, dict(s1=sqrt(2**40/o["b1"]), sa=sqrt(2**40/o["ba"]), sb=sqrt(2**40/o["bb"]), nb=6*o["m"], ups=(1, int(ledger(o)))))
def hats(o):
    g = holders(o); pi = (1 - mpf(o["f1"])/1024)**2*o["b1"]*o["big1"]*two(-48), (1 - mpf(o["f2"])/1024)**2*o["big2"]*two(-40)
    return [mp.sqrt(1/(two(20)*x.denominator/x.numerator + g*p) - two(-18)*(not stock(o))) for x, p in zip(sigma2(o), pi)], pi
# ---- the key check ----
def nu_delta(o):
    """A bound on the shift of a vector whose entries are at most 2^-11 in size, for challenges that pass."""
    return mp.sqrt((o["f1"]**2*o["b1"]*490*1280 + o["f2"]**2*(o["ba"]*490*1536 + (o["bb"] - o["ba"])*min(490*1536, 6*o["m"]*49**2)))*two(-82))
def levels(o, pool, Z=40, shift=None, lc=None):
    """The squared levels, with Z - len(counts) more at the count 0 and nu_Z last, and the bounds p_z. pool is g Q_a J p_ok."""
    n, om, chi, d, l = o["nc"], omega0(o), o["chi"], nu_delta(o) if shift is None else shift, ell(o) if lc is None else lc
    x = [(mp.sqrt((o["lv"] + z*o["dl"])*two(-24)) + d)**2 for z in range(len(o["counts"]))]; more = Z - len(x)
    bend, last = (om + (131 + l)*mp.ln2 + mp.log(n/90.))/chi, (om + (258 + l)*mp.ln2 + mp.log(pool))/chi; a = more*3//8
    x += [x[-1] + (bend - x[-1])*(i + 1)/a for i in range(a)]; x += [bend + (last - bend)*(mpf(i + 1)/(more - a + 1))**1.5 for i in range(more - a + 1)]; p = []
    assert len(x) == Z + 1 and all(u < v for u, v in zip(x, x[1:]))
    for z, v in enumerate(x[:-1]):
        c, far = o["counts"][min(z, len(o["counts"]) - 1)], mp.ln2 + om - chi*v; lo, hi = mp.log(max(mpf(c)/n, two(-300))), mpf(0)
        for _ in range(30):
            mid = (lo + hi)/2; lo, hi = (lo, mid) if ln_cdf(n, c, mp.exp(mid)) - max(0, mid - far) <= -(130 + l)*mp.ln2 else (mid, hi)
        p.append(mp.exp(hi))
    return x, p, two(131 + l)*mp.exp(om - chi*x[-1])
ORDERS = ((512, 4), (512, 8), (1024, 4), (1024, 8), (1024, 16), (2048, 4), (2048, 8), (2048, 16), (4096, 8), (4096, 16), (4096, 32), (8192, 8), (8192, 16), (8192, 32), (16384, 16), (16384, 32), (16384, 64))
def search(o, lv, pool, lm): return RC.nats(1.0, float(lm), holders(o)*o["q"], float(pool), (np.array(lv[0], float), 0, np.array(lv[1], float)), 2**-8, orders=ORDERS, most=most(o))
def loss(o, lv, pool, eps, lm=None, d0=two(-57), hs=None):
    """Lambda / (a ln 2) + 204 / a_0 with all terms, at the order, split and threshold that a search in floats names; then these three and the clipped mass at nu_Z."""
    x, p, _ = lv; lm = o["lm"]*two(-16) if lm is None else lm; e1, en = two(ceil(eps[0])), (1 + two(ceil(eps[1])))/(1 - two(ceil(eps[0]))); g = holders(o)
    _, a, R, g0, _ = search(o, lv, pool, lm); g0 = mpf(g0*a); M = mp.exp(lm); c = [costs(v, lm, a, en, e1, d0) for v in x]; worst = 0
    for h in hs or range(1, most(o) + 1):
        psi = [(1 - M**-h)*mp.exp(h*R*f) + M**-h*mp.exp(h*R*f + h*R*max(r - g0, 0)) - 1 for _, f, r in c]
        worst = max(worst, (psi[0] + sum(p[z]*(psi[z + 1] - psi[z]) for z in range(len(p))))/(h*R))
    L = g*o["q"]*g0 + (1 + two(-74))*pool*worst + a*lambda_1(o, eps)
    return L/(a*mp.ln2) + 204/(a*(1 - mpf(1)/R)), a, R, g0, c[-1][0]
lambda_1 = lambda o, eps: 2**24*holders(o)*o["qa"]*two(ceil(eps[0]) + 2)
lambda_s = lambda o: (holders(o)*o["qa"]*two(21) + 2816*2**holders(o))*two(-80) + 1536*holders(o)**2*two(-105)
def terms(o, passing, pk, eps):
    """Levels, the loss, eps_good + eps_Z, the bits lost and Lambda_s."""
    pool = holders(o)*o["qa"]*65536*mpf(pk); lv = levels(o, pool); L = loss(o, lv, pool, eps); r = 1 - two(-14)
    key = mp.exp(2816*count_v(o)*two(-80))*(41*two(-130))**r + mp.exp(lambda_s(o))*(2*pool*lv[2])**r
    return lv, L, key, L[0] - log2(passing) + 204*two(-14) + (lambda_s(o) + lambda_1(o, eps) + two(-14) + 2816*two(-112.8))/mp.ln2, lambda_s(o)
