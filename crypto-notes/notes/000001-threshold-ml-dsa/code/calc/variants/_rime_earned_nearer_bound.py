"""The terms of Theorems A2 and A8 in proofs/rime-earned-nearer.md at a row in integers. The field t is the size of the row, th the threshold and vs the number of vectors in the file."""
from scipy.special import ndtr

import _earned_more_present as MP
from _earned_larger_groups import Stored
from _glaze_groups import key_of
from _rime_earned_bound import *

FIELDS = ORDER + ["th", "vs", "rk"]
KAPPA, ORDER_A, SPLIT, PRICE87, CUT, D0 = 133, 384, 32, 222.1, two(-10), two(-57)
g_of = lambda o: o["n"] - o["th"] + 1
low_of = lambda o: o["t"] - o["th"] + 1
held = lambda o: range(low_of(o), min(o["t"], g_of(o)) + 1)
den_of = lambda o: lcm(*range(1, g_of(o) + 1))
offsets = lambda o: 65536*o["vs"]
pairs_at = lambda o, t: g_of(o)*comb(g_of(o) - 1, t - 1)*comb(o["th"] - 1, o["t"] - t)
ell_at = lambda o, t: MP.union(o["n"], o["t"], g_of(o), t)
def key_for(menu): return Stored(menu["h"], "mix") if menu["chained"] else key_of(menu["th"], menu["n"], menu["h"])
def factors(menu, size):
    """m_0 in each part, from the integer variances and the weights for this size."""
    k = key_for(menu); w = k.weights(size)
    return [sum(c*w[p]**2*Fr(k.steps(p[0], r/1000), 1024)/Fr(r, 1000)**2 for p, c, _ in k.terms(size)[1]) for r in menu["widths"]]
def delta(o): return mp.sqrt(mpf(o["peak"])/256*(1792*o["b1"] + 2048*o["bb"])*two(-62))/den_of(o)
def levels_at(o, t, pool, Z=40):
    """The squared levels for t holders with nu_Z last, the bounds p_z of Lemma 2 at kappa_0 + l_t, and the term at nu_Z. pool is g Q_a J p_ok ng."""
    if o["nc"]: return checked_at(o, t, pool, Z)
    om, chi, b = omega0(o), o["chi"], (KAPPA + 1 + mpf(str(ell_at(o, t))))*mp.ln2; end = 127*mp.ln2 + mp.log(pool); d = [mpf(i)/2 for i in range(24)] + [12 + (end - 12)*mpf(i)/(Z - 24) for i in range(Z - 23)]
    return [(mp.sqrt((om + b + x)/chi) + delta(o))**2 for x in d], [mp.exp(-x) for x in d[:-1]], mp.exp(-d[-1])
def checked_at(o, t, pool, Z):
    """The same by Lemma A3 on one class. The check reads the rounded rest, so only the mean over keys is read nu_delta lower, and Omega_0 rises by 2^-10 for the rounding in the test of norms."""
    n, om, chi, k, c = o["nc"], omega0(o) + two(-10), o["chi"], (KAPPA + mpf(str(ell_at(o, t))))*mp.ln2, o["counts"]; x = [(o["lv"] + z*o["dl"])*two(-24) for z in range(len(c))]; more = Z - len(x); a = more*3//8
    bend, last = (om + k + mp.log(n/45.))/chi, (om + k + 128*mp.ln2 + mp.log(pool))/chi; x += [x[-1] + (bend - x[-1])*(i + 1)/a for i in range(a)]; x += [bend + (last - bend)*(mpf(i + 1)/(more - a + 1))**1.5 for i in range(more - a + 1)]; p = []
    assert len(x) == Z + 1 and all(u < v for u, v in zip(x, x[1:])); far = lambda v: mp.ln2 + om - chi*(mp.sqrt(v) - delta(o))**2
    for z, v in enumerate(x[:-1]):
        y = c[min(z, len(c) - 1)]; lo, hi = mp.log(max(mpf(y)/n, two(-300))), mpf(0)
        for _ in range(24): mid = (lo + hi)/2; lo, hi = (lo, mid) if ln_cdf(n, y, mp.exp(mid)) - max(0, mid - far(v)) <= -k else (mid, hi)
        p.append(mp.exp(hi))
    return x, p, mp.exp(k + far(x[-1]))
U = np.arange(0, 32, 2.0**-11); MASS = np.append(.5, ndtr(-U[:-1]) - ndtr(-U[1:]))
def both_plus(nus, lm, t):
    """An upper sum for the mean of Theta^+ Theta'^+ at the correlation 1 / t. The conditional mean rises in the common normal, so each interval takes its right end."""
    out, r = [], 1/t
    for nu in nus:
        s = nu/sqrt(1 - 2**-8); g = s*sqrt(1 - r)*MP.plus(((lm - nu*nu/2)/s - sqrt(r)*U)/sqrt(1 - r)); out.append(MASS @ (g*g)*(1 + 1e-6) + 1e-200)
    return out
def widths_of(o): k = sqrt(o["t"]*2.0**40); return dict(fm=o["format"], T=o["t"], m=o["m"], s1=k/sqrt(o["b1"]), sa=k/sqrt(o["ba"]), sb=k/sqrt(o["bb"]))
def smoothing_of(o):
    """log2 of eps_1, of eps_n and of eps_n at half of the covariance."""
    return (*RE.smooth(widths_of(o)), MP.narrow(widths_of(o))[1])
def table(o, pk, eps, a=ORDER_A, mask=True, qa=QA):
    """For each t: the costs of a flag, gamma_t and p_z; then the largest term at nu_Z, clipped mass and squared nu_Z."""
    lm = o["lm"]*two(-16); M = mp.exp(lm); e1 = two(ceil(eps[0])); en, eo = ((1 + two(ceil(x)))/(1 - e1) for x in eps[1:]); up = (1 + e1)/(1 - e1); pool = g_of(o)*qa*offsets(o)*mpf(pk); out, far, clip, top = {}, 0, 0, 0
    for t in held(o):
        x, p, f = levels_at(o, t, pool*o["ng"]); c = [costs(v, lm, a, en, e1, D0) for v in x]; rel = [y[2] for y in c]
        if t > 1 and mask:
            n = [up**(2*t)*eo*mp.sqrt(b) + up*D0*M*mp.exp(v/2) for v, b in zip(x, both_plus([float(mp.sqrt(v))*(1 + 1e-12) for v in x], float(lm)*(1 - 1e-12), t))]; first = [-a*mp.log1p(-y[0]) for y in c]
            rel = [min(u, t*a*a/2*mp.exp(CUT)*v*v) if g_of(o)*u <= CUT else u for u, v in zip(first, n)]
        out[t] = ([y[1] for y in c], rel, p); far, clip, top = max(far, 2*pool*o["ng"]*f), max(clip, c[-1][0]), max(top, x[-1])
    return out, far, clip, top
def rate(o, pk, tb, R=SPLIT):
    """The least Gamma_0 / D + lambda over a grid of thresholds, and this threshold."""
    M = mp.exp(o["lm"]*two(-16)); k = (1 + two(-72))*offsets(o)*mpf(pk)*o["ng"]/o["nk"]
    def lam(g0):
        psi = lambda t, f, y: (1 - M**-t)*mp.expm1(t*R*f) + M**-t*mp.expm1(t*R*f + t*R*max(y - g0, 0))
        return k*max((lambda s: (s[0] + sum(p[z]*(s[z + 1] - s[z]) for z in range(len(p))))/(t*R))([psi(t, f, y) for f, y in zip(fl, rel)]) for t, (fl, rel, p) in tb.items())
    grid = np.geomspace(float(tb[low_of(o)][1][0])/4, float(max(v[1][22] for v in tb.values())), 64)
    return min((mpf(g)/o["price"] + lam(mpf(g)), mpf(g)) for g in grid)
lam_1 = lambda o, eps, qa=QA: 2**24*g_of(o)*qa*two(ceil(eps[0]) + 2)
lam_s = lambda o, qa=QA: g_of(o)*qa*two(-59) + two(-71.5)
def lost(o, pk, eps, a=ORDER_A, R=SPLIT, mask=True):
    """Bits lost on MLWE if this row attains the largest rate of its menu; the threshold, the term at nu_Z, the clipped mass and nu_Z squared."""
    tb, far, clip, top = table(o, pk, eps, a, mask); r, g0 = rate(o, pk, tb, R)
    x = (g_of(o)*QA*r + a*lam_1(o, eps))/(a*mp.ln2) + PRICE87/(a*(1 - mpf(1)/R)) + PRICE87*two(-14) + (lam_s(o) + lam_1(o, eps) + two(-14) + two(-89))/mp.ln2
    return x, g0, far, clip, top
def key_terms(rows, fars):
    r = 1 - two(-14); return mpf(101)/100*(len(rows)*41*two(-KAPPA))**r + len(rows)*two(-252) + mp.exp(lam_s(rows[0]))*max(fars)**r
def flip_at(o):
    M = mp.exp(o["lm"]*two(-16)); return float(mp.log(1 + 1/(M - 1 if o["nk"] == o["ng"] else min(M - 1, o["nk"]*(M**low_of(o) - 1) - 1)), 2))
