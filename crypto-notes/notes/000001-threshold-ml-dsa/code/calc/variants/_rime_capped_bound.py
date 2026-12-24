"""The terms of Theorem 1 of proofs/rime-capped.md at a row in integers. Each rounding goes to the safe side, at 300 bits unless a float is named."""
from math import ceil, lgamma, log, log2, sqrt

import numpy as np
from mpmath import mp, mpf
from numba import njit
from scipy.special import log_ndtr, logsumexp

import _rime_capped as RC
from _rime_capped_mirror import G, Grid, q, score
from rime_capped_costs import smooth

mp.prec = 300
two = lambda e: mpf(2)**e
lg = lambda x: float(mp.log(x, 2))
A14, ETA, ZETA = 2**14, mpf(1)/4, two(-8)
rip = lambda v, d: 2*sum(mp.exp(-2*mp.pi**2*k*k*v/d**2) for k in range(1, 9)) + two(-280)
def widths(o):
    VA, VB = two(40)/o["ba"], two(40)/o["bb"]; dA = G//o["l"]
    return VA, VB, (lambda eta: (1 - eta)*VB*(VA - VB)/(VA - eta*VB)), dA, dA//o["ratio"]
def normalisers(o):
    """N over the bound on the normaliser, at the coarse grid and at the fine grid for both eta; the chances to keep at V_A and at V_A - eta V_B."""
    VA, VB, V2, dA, dB = widths(o); NA, NB = two(64)/(o["ca"]*mp.sqrt(2*mp.pi*VA)), two(64)/(o["cb"]*mp.sqrt(2*mp.pi*V2(0)))
    hat = (1 + rip(VA - ETA*VB, dA))*(1 + two(-30))/dA
    return NA*dA/(1 + rip(VA, dA)), [NB*dB/(1 + rip(V2(e), dB)) for e in (0, ETA)], [(16*o["l"]/(q*x))**1536 for x in (NA, hat)], (1/(NB*dB))**(6*o["m"])
# ---- errors of Round ----
def exp_error(x, s, n):
    """A bound on the relative error of Exp(x', s, n) for x' <= x, where x' itself is low by up to three units."""
    rest = x**(2*n + 2)/mp.factorial(2*n + 2)*mp.exp(2*x) + (12*n + 24)*two(-127)*mp.exp(x)
    return (1 + rest + 4*two(-127)*mp.exp(2**s*x))**(2**s) - 1
def round_bound(o, fine):
    """The largest arguments, delta, alpha, the mass outside the window, the least failing mass, and the bound on the logarithm of the divergence."""
    g = Grid(o, fine); k = mpf(g.kappa[0])/g.kappa[1]; D, e, h, c = g.D, g.e, g.h, g.c*two(-64); y, tau = k*D*(D + 2*e)/2, k*e*(2*(h + 1)*D + 3*e)
    em, eS, eT = exp_error(y/16, 4, 5), exp_error(k*(D + 2*e)**2/64, 4, 4), exp_error(tau, 0, 3); eg, el, ec = exp_error(k*D*D/16, 5, 7), exp_error(2*k*e*D, 0, 7), exp_error(k*D*D/64, 4, 7)
    delta = mp.exp(ec + eS + (2*h + 1)*em + h*h*eg + (2*h + 1)*eT + h*el + two(-120)) - 1; alpha = two(-96) + 16*(h + 2)**2*two(-127)
    mu = 2*c*sum(mp.exp(-k*((h + i)*D)**2) for i in range(9))*(1 + two(-60)); n = normalisers(o); phi = 1 - 1/(n[1][0] if fine else n[0]); beta = delta + 2*h*alpha + mu; a = A14
    return dict(y=y, tau=tau, kd=k*D*D, delta=delta, alpha=alpha, mu=mu, phi=phi, div=mpf(a)/(a - 1)*(a*delta**2*mp.exp(a*delta)/2 + 2*h*alpha + mu + a*beta**2*mp.exp(a*beta/phi)/(2*phi)))
def round_direct(g, A, gap=True):
    """The logarithm of the divergence of order 2^14 at one centre, and the largest ratio of a computed chance to its exact value."""
    k, c, got = mpf(g.kappa[0])/g.kappa[1], g.c*two(-64), dict(g.weights(A, gap)); k0 = min(A//g.D, g.N - 1); f = lambda p, r: r*((p/r)**A14 - 1 - A14*(p/r - 1))
    pq = [(got.get(j, 0)*two(-96), c*mp.exp(-k*(j*g.D + g.e*(j//g.N) - A)**2)) for j in range(k0 - 2*g.h, k0 + 2*g.h + 2)]
    return mp.log1p(sum(f(*x) for x in pq) + f(1 - sum(p for p, r in pq), 1 - sum(r for p, r in pq)))/(A14 - 1), max(p/r for p, r in pq) - 1
# ---- the chance that an offset meets the bound on the score ----
@njit
def convolve(vals, w, s0):
    f = np.zeros(s0 + 1); f[0] = 1.0
    for n in range(1536):
        g = w[0]*f
        for i in range(1, len(vals)):
            v, x = vals[i], w[i]
            for s in range(v, min(s0, (n + 1)*vals[-1]) + 1): g[s] += x*f[s - v]
        f = g
    return f
def p_ok(o):
    """An upper bound, by a tilted convolution of positive floats, whose relative error is under 10^-10."""
    vals, n = np.unique(score(o), return_counts=True); th = 3.8/(np.std(score(o))*sqrt(1536)); w = n*np.exp(-th*vals); z = w.sum()
    return float((convolve(vals, w/z, o["s0"])*np.exp(th*np.arange(o["s0"] + 1) + 1536*log(z/o["l"]))).sum()*(1 + 1e-9) + 1e-200)
# ---- the key check ----
def ln_cdf(n, c, p):
    """ln of a bound on P(Bin(n, p) <= c), for c < n p: the last term over one less the ratio of terms."""
    r = c*(1 - p)/((n - c + 1)*p)
    return mp.loggamma(n + 1) - mp.loggamma(c + 1) - mp.loggamma(n - c + 1) + c*mp.log(p) + (n - c)*mp.log1p(-p) - mp.log1p(-r) if r < 1 else mpf(0)
omega0 = lambda o: o["nr"]*two(-16) - mp.log(o["fm"]*two(-o["fe"]))
def levels(o, pool, Z=40):
    """The squared levels, with Z - len(counts) more at the count 0 and nu_Z last, and the bounds p_z of Lemma 3."""
    n, om, chi = o["nc"], omega0(o), o["chi"]; x = [(o["lv"] + z*o["dl"])*two(-24) for z in range(len(o["counts"]))]; more = Z - len(x)
    bend, last = (om + 131*mp.ln2 + mp.log(n/90.))/chi, (om + 258*mp.ln2 + mp.log(pool))/chi; a = more*3//8
    x += [x[-1] + (bend - x[-1])*(i + 1)/a for i in range(a)]; x += [bend + (last - bend)*(mpf(i + 1)/(more - a + 1))**1.5 for i in range(more - a + 1)]; p = []
    assert len(x) == Z + 1 and all(u < v for u, v in zip(x, x[1:]))
    for z, v in enumerate(x[:-1]):
        c, far = o["counts"][min(z, len(o["counts"]) - 1)], mp.ln2 + om - chi*v; lo, hi = mp.log(max(mpf(c)/n, two(-300))), mpf(0)
        for _ in range(30):
            mid = (lo + hi)/2; lo, hi = (lo, mid) if ln_cdf(n, c, mp.exp(mid)) - max(0, mid - far) <= -130*mp.ln2 else (mid, hi)
        p.append(mp.exp(hi))
    return x, p, two(131)*mp.exp(om - chi*x[-1])
# ---- the step to ideal tests ----
Qn = lambda x: mp.erfc(x/mp.sqrt(2))/2
def costs(nu2, lm, a, en, e1, d0):
    M, s = mp.exp(lm), mp.sqrt(nu2/(1 - ZETA)); mu = nu2/2 - lm; x = -mu/s; plus = s*(mp.npdf(x) - x*Qn(x)); clip = en*(plus + M*d0); fl = 3*e1 + en*clip
    g = (mp.exp(-a*mu + a*a*s*s/2)*Qn(x + a*s) - Qn(x) + a*plus)/M
    return clip, a*a*fl*fl/(2*(M - 1))*mp.exp(a*fl*max(1, 1/(M - 1))), min(mp.exp(2*a*clip)*en*M*(g + a*a*d0*d0*M*mp.exp(nu2)/2), -a*mp.log1p(-clip) if clip < 1 else mp.inf)
def loss(o, lv, pool, eps, lm=None, d0=two(-57), orders=((512, 4), (512, 8), (1024, 8), (1024, 16), (1024, 32), (2048, 8), (2048, 16), (4096, 8), (4096, 16), (4096, 32), (8192, 16))):
    """Lambda / (a ln 2) + 204 / a_0 with all terms, at the order, split and threshold that a search in floats names; then these three and the clipped mass at nu_Z."""
    x, p, _ = lv; lm = o["lm"]*two(-16) if lm is None else lm; e1, en = two(ceil(eps[0])), (1 + two(ceil(eps[1])))/(1 - two(ceil(eps[0])))
    _, a, R, g0, _ = RC.nats(1.0, float(lm), o["q"], pool, (np.array(x, float), 0, np.array(p, float)), 2**-8, orders=orders); g0 = mpf(g0*a); M = mp.exp(lm); c = [costs(v, lm, a, en, e1, d0) for v in x]
    psi = [(1 - 1/M)*mp.exp(R*f) + mp.exp(R*f + R*max(r - g0, 0))/M - 1 for _, f, r in c]
    L = o["q"]*g0 + (1 + two(-74))*pool/R*(psi[0] + sum(p[z]*(psi[z + 1] - psi[z]) for z in range(len(p)))) + 2**24*a*o["qa"]*((1 + e1)/(1 - e1) - 1)
    return L/(a*mp.ln2) + 204/(a*(1 - mpf(1)/R)), a, R, g0, c[-1][0]
def smoothing(o): return smooth(1, dict(s1=sqrt(2**40/o["b1"]), sa=sqrt(2**40/o["ba"]), sb=sqrt(2**40/o["bb"]), nb=6*o["m"], ups=(1, 1)))
def hats(o):
    pi = (1 - mpf(o["f1"])/1024)**2*o["b1"]*o["big1"]*two(-48), (1 - mpf(o["f2"])/1024)**2*o["big2"]*two(-40)
    return [mp.sqrt(1/(two(20)/x + p) - two(-18)) for x, p in zip((o["x1"], o["x2"]), pi)], pi
def mean_shift(o): return 49*(1280*o["f1"]**2*o["b1"]*o["x1"] + 6*o["f2"]**2*o["x2"]*(o["m"]*o["bb"] + (256 - o["m"])*o["ba"]))/2**80
