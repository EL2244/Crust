"""Constants of the proof of Rime for a fixed set under a cap.

Run: python3 rime_capped_constants.py   (about a minute)
Widths are those of the summed nonce; one signer has them over sqrt(T). A set I holds m refined places in each of six rows.
"""
import importlib
import itertools
import sys
from functools import lru_cache
from math import exp, lgamma, log, log2, pi, sqrt
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.special import log_ndtr, logsumexp

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "rime"))
ln_ideal = lru_cache(None)(importlib.import_module("_renyi").ln_ideal)
q, LN2, ok = 8380417, log(2), []
def check(name, holds): ok.append(bool(holds)); print(("ok   " if holds else "FAIL ") + name)
ln_choose = lambda n, k: lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)
dual_width = lambda w: q/(sqrt(2*pi)*w)

def ln_dual(w1, parts):
    """ln of a bound on the mean dual sum at deviations w1 and (width, places) in the second part, for one set of places."""
    s1, wide, narrow = dual_width(w1), dual_width(max(w for w, n in parts)), dual_width(min(w for w, n in parts))
    extra, terms = sum(n*log(dual_width(w)/wide) for w, n in parts), []
    for j in range(256):
        r = 6*ln_ideal(narrow, j); a = r + log(-np.expm1(-r)) if r > 0 else -np.inf
        terms.append(ln_choose(256, j) + 5*(ln_ideal(s1, j) - (256 - j)*log(q)) + min(a, extra + 6*ln_ideal(wide, j)))
    return logsumexp(terms)
G = np.arange(1, 500, 0.25)
def ln_narrow(ln_eps, z1, z):
    """ln of the bound on the dual sum after narrowing one direction to the share z, from a sum eps at the share z1."""
    a = ln_eps + z1*G*G/(2*(1 - z1)) - log(z)/2
    b = np.log1p(exp(ln_eps)) - log(z)/2 + LN2 + log_ndtr(-G*sqrt(z))
    return np.logaddexp(a, b).min()

print("1. smoothing")
check("Rime's mean sum 2^-353.86 returns", abs(ln_dual(sqrt(32)*1183, [(1183, 1536)])/LN2 + 353.86) < 0.01)
print("T, widths (first, coarse, fine), m: share z1, log2 of the sum for all sets but with chance 2^-200; least z for errors 2^-10, 2^-20, 2^-64, 2^-100")
worst = 0
for T, (s1, a, b, m) in itertools.product((7, 9, 13, 17, 25), ((120000, 32000, 12000, 50), (136000, 40000, 15000, 40))):
    best = None
    for z1 in ((0.14,) if T <= 17 else (0.2,)):
        r = sqrt(z1/T); e = ln_dual(s1*r, [(a*r, 1536 - 6*m), (b*r, 6*m)]) + 6*ln_choose(256, m) + 200*LN2
        if e > -110*LN2: continue
        zs = [next((z for z in np.geomspace(1e-4, z1, 150) if ln_narrow(e, z1, z) < -k*LN2), z1) for k in (10, 20, 64, 100)]
        if best is None or zs[1] < best[2][1]: best = (z1, e/LN2, zs)
    print("  %d, (%d, %d, %d), %d: %.2f, %.0f; %s" % (T, s1, a, b, m, best[0], best[1], ", ".join("%.4f" % z for z in best[2])))
    if T <= 17: worst = max(worst, best[2][1])
check("up to 17 signers a share of 2^-8 errs by under 2^-20", worst <= 2.0**-8)
r = sqrt(0.03/17); check("control seen to fail: at the share 0.03 and T = 17 the sum is not small", ln_dual(136000*r, [(40000*r, 1296), (15000*r, 240)]) + 6*ln_choose(256, 40) > 0)
rng = np.random.default_rng(1); pts = np.array([p for p in itertools.product(range(-9, 10), repeat=3) if any(p)], float); B = rng.normal(size=(3, 3)) + 2.2*np.eye(3)
x = pts @ B; n2 = (x*x).sum(1); z1, z = 0.3, 0.02; eps = np.exp(-2*pi*pi*z1*n2).sum(); u = x[np.argsort(n2)[:40]]; u /= np.linalg.norm(u, axis=1)[:, None]
true = max(np.exp(-2*pi*pi*(n2 - (1 - z)*(x @ v)**2)).sum() for v in u); bound = exp(ln_narrow(log(eps), z1, z))
print("  toy lattice of rank 3: sum at z1 %.2g, narrowed %.3g, bound %.3g" % (eps, true, bound))
check("toy: the bound holds along the shortest vectors", true <= bound); check("control seen to fail: the sum at z1 alone is no bound", true > eps)

print("2. normalisers on grids of step D with 16 n D = q - 1")
ripple = lambda rho: 2*sum(exp(-2*pi*pi*k*k*rho*rho) for k in range(1, 6))
def norm(u, D, s):
    k = np.arange(-40, 41) + int(u//D); g = k*D + k//((q - 1)//D); return np.exp(-(g - u)**2/(2*s*s)).sum()*D/(s*sqrt(2*pi))
D = 16368; s = 0.6*D; us = np.concatenate([np.linspace(-3*D, 3*D, 4001), rng.uniform(0, q, 2000)]); vals = np.array([norm(u, D, s) for u in us])
print("  step %d, width 0.6 steps: largest %.7f, bound %.7f, least %.7f" % (D, vals.max(), 1 + ripple(0.6), vals.min()))
check("the largest normaliser over real centres, the long gap included, is under the bound", vals.max() <= 1 + ripple(0.6) + 1e-12)
check("control seen to fail: with a short gap in place of the long one the bound fails", max(np.exp(-((np.arange(-40, 41)*D - (np.arange(-40, 41) > 0)) - u)**2/(2*s*s)).sum()*D/(s*sqrt(2*pi)) for u in (0, 0.5, 1)) > 1 + ripple(0.6))
print("  steps:", [d for d in range(1000, 33000) if 523776 % d == 0])
print("  width over step: ripple, draws per kept nonce (1,536 places), share dropped by one signer (240 places)")
for rho in (0.5, 0.55, 0.6, 0.65, 0.7, 0.75, 0.8, 0.85, 0.9): print("   %.2f: %.2g, %.3g, %.2g" % (rho, ripple(rho), ((1 + ripple(rho))/(1 - 1/q))**1536, 1 - (1 + ripple(rho))**-240))
print("3. fresh inputs: the top four bits of the places outside I give 16^(6m - 1536) for one input, 2^%d at m = 50" % (4*(300 - 1536)))

print("4. filters on 20,000 challenges")
def challenges(k):
    c = np.zeros((k, 256)); at = np.argsort(rng.random((k, 256)), axis=1)[:, :49]; np.put_along_axis(c, at, rng.choice([-1.0, 1.0], (k, 49)), axis=1); return c
twist = np.exp(1j*pi*np.arange(256)/256); spec = lambda c: abs(np.fft.ifft(c*twist, axis=1)[:, :128]*256)**2
p = spec(challenges(20000)); auto = ((p - 49)**2).mean(axis=1)/2
print("  share over the bound on c c*:", ", ".join("%d: %.4f" % (b, (auto > b).mean()) for b in (1250, 1500, 1750, 2048)), "| on the peak:", ", ".join("%d: %.4f" % (b, (p.max(axis=1) > b).mean()) for b in (343, 392, 490, 640)))
check("30.5% lie over 1,250, as printed for the ramp", abs((auto > 1250).mean() - 0.305) < 0.012)

print("5. the sampled check: n p for a level at which at most k of n samples may lie, at confidence 2^-130")
upper = lambda k: brentq(lambda y: y - k - (k*log(y/k) if k else 0) - 130*LN2, max(k, 1e-9), 10*k + 1000)
print("  " + ", ".join("%d: %.0f" % (k, upper(k)) for k in (0, 10, 100, 1000, 10**4, 10**5)))
check("with no sample above a level the bound is 90.1/n", abs(upper(0) - 90.11) < 0.01)

print("6. the far tail, over keys: Omega(chi) = ln E exp(chi x) with both norms checked at one deviation (the second row has stock pieces and no test of norms); 400 pairs (I, c)")
def times(c): return np.stack([np.concatenate([-c[256 - i:], c[:256 - i]]) for i in range(256)], axis=1)
for s1, a, b, m, a1, a2 in ((136000, 40000, 15000, 40, 6.5, 1.65), (136000, 40000, 15000, 40, 2.582, 2.582)):
    w1, wa, wb = a1*a1/s1**2, a2*a2/a**2, a2*a2/b**2; mean = 49*(1280*w1 + 6*(m*wb + (256 - m)*wa)); mu = (49*w1/mean, 49*(m*wb + (256 - m)*wa)/256/mean); ev = []
    for c in challenges(400):
        C = times(c); e2 = []
        for row in range(6):
            d = np.full(256, wa); d[rng.choice(256, m, replace=False)] = wb; e2.append(np.linalg.eigvalsh(C.T @ (d[:, None]*C))/mean)
        ev.append((np.tile(np.repeat(spec(c[None])[0], 2), 5)*w1/mean, np.concatenate(e2)))
    th = 1.0 if a1 > 3 else 0.0; R = (1280 + sqrt(2560), 1536 + sqrt(3072)); out = []
    for chi in (40, 50, 60, 80, 90, 100):
        y = [[1 - 2*chi*(e - th*u) for e, u in zip(pair, mu)] for pair in ev]
        om = np.sort([-sum(np.log(v).sum() for v in pair)/2 + chi*th*(mu[0]*R[0] + mu[1]*R[1]) if min(v.min() for v in pair) > 0 else np.inf for pair in y])[395].item()
        out.append((round((om + 130*LN2 + 7*log(10))/chi, 2), round((om + 130*LN2 + 144*LN2)/chi, 2), chi, round(om, 1)))
    print("  key widths (%.2f, %.2f): x at which 2^130 exp(Omega - chi x) is 10^-7 and 2^-144; chi; Omega that 99%% pass:" % (a1, a2), min(out), "deviation over keys %.3f" % np.mean([sqrt(2*sum(((e - th*u)**2).sum() for e, u in zip(pair, mu))) for pair in ev]))

print("7. precision: log2 of the logarithm of the divergence of order 2^14, which the premise on draws holds to -80")
two = lambda p, e, a=2**14: a*e*e*p/(2*(1 - p))      # a chance p, off by the share e, to second order
cost = lambda w, n, t: (log2(2**13*(2*2.0**-w)**2), log2(two(1 - 2**-20, 1536*2.0**-n)), log2(two(1 - 2**-21, 300*2.0**-n)), (log_ndtr(-t) + LN2)/LN2)
print("  weights within 2^-48: %.1f; normalisers within 2^-68, coarse and fine chance: %.1f, %.1f; tails cut at 11 deviations: %.1f" % cost(48, 68, 11))
check("these meet the premise", max(cost(48, 68, 11)) < -80)
check("control seen to fail: normalisers within 2^-48 do not", max(cost(48, 48, 11)) > -80)
print("  Lambda_s at 2^44 attempts: 2^%.1f nats; no kept draw in 2^10 at the chance 0.05: 2^%.1f, and in 2^12: 2^%.1f" % (log2(2.0**65 + 2816) - 80, 1024*log2(.95), 4096*log2(.95)))
print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
