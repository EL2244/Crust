"""The chance that all rests pass the sampled check, for two rows of Rime under two counts for any T of N.

Run: python3 rime_capped_any_tail.py [keys]
A rest has independent Gaussian coefficients. We scale sampled vectors to a weighted norm at or under the bound of the test of norms, find the tail of the shift
by the splitting of rime_capped_tail.py, and weigh the failures by the exact density of the norm, a sum of two chi-square terms. A union bound over all rests follows.
"""
import sys
from math import comb, sqrt

import numpy as np
from scipy.stats import binom, chi2

from _rime_capped import COS, SIN
from rime_capped_any import row
from rime_capped_tail import auto, split

ok, keys = [], int(sys.argv[1]) if len(sys.argv) > 1 else 30
def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
for T, N, lq, n in ((7, 10, 24, 10**7), (9, 13, 24, 10**7)):
    r = row(3, T, N, lq, n); m = r["nb"]//6; w = np.array([(r["prior"][b]*(1 - r["ups"][b])/r[k])**2 for b, k in ((0, "s1"), (1, "sa"), (1, "sb"))]); w /= 49*(1280*w[0] + 6*(m*w[2] + (256 - m)*w[1]))
    x, c, _ = r["lv"]; fine = np.sort(np.concatenate([x[:19], (x[:17] + x[1:18])/2])); at = np.searchsorted(fine, x[:19]); rng, top, z = np.random.default_rng(N), r["om"] - r["chi"]*r["room"], r["z"]; sk = r["room"]/z
    us, fail, over = z - np.array([0, .2, .4, .8]), [], 0
    for u in list(us) + [z + .6]:
        f = []
        for k in range(keys):
            x1, x2 = rng.normal(size=(5, 256)), rng.normal(size=(6, 256)); a, b = 49*w[0]*(x1**2).sum(), 49*(m*w[2] + (256 - m)*w[1])/256*(x2**2).sum(); s = sqrt((1 + u*sk)/(a + b)); x1, x2 = s*x1, s*x2
            P, A = split(k, w[0]*auto(x1) + w[1]*auto(x2), np.concatenate([-x2, x2], axis=1), w[2] - w[1], m, fine, 200, 40, w, r["chi"], 1.0, top, COS, SIN); f.append(1 - binom.cdf(c[:19], r["n"], (P*A)[at]).prod())
        fail.append(np.mean(f))
    a, b, t = 49*w[0], 49*(m*w[2] + (256 - m)*w[1])/256, np.linspace(900, 1700, 4001); tail = lambda u: np.trapezoid(chi2.pdf(t, 1280)*chi2.sf((1 + u*sk - a*t)/b, 1536), t)
    lost = N*comb(N - 1, T - 1)*(tail(z) + sum((tail(v) - tail(u))*(f + g)/2 for u, v, f, g in zip(us, us[1:], fail, fail[1:4])))
    print("%d of %d at 2^%d: share of rests that fail a level, at 0, 0.2, 0.4 and 0.8 deviations under the bound on the norm (%.2f): %.2f %.2f %.2f %.2f" % (T, N, lq, z, *fail[:4]))
    check("all %d rests pass with chance %.2f or more, and the row takes %.2f" % (N*comb(N - 1, T - 1), 1 - lost, r["ppass"]), 1 - lost > r["ppass"] - .04)
    check("control seen to fail: 0.6 deviation over the bound %.2f of the rests fail a level" % fail[4], fail[4] > .5)
print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
