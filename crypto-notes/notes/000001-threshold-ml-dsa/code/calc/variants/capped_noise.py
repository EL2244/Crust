"""Certificates and prices for local tests beside a dealt term under a cap (proofs/dealt-noise.md, section 4), with controls.

Run: python3 capped_noise.py

Each row holds a table. The script bounds the cost of a release by Lemma 5 in every case h, tests the premises on smoothing, adds up the bits
lost at the cap, and prices a session. A key is widened by 3.15% for each bit lost beyond 0.6, from the pair (7.2, 1.475), as Glaze's rows are.
The bound B on shifts and the bounds on angles follow a model of the two key checks, which capped_noise_keys.py tests on drawn keys.
"""
import re
from math import log2
import numpy as np
from _capped_noise import Table, edges, fits, here, mass, rows, session

def parallel(r, h):
    """The cost of a release by convolution, if all h honest shifts are parallel."""
    s2 = r.lam[0] / r.hat[h - 1]; t2 = (1 - h * s2) / h; y = np.arange(-2400, 2401) * 0.01; tot = s2 + t2; v = s2 / tot; x = y / tot**.5
    sd, c, u = (1 - v)**.5, r.W * np.exp(-r.B**2 / 2) / r.p, (v**.5 * x)[:, None]
    f = (np.exp(r.B * u[:, 0] + (r.B * sd)**2 / 2) * (mass((edges[:-1] + r.B - u) / sd - r.B * sd, (edges[1:] + r.B - u) / sd - r.B * sd) @ c) * np.exp(-x * x / 2) / (2 * np.pi * tot)**.5).astype(np.longdouble)
    d = f.copy()
    for _ in range(1, h): d = np.convolve(d, f)[2400:2400 + len(y)] * 0.01
    D = np.maximum((d / (np.exp(-y.astype(np.longdouble)**2 / 2) / np.sqrt(np.longdouble(2) * np.pi)) - 1).astype(float), -1 + 1e-15); a = r.order
    return log2((np.exp(-y * y / 2) * 0.01 / (2 * np.pi)**.5 * np.where(np.abs(a * D) < 1e-4, a * (a - 1) / 2 * D * D, np.expm1(np.minimum(a * np.log1p(D), 700)) - a * D))[np.abs(y) < 20].sum())


R = rows(); good = True
print("row, cap: rho, B (needed), slope, order, log2 Xi, bits lost (allowed) | attempts, K on n terms, releases, rounds, kB of a signer, kB of a dealer")
for r in R.values():
    lost, wide = r.lost(r.order), 1 + 0.0315 * (r.loss - 0.6)
    ok = lost <= r.loss and r.need <= r.B + 5e-4 and r.smooth(r.order) and abs(r.a1 / wide - 7.2) < 0.01 and abs(r.a2 / wide - 1.475) < 0.002
    good &= ok
    print("%s, 2^%d: %.1f, %.3f (%.3f), %.2f, %d, %.1f, %.2f (%.1f) | %.1f, %d on %d, %.2f, %.1f, %.0f, %.1f%s"
          % (r.name, r.cap, r.rho, r.B, r.need, r.slope, r.order, log2(r.cost(r.order)), lost, r.loss, 1 / (r.p**r.T * r.fit), r.K, r.n, r.releases, r.rounds, r.kB, r.dealer, "" if ok else "  FAILS"))
print("all rows meet their premises:", good)
print("deviations of a signer's nonce (first, second block):", "; ".join("%s, 2^%d: %.0f, %.0f" % (r.name, r.cap, r.V1**.5, r.V2**.5) for r in R.values()))
flag = lambda r: r.order**2 / 2 * (2 * r.err * float(r.jumps @ np.exp(-np.linspace(-10, 10, 201) ** 2 / 2)) / 2.5066 / r.p + 3 * 2.0**-110) ** 2 * r.p / (1 - r.p) * 1.01
print("accept bits of 2^64 sessions cost at most 2^%.0f nats" % max(log2(flag(r) * r.T * r.K) + 64 for r in R.values()))
best = lambda r, lim: min(x[3] for n in (1, 2, 3, 4) for k in range(1, 400) for x in [session(r.p**r.T, r.fit, r.bits, k * n, n)]
                          if x[2] <= lim and min(r.lost(o, x[1] / r.releases) for o in (128, 160, 181, 200, 210, 220, 240, 256, 300, 362) if r.smooth(o)) <= r.loss)
print("kB of a signer within 4 and 8 rounds:", "; ".join("%s, 2^%d: %.0f, %.0f" % (r.name, r.cap, best(r, 4.05), best(r, 8.05)) for r in R.values()))
least = lambda r, fit, lim: min(x[3] for n in (1, 2, 3, 4) for k in range(1, 400) for x in [session(r.p**r.T, fit, r.bits, k * n, n)] if x[2] <= lim)
print("within 5.25 rounds the filter at 1,250 raises the bytes of a signer by %.1f to %.1f%%" % tuple(f(100 * (least(r, r.fit, 5.25) / least(r, fits(r.hid, r.z, False), 5.25) - 1) for r in R.values()) for f in (min, max)))
print("kB of all parties together, five rounds:", "; ".join("%s, 2^%d: %.0f" % (r.name, r.cap, r.T * r.kB + r.nd * r.dealer) for r in R.values()))
r = R["5 of 9", 64]
print("5 of 9 with no count, one term a session, 2^64 sessions: %.2f bits lost; kB within 4, 4.4, 5.3 and 8 rounds:" % r.lost(r.order, 1 / r.releases), [round(min(x[3] for k in range(1, 400) for x in [session(r.p**r.T, r.fit, r.bits, k, 1)] if x[2] <= lim)) for lim in (4.05, 4.45, 5.35, 8.05)])
print("the same with lists of 4 and of K = 20 terms, bits lost:", [round(float(min(r.lost(a, x / r.releases) for a in (48, 64, 96, 128, 181, 256, 362))), 2) for x in (4, 20)])
r = R["5 of 9", 30]
orders = [a for a in (16, 24, 32, 48, 64, 96, 128, 181, 256) if r.smooth(a)]
print("5 of 9, cap 2^30, bits lost at 1, 4, 16 and 256 times the cap:", [round(float(min(r.lost(a, x) for a in orders)), 1) for x in (1, 4, 16, 256)])
print("log2 chi^2 of one score: beside the term %.1f, one term in two responses %.1f, stripped %.1f" % tuple(log2(r.chi2(r.lam[0] * v)) for v in (1 / (1 + r.rho), (1 + r.rho) / (1 + 2 * r.rho), 1)))
print("the same at a typical shift (0.63 B^2): %.1f, %.1f, %.1f" % tuple(log2(r.chi2(0.63 * v)) for v in (1 / (1 + r.rho), (1 + r.rho) / (1 + 2 * r.rho), 1)))
print("log2 chi^2 with 2, 4 and 16 responses on one term, longest shift:", [round(log2(r.chi2(r.lam[0] * (1 + (m - 1) * r.rho) / (1 + m * r.rho))), 1) for m in (2, 4, 16)])
print("true log2 cost of a release with h = 3, 4, 5 parallel shifts at the longest length:", [round(parallel(r, h), 1) for h in (3, 4, 5)])
print("control, one dealer too few: %.0f bits lost" % r.lost(r.order, hat=[H - r.rho / r.nd * (h < r.nd) for h, H in enumerate(r.hat)]))
keep, r.lam = r.lam, [r.lam[0] * (h + 1) * 0.5 if h else r.lam[0] for h in range(r.T)]
print("control, angles unchecked (eigenvalue h / 2): %.0f bits lost" % min(r.lost(r.order), 1e6)); r.lam = keep
W = r.W.copy(); W[100] += 2.0**-10
print("control, one entry moved by 2^-10: log2 chi^2 goes from %.1f to %.1f" % (log2(r.chi2(0.27)), log2(Table(W, r.B).chi2(0.27))))
first, words = re.split(r"\n(?=\d+ of )", (here / "_dealt_noise_tables.txt").read_text())[1].split("\n", 1)
old = Table(np.array([int(x, 16) / 2.0**64 for x in words.split()]), 0.11)
print("control, the first table of _dealt_noise_tables.txt: log2 chi^2 %.1f beside its term (-75.7 in dealt_noise.out), slope %.2f (5.81)" % (log2(old.chi2(0.25)), old.slope))
fit = fits(23150, 129500)   # the widths that dealt_noise_costs.py finds for this table
print("its session of four terms with the filter at 1,250: %.0f kB" % session(old.p**5, fit, 10, 4 * round(1 / (4 * fit * old.p**5)), 4)[3])
