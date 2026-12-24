"""Numbers for the sections on other simulators and other terms in proofs/lower-bounds/reject-term.md.

Run:  python3 term_targets.py              prints the tables and checks
      python3 term_targets.py --controls   leaves the term's width out of the moments, takes equal signs and 32 times the
                                           error; the checks on them must then fail
T of T sign at the reference widths, b0 = 0.0203, one share of the term on both blocks, key-free, two bits lost at level 204.
_term_targets.json holds the certificates that a search found (certs in _term_targets.py) and the weights of the signs.
"""
import json
import sys
from pathlib import Path

import numpy as np
from _term_targets import bound, convex, fisher, herm, iso, keep, order, roots_hermitenorm, solve

CONTROLS = "--controls" in sys.argv
np.seterr(all="ignore")
DATA = json.loads((Path(__file__).resolve().parent / "_term_targets.json").read_text())
B0, SHARE, seen = 0.0203, np.array([11, 17]) / 28, []
chi = lambda lq: 2 * np.log(2) / 2.0**lq / 203


def check(name, holds, control=False):
    seen.append((bool(holds), control))
    print(("ok   " if holds else "FAIL ") + name, flush=True)


slopes = [solve(b, r, ("chi", 2.0 ** (-70 if CONTROLS else -75)), 30)[0] / b for b, r in ((0.15, 6), (0.0175, 5))]
check("the dual lies between the bound on squares (4.88, 4.74) and the tables (5.01, 4.85): %.3f, %.3f" % tuple(slopes), 4.88 < slopes[0] < 5.01 and 4.74 < slopes[1] < 4.85, True)
for lq, j in ((24, 12), (34, 16)):
    nu = B0 * 28**0.5
    rows = [np.exp(17 * order(nu, 11, a, (2 - 204 / a) * np.log(2) / 2.0**lq, j)[0]) for a in (130, 204, 400)]
    print("T = 17, rho = 11, 2^%d: orders 130, 204, 400: %.1f %.1f %.1f; chi squared at 2^-7.2/Q %.1f, at 4/Q %.1f" % (lq, *rows, np.exp(17 * solve(nu, 11, ("chi", chi(lq)), 18)[0]), np.exp(17 * solve(nu, 11, ("chi", 4 / 2.0**lq), 18)[0])))

# The three facts on the certificate, by exact quadrature on two coordinates.
x, w = roots_hermitenorm(14)
w, kap, rho, b = w / w.sum(), np.array([0.3, 0.1]), 2.0, np.array([0.7, 0.5, 0.4])
circle, fact = 0.4 * np.exp(2j * np.pi * np.arange(32) / 32), np.sqrt([1, 2, 6]) / kap.sum() ** (np.arange(1, 4) / 2)


def series(zv, vv, r):
    t, out = circle[:, None], 0
    for z, v, k in zip(zv, vv, kap):
        lin, a = -t * v, t * t * k
        out = out + lin * z - a * z * z / 2 - (lin - a * z) ** 2 * r / (2 * (1 - r * a)) - np.log(1 - r * a) / 2
    return (b * fact) @ (np.fft.fft(np.exp(out), axis=0)[1:4] / 32 / 0.4 ** np.arange(1, 4)[:, None]).real


g2, w2 = [a.ravel() for a in np.meshgrid(x, x)], np.outer(w, w).ravel()
back = w2 @ series([0.8 + rho**0.5 * g2[0], -1.1 + rho**0.5 * g2[1]], [0.5 + 0 * w2, 0.2 + 0 * w2], rho) - series([np.array([0.8]), np.array([-1.1])], [np.array([0.5]), np.array([0.2])], 0.0)[0]
mean = w2 @ series([2.0 + 0 * w2, -0.7 + 0 * w2], [kap[0] ** 0.5 * g2[0], kap[1] ** 0.5 * g2[1]], rho)
check("the noise returns W (error %.1e), and the mean over keys is 0 (%.1e)" % (back, mean), abs(back) < 1e-6 and abs(mean) < 1e-6)
g4, w4 = [a.ravel() for a in np.meshgrid(x, x, x, x)], np.einsum("i,j,k,l", w, w, w, w).ravel()
psi = series([3**0.5 * g4[0], 3**0.5 * g4[1]], [kap[0] ** 0.5 * g4[2], kap[1] ** 0.5 * g4[3]], rho)
xi = (1 if CONTROLS else 3) * (kap[0] * g2[0] ** 2 + kap[1] * g2[1] ** 2) / kap.sum()
top = np.einsum("j,jq,jn->qn", b, xi[None, :] ** (np.arange(1, 4)[:, None] / 2), herm(3, x)[1:])
ratio = [(w4 @ psi**m) / (w2 @ top**m @ w) for m in (2, 3, 4)]
check("moments 2, 3 and 4 over their bounds: %.3f %.3f %.3f" % tuple(ratio), max(ratio) <= 1, True)

print("every key-free simulator: least attempts under the filter and at every challenge; the best table on one score")
good = True
for lq in (24, 30, 34, 64):
    line = []
    for t in (9, 13, 17):
        got = []
        for m2 in (2.706, 49):
            f, cs = DATA["certs"]["%d|%d|%g" % (t, lq, m2)]
            e = B0**2 * (t + f * t) * SHARE
            got.append(np.exp(t * min(bound(e, 1 + f * t, a1, (2 - (204 / a2 if a2 else 0)) * np.log(2) / 2.0**lq, len(v) - 1, m2, given=v)[0] for a1, a2, m, v in cs)))
        one = min(np.exp(t * solve(B0 * (t + f * t) ** 0.5, f * t, ("chi", chi(lq)), 30 if lq > 40 else 20)[0]) for f in (0.55, 0.7, 0.85))
        good &= got[1] < got[0] < one
        line.append("T = %d: %.4g; %.4g; %.4g" % (t, *got, one))
    print("  2^%d: " % lq + " | ".join(line), flush=True)
check("each bound lies under the table", good)

print("the isotropic model, T = 17, rho = 11, d = 1,390 and 200: dual, primal and its error in bits over the budget")
for lq in (24, 34):
    one, r = solve(B0 * 28**0.5, 11, ("chi", chi(lq)), 20)[0], [iso(B0 * 28**0.5, 11, chi(lq), d, 12, 2) for d in (1390, 200)]
    print("  2^%d: one score %.1f; " % (lq, np.exp(17 * one)) + "; ".join("%.0f, %.0f, %s" % (np.exp(17 * a), np.exp(17 * p), "under 1" if e < 1 else "over 1") for a, p, e in r), flush=True)
    check("another target gains under 3% at d = 1,390 and over 5% at d = 200", 0 < 17 * (one - r[0][0]) < 0.03 and 17 * (one - r[1][0]) > 0.05)

print("a term of signs, the bound: attempts at T = 17, rho = 11 for p4 = 0, 0.003, 0.01, 0.03")
for lq, j in ((24, 12), (34, 16), (64, 24)):
    eps = np.log(2) / 2.0**lq
    v = np.array(DATA["order"][str(lq)])
    print("  2^%d: " % lq + " ".join("%.1f" % np.exp(17 * keep(B0 * 28**0.5, 11, 204, eps, v, p)[0]) for p in (0, 0.003, 0.01, 0.03)), flush=True)

def chance(ratio, cap=0.01, m2=2.706):
    """The chance that the fourth powers sum to over cap rho^2: Chernoff on the lengths of the blocks, Chebyshev on the sum."""
    d, e2 = np.array([1280.0, 1536.0]), np.array([11, 17]) / 28
    w = e2**2 * ratio
    gaps = [(x, cap * (1 - x) ** 2 - (w * 3 / d).sum()) for x in np.linspace(0.02, 0.6, 300)]
    return min(np.exp(-x * x * d / (4 * m2)).sum() + (w * w * 96 * m2 / d**3).sum() / gap**2 for x, gap in gaps if gap > 0)


odds = (chance(1), chance(0.5))
print("the same with the chance of a larger sum, %.2f%% for one sign and %.3f%% for three or more: per cent by which the count falls" % (100 * odds[0], 100 * odds[1]))
for lq in (24, 34, 64):
    eps, v = np.log(2) / 2.0**lq, np.array(DATA["order"][str(lq)])
    k0, k1 = (np.exp(-keep(B0 * 28**0.5, 11, 204, eps, v, p)[0]) for p in (0, 0.01))
    print("  2^%d: " % lq + " ".join("%.1f" % (100 * (1 - ((k1 + (1 + 2 * v[-1]) * p) / k0) ** -17)) for p in odds), flush=True)

print("a term of signs, the damping: 1/J - 1 at rho = 2, 4, 6.5, 8, 10, 12, best weights; equal weights")
eff = {}
for k, rows in DATA["weights"].items():
    scaled = lambda r, u: np.array(u) / np.linalg.norm(u) * r**0.5
    eff[k] = {r: 1 / fisher(scaled(r, np.ones(int(k)) if CONTROLS else u)) - 1 for r, j, u in rows}
    print("  %s: " % k + " ".join("%.2f" % eff[k][r] for r in (2, 4, 6.5, 8, 10, 12)) + "; " + " ".join("%.2f" % (1 / fisher(np.full(int(k), (r / int(k)) ** 0.5)) - 1) for r in (2, 4, 6.5, 8, 10, 12)))
check("five signs damp by 0.088 at twelve variances: %.3f" % (1 / (1 + eff["5"][12])), abs(1 / (1 + eff["5"][12]) - 0.088) < 0.001, True)
check("no term of signs damps more than the Gaussian", all(v <= r + 1e-9 for e in eff.values() for r, v in e.items()))
slack = lambda k: 0.999 if k == "1" else 1  # at one sign the search may stop 0.1% above its least value, by the processor
for lq in (24, 30, 34):
    for t in (9, 13, 17):
        count = lambda r, e: np.exp(t * solve(B0 * (t + r) ** 0.5, e, ("chi", chi(lq)), 30 if e < 2.5 else 18)[0])
        near = lambda k: sorted(eff[k], key=lambda r: (t + r) ** 0.5 * (1 + eff[k][r]) ** -0.21)[:2]
        print("  2^%d, T = %d, one to six signs: " % (lq, t) + " ".join("%.2g" % (slack(k) * min(count(r, eff[k][r]) for r in near(k))) for k in eff), flush=True)

print("hints as any convex tilt, first order, T = 17, rho = 11, best width of five: linear; convex; convex and the rest")
for lq, j in ((24, 10), (30, 12), (34, 14)):
    out = []
    for be in (0.01, 0.03, 0.1, 0.2, 0.4):
        nu, dh = B0 * (28 * (1 + be)) ** 0.5, (2816 * be / 2.0**lq) ** 0.5
        out.append([solve(nu - 12**0.5 * dh, 11, ("chi", chi(lq)), j + 6)[0]] + [convex(nu, 11, chi(lq), dh, j, 0.01 * dh**2, dp) for dp in (0.0, 0.00195)])
    print("  2^%d: " % lq + "; ".join("%.1f" % np.exp(17 * v) for v in np.min(out, axis=0)), flush=True)
good = sum(a for a, c in seen if c or not CONTROLS)
total = sum(1 for a, c in seen if c or not CONTROLS)
print("\n%d of %d checks hold" % (good, total))
sys.exit(0 if good == (0 if CONTROLS else total) else 1)
