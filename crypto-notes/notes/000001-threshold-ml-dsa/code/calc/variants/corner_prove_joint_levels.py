#!/usr/bin/env python3
"""The level that the joint test needs if a link of the chain for a new set is dropped (proofs/lower-bounds/joint-rounds.md, section 3).
Run: python3 corner_prove_joint_levels.py   (from code/calc/variants; needs numpy, scipy and mpmath; about six minutes)

A level is read in two accounts. In Glaze's, the mean lack over all attempts stays under 0.32. In the second, a quarter of the squared Hellinger distance between two keys sums to 1/2 at most,
which each simulator that reads no sign must meet. Both factors are e^level over e^level of forced draws in Glaze's account, rounded down.
Levels against a strategy are lower estimates, on typical latents and sampled challenges. The level for a choice among sets is an upper one.
This is one run on six rows. corner_prove_joint_table.py repeats the sampled cells on 16 seeds, adds the widening and the calls for a list under a hashed toss, and prints Table 4.
Controls: the normal model returns the printed levels within 2%, the sampler returns it for a kappa that is fixed before the toss, and plain samples return the share of attempts with the test off.
"""
import sys
from math import ceil, comb

from scipy.stats import chi2

from _corner_prove_joint import *

checks = []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
LONG = float(chi2.isf(2.0 ** -50, N))
rng = np.random.default_rng(7)
CELLS = {r.fmt.name: at_root(*shape(r)[:2], 37, rng, 300000) for r in (ROWS[68], ROWS[49])}
found = {}
print("row | printed; normal model; second account | hashed toss at 2^128, 2^192 | kappa after the toss: free; cut to the joined ranges; in a band of 0.25; of 0.16 | turns, all latents on one root: kappa on it; in a band of 0.25; of 0.16; flat | long latents with no peak, rounded up | a choice among all sets; 1,000 sets  (levels in both accounts, and attempts as multiples)")
for no in (68, 65, 49, 57, 58, 50):
    r = ROWS[no]
    tau, bound, big, n, h, b = shape(r)
    share, acc = SHARE[r.fmt.name], accounts(r)
    base = [plain(r, *x) for x in acc]
    x = {"base": base}
    for q in (128, 192):  # each call of the hash lists a block of attempts
        x[q] = [plain(r, c, g + log(r.units / h) - q * log(2) - log(r.k)) for c, g in acc]
    for name, *how in LATE:
        ch = Choose(*how)
        x[name] = [min(level_of(r, lambda lam, d, c: totals(r, ch, lam, rng, d, c, share), c, g, (base[0], 1.6 / big), rng)[0] for _ in range(2)) for c, g in acc]
    for name, eps, m in ROOT:
        a, lw = x[name, "law"] = common_root(r, peaked(eps, m), CELLS[r.fmt.name])
        x[name] = [solve(lambda y: float(logsumexp(lw + c(a, y))), g) for c, g in acc]
    for name, rho2 in (("usual", N), ("long", LONG)):
        a, lw = sphere(r, rho2)
        x[name] = solve(lambda y: float(logsumexp(lw + acc[0][0](a, y))), acc[0][1])
    sets = comb(r.n, r.signers)
    x["sets"], x["listed"] = (plain(r, acc[0][0], log(MOST / 2.0 ** 44 / s)) for s in (sets, min(sets, 1000)))
    found[no] = x
    cell = lambda k: "%.2f, %.2f: x%s; x%s" % (*x[k], *[down(exp(y - base[0])) for y in x[k]])
    print("%d %s | %.3f; %.3f; %.3f | %s | %s" % (no, r.name, r.level / 1000, *base, " | ".join(cell(k) for k in (128, 192, "free", "cut", "band", "narrow", *[y[0] for y in ROOT])),
          "; ".join("%.2f: x%.1f" % (x[k], ceil(10 * exp(x[k] - base[0]) - 1e-6) / 10) for k in ("long", "sets", "listed"))), flush=True)
check("the normal model lies within 2% under the printed levels", all(0 < 1 - found[k]["base"][0] / (ROWS[k].level / 1000) < 0.02 for k in found))
check("the sampler meets the normal model within 4% for a fixed kappa (control)", all(abs(found[k]["fixed"][i] / found[k]["base"][i] - 1) < 0.04 for k in found for i in (0, 1)))
check("latents of usual length with no peak return the forced level within 1% (control)", all(abs(found[k]["usual"] / found[k]["base"][0] - 1) < 0.01 for k in found))
check("a free kappa needs over twice the level", all(found[k]["free"][0] > 2 * found[k]["base"][0] for k in found))

print("Attacks at the printed level. The test is off if the cheaters' total passes the level by two deviations of the honest score, and by less than one nat more.")
for no in (68, 49):
    r = ROWS[no]
    tau, bound, big, n, h, b = shape(r)
    level, share, (edge, falls) = r.level / 1000, SHARE[r.fmt.name], switched(r)
    joint = -norm.logsf((edge + n * big * big / 2) / (sqrt(n) * big)) / log(2)
    z = np.linspace(-6, 9, 3001)
    top = lambda k: float((z * k * ndtr(z) ** (k - 1) * norm.pdf(z)).sum() * (z[1] - z[0]))
    each = next(q for q in range(1, 30) if n * big * top(2 ** q) >= edge + n * big * big / 2)
    off = lambda a, lw: float(logsumexp(lw[(a >= edge) & (a < edge + 1)])) / log(2)
    late = [off(*totals(r, Choose(0.8, None), lam / big, rng, 300, 600, share)) for lam in (0.2, 1e-9)] + [off(*totals(r, Choose(2.2, None, True), 0.2 / big, rng, 300, 600, share))]
    roots = [off(*found[no][y[0], "law"]) for y in ROOT]
    root, most = roots[0], peaked(None, 0.25)[0] / sqrt(tau) / 128 * r.derived[2]
    tried = [off(*long_flat(r, N, edge, rng, 40, 500, share, chi2.isf(p, N) / N)) for p in (0.5, 2.0 ** -19)]
    lean = [error(2 * big, b, big * big, False), error(-level, b, big * big), error(2 * big, b, big * big)]
    print("row %d: b %.4f; releases for the key with no test 2^%.1f; forced draws have the test off in 2^%.1f of the attempts, so a hashed toss takes 2^%.1f calls at %d attempts a call; with a hash for each party 2^%d calls each"
          % (no, b, falls, -joint, joint + falls - log2(r.k), r.k, each))
    print("   a free kappa after the toss: off in 2^%.1f (plain samples 2^%.1f), so 2^%.1f attempts; cut to the joined ranges 2^%.1f, so 2^%.1f" % (*late[:2], falls - late[0], late[2], falls - late[2]))
    print("   all latents on one root, under turns: off in %s, so %s attempts; largest coefficient of kappa %.0f" % (", ".join("2^%.1f" % y for y in roots), ", ".join("2^%.1f" % (falls - y) for y in roots), most))
    print("   challenges tried on fixed latents: off in 2^%.1f on the median sum and 2^%.1f on the longest 2^-19, so 2^%.0f and 2^%.0f in all" % (*tried, falls - tried[0], falls - tried[1]))
    print("   the error of a release at such a total 2^%.1f on the response (b^2/4 is 2^%.1f) and 2^%.1f with the opened sum" % (log2(lean[0]), log2(b * b / 4), log2(lean[2])))
    found[no]["attack"] = (falls, joint, late, root, most, lean)
f = found[68]["attack"]
check("row 68: the key falls after about 2^25 releases with no test, as for row 142", 24.5 < f[0] < 25.3)
check("tilted and plain samples agree within half a bit on both rows (control)", all(abs(found[k]["attack"][2][0] - found[k]["attack"][2][1]) < 0.5 for k in (68, 49)))
check("a late kappa and a single root give the key inside 2^44 attempts, in the joined range, and forced draws do not (control)", all(x[0] - min(x[2][2], x[3]) < 44 < x[0] + x[1] and x[4] < 364 for x in (found[k]["attack"] for k in (68, 49))))
check("a release with the test off errs by about b^2/4, and one at a total of zero by under 2^-80 (control)", 0.6 < f[5][0] / (shape(ROWS[68])[5] ** 2 / 4) < 1.1 and f[5][1] < 2.0 ** -80)
r = ROWS[68]
w = np.array([r.rho[0] ** 2 / r.dev1 ** 2] * r.fmt.l + [r.rho[1] ** 2 / r.dev2 ** 2] * (r.fmt.k - 1) + [r.rho[1] ** 2 / r.dev0 ** 2])
k = np.sqrt(rng.exponential(size=(20000, 128, len(w))) @ w)
dev = k.std(1) / k.mean(1)
g = spec(rng.standard_normal((13, N)))
spread = lambda k: k.std(-1) / k.mean(-1)
check("a late kappa and one on a single root meet both bands (control)", all(abs(spread(k) - eps).max() < 1e-9 for eps in (0.25, 0.16)
      for k in (Choose(0.7, eps)(g, None, 60, 1.0)[0], np.repeat(peaked(eps, 0.7), [1, 127]))))
print("honest rests on row 68: relative deviation of kappa over the roots %.2f in the mean, %.2f at the most of 20,000; long latents have %.2f times the mean square" % (dev.mean(), dev.max(), LONG / N))
print("all controls hold" if all(checks) else "A CONTROL FAILS")
sys.exit(0 if all(checks) else 1)
