"""Local tests under masks beside a term that no test reads, where more honest parties answer: least counts, written tables and Pingo.

Run:  python3 term_majority.py              prints the tables and checks (about four minutes)
      python3 term_majority.py --controls   takes the damping by masks away, lengthens the written shifts by a tenth and doubles the honest count in part 4;
                                            the first three checks and the last must then fail
Part 1 reads the certificates of _reject_term.py with the other honest pieces counted into the term. Part 2 is the model of
proofs/dealt-noise.md, on the slopes of _term_rivals_slopes.json, with turns. A stands for a proof that covers 2^44 attempts.
Where all teams test, the tests take the variance 1.06/(a - f) and the angle 0.018 of term_rivals.py, and Pingo the printed m. Elsewhere both take m, a hundredth over the rest of the ramp, and the tests
one angle of 0.025, where the first check takes 0.139 and 0.02 for 17 of 25. Bytes received are counted as in term_rivals.py.
Plain rows take the rates of hints at the filter 1,250 of these tests (_ramp.py).
Part 4 keeps the slope of a row of part 2 and reads its loss at the answers that 2^44 / K sessions can give, on the leading term of Lemma 5 there and at the best order from 64 to 362.
A state answers once for each term of its session. With no term it answers two attempts, or one for each group of the row's session if these are more.
The theorem of the ramp counts four answers (proofs/rime-wider.md), and a further row takes this count.
"""
import itertools
import json
import sys
from fractions import Fraction
from functools import lru_cache
from math import ceil, comb, e as EULER, exp, log, log2, pi, sqrt
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.special import log_ndtr
from scipy.stats import norm

import _reject_term as RT
import _centred as CE
from _ramp import FIT

HERE, CONTROLS = Path(__file__).resolve().parent, "--controls" in sys.argv
rival = {"__file__": str(HERE / "term_rivals.py"), "__name__": "part"}
exec((HERE / "term_rivals.py").read_text().split("def jobs():")[0].replace('"--controls" in sys.argv', "False"), rival)
W, pingo, slope = rival["W"], rival["pingo"], rival["slope"]
q, V0, checks, G, ramp = 8380417, 2.8e6, [], lambda t, n: t * comb(n, t), lru_cache(None)(W.ramp)


def check(name, ok):
    checks.append(bool(ok))
    print("ok  " if ok else "FAIL", name, flush=True)


@lru_cache(None)
def shortest(t, n, f):
    """The least mean squared length of a linear sharing on which any t of n sign and any f lack a part of length 1 (a trace norm)."""
    def gram(d):
        return sum(Fraction(comb(f - d, a) * comb(d, b) * comb(d, c) * comb(n - f - d, t - a - b - c) * (t - a - b - c), (t - a - b) * (t - a - c))
                   for a, b, c in itertools.product(range(f - d + 1), range(d + 1), range(d + 1)) if 1 <= t - a - b - c <= n - f - d)
    g = [gram(d) for d in range(min(f, n - f) + 1)]
    value = lambda j: sum(g[d] * (-1)**h * comb(j, h) * comb(f - j, d - h) * comb(n - f - j, d - h) for d in range(len(g)) for h in range(min(d, j) + 1))
    return sum((comb(n, j) - (comb(n, j - 1) if j else 0)) * sqrt(max(value(j), 0)) for j in range(len(g)))**2 / (comb(n, t) * t * comb(n, f))


def worst_load(sizes, absent, a):
    """The share of signatures in which the busiest party tests, if a teams test, in the worst set of absent parties."""
    states = {((), absent)}
    for s in sizes:
        states = {(tuple(sorted(p + (s - c,))), left - c) for p, left in states for c in range(min(s, left) + 1)}
    full = [p for p, left in states if left == 0]
    return max(brentq(lambda x: sum(min(1, x * y) for y in p) - a + 1e-9, 0, 1) for p in full)


# ---- 1. least counts ----
EVEN, LOSSES = RT.line(RT.GATES, 6), (0.6, 1, 1.5, 2, 3)
ld_of = lru_cache(None)(lambda bits, lq: RT.best_ld(("R", bits), lq))


def cut(nu, lq, bits):
    lost = lambda k: exp(log_ndtr(-k)) - exp(nu * k + nu * nu / 2 + log_ndtr(-k - nu))
    return nu * brentq(lambda k: log(lost(k)) + lq * log(2) - log(bits * log(2)), 0, 12) * 0.97  # Theorem 1 of reject-capped.md lies about 3% under the cut


def least(n, f, m, rho, cap, widths, keep):
    a = 8.0
    for _ in range(1 if cap == 64 else 3):
        lq, out = 64 if cap == 64 else round(2 * (44 - log2(a))) / 2, []
        for bits in LOSSES:
            e = 49 * RT.D * (EVEN * RT.widen(bits))**2 / np.array(widths, float)**2 * keep
            nu, noise = sqrt(e.sum(axis=1).min() * m * (n + rho)), (0 if CONTROLS else n - f - 1) + rho
            out.append(n * (cut(nu, lq, bits) if noise == 0 else nu * float(RT.model(round(ld_of(bits, lq), 1))(log(noise), log(nu))[0, 0])))
        a = exp(min(out))
    return a


cell = lambda n, rho, geo: 192 * log2(q * sqrt((n + rho) / (2 * pi * EULER)) / geo) / 1e3  # Proposition 2 of reject-capped.md, with the term's share of the noise
print("1. Least kB in the mean over turns (attempts, testers, term), level with a stock key, at 3.2 kB for a response: no term | a free term")
L = {}
for name, here, n_all, f, kind in (("any 17 of 25", 17, 25, 8, "any"), ("a fixed 17", 17, 17, 8, "one"), ("teams of 25", 25, 25, 8, "teams"), ("all 25", 25, 25, 12, "any"), ("any 13 of 19", 13, 19, 6, "any"),
                                   ("any 7 of 10", 7, 10, 3, "any"), ("any 17 of 25", 17, 25, 5, "any"), ("any 17 of 25", 17, 25, 4, "any"), ("any 17 of 25", 17, 25, 3, "any"), ("any 17 of 25", 17, 25, 2, "any")):
    for widths, geo in (((124000, 24500), 24500), ((136000, 30000), 34527)):
        cells = []
        for cap in ("A", 64):
            rows = [((1 / (here // n) if kind == "teams" else n / here) * (a * cell(n, rho, geo) + 3.2), a, n, rho) for n in range(f + 1, here + 1) for rho in (0, 0.5, 1, 1.5, 2, 3, 4, 6, 9)
                    for m in [1 / (n - f) if kind == "teams" else shortest(n, n if kind == "one" else n_all, f)] for a in [least(n, f, m, rho, cap, widths, 0.98)]]
            x, y = min(r for r in rows if r[3] == 0), min(r for r in rows if r[3] > 0)
            L[name, f, widths[0], cap] = x, y
            cells.append("%s: %.1f (%.1f, %d) | %.1f (%.1f, %d, %g)" % (cap, *x[:3], *y))
        print(f"   {name}, {f} corrupt, widths {widths}: " + "; ".join(cells), flush=True)
print("   Theorem 4 as proved: independent parts, one form a test, no root of the challenge over 12 tau; least attempts with no term | over all terms, for 2^44 attempts and 2^64 signatures")
for n, f in ((12, 8), (17, 8), (25, 8), (25, 12), (7, 3), (13, 6)):
    for widths in ((124000, 24500), (136000, 30000)):
        keep = (1 - 12 * (n - f - 1) / RT.D) * (1 - 12 / RT.D)
        print(f"   {n} testers, {f} corrupt, {widths}: " + ", ".join("%.1f | %.1f" % (least(n, f, 1 / (n - f), 0, c, widths, keep), min(least(n, f, 1 / (n - f), r, c, widths, keep) for r in (0, 0.5, 1, 2, 3, 4, 6, 9, 14, 20, 40))) for c in ("A", 64)))

rng, twist = np.random.default_rng(3), np.exp(1j * pi * np.arange(256) / 256)
signs = rng.choice([-1.0, 1.0], (100000, 256)) * (np.argsort(rng.random((100000, 256)), axis=1) < 49)
print("   share of 100,000 uniform challenges with a root over 12 tau: %.5f" % (np.abs(np.fft.fft(signs * twist, axis=1))**2 > 12 * 49).any(axis=1).mean())

# ---- 2. written tables ----
CURVE = [(4, 2.145), (5, 1.844), (6, 1.636), (7.2, 1.475), (8.5, 1.317), (10, 1.196)]
slack = lambda n: (lambda z: 1 + .027 * z + .31 * sqrt(1 + .115 * z + .005 * z * z))(max(2.6, norm.isf(0.01 / n)))


def session(p, fit, bits, rounds, down):
    """kB sent, releases, attempts used and kB received, with down bytes for each session beside the sums; attempts and groups of a session."""
    best = None
    for n, x in itertools.product((1, 2, 4), (.05, .1, .2, .3, .4, .55, .7, .85, 1, 1.2, 1.4, 1.7, 2, 2.5, 3)):
        k = max(1, round(x / p / n)); u = 1 - (1 - p)**k; s = 1 / (1 - (1 - u * fit)**n)
        r = (s * (176 + 192 * bits * k * n + ceil(k * n / 8) + 3680 * n * u) / 1e3, s * n * u, s * k * n, s * (down + 192 * bits * k * n) / 1e3, k * n, n)
        if s * (3 - (1 - u)**n) <= rounds and (best is None or r < best):
            best = r
    return best


def written(t, dealers, f, m, rests, angle, cap, centred, rhos, rounds=5.05):
    """kB of a tester, releases, attempts used, kB received, attempts and the term, for one signature; the verifier's rate; attempts and groups of a session;
    the bits that the key allows, log2 of the releases that the row pays for, and the bits that it loses as a function of that count."""
    rho, bits, hid, z, loss = (x.ravel() for x in np.meshgrid(rhos, (10, 11), np.arange(23000 if centred else 20000, 33001 if centred else 27001, 500.), np.arange(105000, 142001, 4000.), (1.2, 1.6, 2.0, 2.6), indexing="ij"))
    round_ = (t + (rho > 0)) * (q / 2.0**bits)**2 / 12 + (rho > 0) * dealers * (q / 2**13)**2 / 12
    v2, v1 = (hid**2 - round_) / (t + rho), z * z / (t + rho)
    fit = CE.hints(hid, 50000) * CE.box(z) if centred else (1 - 2 * norm.sf(524092 / z))**1280 / (1 + np.exp(-np.polyval(FIT, hid / 1e4)))
    ok = (v2 >= 3 * V0) & (fit >= .35) & (v1 >= 48 * V0)
    rho, bits, loss, round_, v2, v1, fit = (x[ok] for x in (rho, bits, loss, round_, v2, v1, fit))
    wide = (v2 - V0) / ((50000**2 - round_) / (t + rho) - V0) if centred else 1
    parts = [(1280 * x * x / (v1 - 32 * V0), 256 * (5 + wide) * y * y / (v2 - V0)) for x, y in CURVE]
    b = (1.1 if CONTROLS else 1) * (1 + .0315 * (loss - .6)) * np.sqrt(49 * m * np.min([CE.raised(slack(rests), x / (x + y), wide) * (x + y) for x, y in parts], axis=0))
    lq, more = (39 if cap == "A" else cap), 1.1
    def need(j, lost, lr, orders):
        """The least slopes at the points j that lose at most lost bits for 2^lr releases."""
        k = 99.0
        for a in orders:
            room = a * log(2) * (lost - 204 / a - .05)
            x = np.max([slope(b[j], np.minimum((1 - V0 / v2[j]) * (1 + angle * (h - 1)) / (h + rho[j] * (1 - min(h - t + f, dealers) / max(dealers, 1))), .8), np.log2(2 * np.maximum(room, 1e-9) / a**2 / h) - lr)
                        for h in range(t - f, t + 1)], axis=0)
            k = np.minimum(k, np.where(room > 0, x, 99))
        return k
    for _ in range(4 if cap == "A" else 2):
        lr = lq + np.log2(more / fit)
        k = need(slice(None), loss, lr, (128, 181, 256, 362))
        ln = np.minimum(t * (k * b + b * b / 2), 40)
        best = min(r[:4] + (exp(ln[i]) / fit[i], rho[i], fit[i]) + r[4:] + (i,) for i in np.argsort(np.exp(ln) * bits * 290 / fit + 3700 / fit)[:12] for r in [session(exp(-ln[i]), fit[i], bits[i], rounds, 130 + (160 if rho[i] else 112) * t)] if r)
        lq, more = (44 - log2(best[2]) if cap == "A" else cap), max(1, best[1] * best[6])
    i = best[-1]
    return best[:-1] + (loss[i], lr[i], lambda x, orders=(64, 76, 90, 108, 128, 152, 181, 256, 362): brentq(lambda y: need([i], y, x, orders)[0] - k[i], .7, 30, xtol=1e-3))


check("the model returns 83, 27, 104 and 54 kB (5 of 9 with no count and at 2^30; all 25 and the ramp at 2^40 in eight rounds)",
      all(abs(x / y - 1) < .03 for x, y in ((written(5, 4, 4, 1.853, G(5, 9), .034, 64, 0, (2, 3, 4), 5.35)[0], 83), (written(5, 4, 4, 1.853, G(5, 9), .034, 30, 0, (2, 2.5, 3), 5.2)[0], 27),
                                            (written(25, 0, 12, 1.06 / 13, 25, .018, 40, 0, (0,), 8.05)[0], 104), (written(17, 8, 8, .139, G(17, 25), .02, 40, 0, (0,), 8.05)[0], 54))))
check("with a centred row it agrees with term_rivals.py to a fiftieth (all 25, the ramp and 5 of 9, at 2^40 in eight rounds)",
      (any if CONTROLS else all)(abs(written(*x, 40, 1, r, 8.05)[0] / rival["angles"](*x, 40, r)[1] - 1) < .02 for x, r in (((25, 0, 12, 1.06 / 13, 25, .018), (0,)), ((17, 8, 8, .139, G(17, 25), .02), (0,)), ((5, 4, 4, 1.853, G(5, 9), .034), (2, 2.5, 3)))))
print("2. kB sent by the busiest signer in five rounds, in the mean over turns, plain; centred (attempts; term; kB received): no term | dealt term | Pingo (attempts; kB received). Then the bytes of all dealers together")
P, pairs = {}, [2] * 11 + [3]
for name, f, a, teams, load, spare, check_share in (("any 17 of 25", 8, 17, 25, 1, 8, 1), ("12 teams of 25", 8, 12, 12, .5, 4, .5 + .5 * 5 / 13), ("all 25", 12, 25, 25, 1, 0, 1), ("23 of all 25", 12, 23, 25, 23 / 25, 2, 1),
        ("any 13 of 19", 6, 13, 19, 1, 6, 1), ("any 7 of 10, 6 test", 3, 6, 10, 6 / 7, 3, 1), ("any 7 of 10, 5 test", 3, 5, 10, 5 / 7, 3, 1), ("any 7 of 10, 4 test", 3, 4, 10, 4 / 7, 3, 1),
        *[("any 17 of 25, %d of %d teams" % (a, len(s)), f, a, len(s), worst_load(s, 8, a), f + 1, (2 * f + 1) / 17) for f, a, s in
          ((5, 6, pairs), (5, 7, pairs), (5, 8, pairs), (4, 5, [3] * 7 + [4]), (4, 6, pairs), (4, 7, pairs), (3, 4, [3] * 3 + [4] * 4), (3, 5, [3] * 7 + [4]), (2, 3, [5] * 5), (2, 4, [3] * 3 + [4] * 4))]):
    m, rests, gate = (ramp(a, teams, f), G(a, teams), (1 - load) * .032 * (f + 1)) if a < teams else (1.01 / (a - f), a, (1 - load) * .032 * (f + 1))
    own, angle = (m, .025) if a < teams else (1.06 / (a - f), .018)
    for cap in ("A", 64):
        none = [written(a, 0, f, own, rests, angle, cap, c, (0,)) if a - f > 1 else None for c in (0, 1)]
        term = [written(a, spare, f, own, rests, angle, cap, c, [r for r in (.5, 1, 1.5, 2, 3, 4, 5) if r <= spare]) if spare else None for c in (0, 1)]
        d = W.Design(25, 12, a, load, 1, a=4, kappas=1, gates=a < 25) if f == 12 else W.Design(max(2 * f + 1, a), f, a, load, max(load, check_share), kappas=1 if name[:2] == "12" else None)
        pg = pingo(d, rests if a == teams else teams * comb(teams - 1, a - 1), m, cap, cells=(10, 11))
        show = lambda r: "-" if r[0] is None else "%.1f; %.1f (%.1f; %g; %.1f)" % (load * r[0][0] + gate, load * r[1][0] + gate, r[0][4], r[0][5], load * r[0][3])
        P[name, f, cap] = [None if r[0] is None else load * r[0][0] + gate for r in (none, term)] + [pg[5]]
        print(f"   {name}, {f} corrupt, m {m:.3f}, load {load:.2f}, {cap}: {show(none)} | {show(term)} | {pg[5]:.1f}; {pg[6]:.1f} ({pg[4]:.1f}; {pg[7]:.1f}) | " + ("%.0f" % (spare * term[0][1] * 6.272) if spare else "-"), flush=True)
print("3. A neighbour: all n sign on dealt parts s / n + e_i - mean(e), in the model of wider_check_costs.py at 2^64 and five rounds: key wider by, correlation, m (n - f) | attempts, kB on independent parts; on these")
for n, f in ((9, 4), (10, 6), (15, 10), (17, 8), (19, 12), (25, 12), (25, 16)):
    x = sqrt((n - 1) * f / (n - f))
    one, two = W.all_live(n, f), W.all_live(n, f, variance=1.01 * shortest(n, n, f))
    print(f"   {n} sign, {f} corrupt: {sqrt(1 + x):.2f}, {(1 - x / (n - 1)) / (1 + x):.2f}, {shortest(n, n, f) * (n - f):.2f} | {one[0]:.0f}, {W.at_rounds(one[1], 5):.0f}; {two[0]:.0f}, {W.at_rounds(two[1], 5):.0f}")
print("4. The rows of part 2 for 2^44 attempts with no count of releases, plain; centred: kB sent under the count, attempts, groups and answers of a session, log2 releases honest and paid, bits lost, allowed")
honest = []
for rounds in (5.05, 8.05):
    for name, t, spare, f, m, rests, angle, load, least_answers in (("any 17 of 25, dealt term", 17, 8, 8, ramp(17, 25, 8), G(17, 25), .025, 1, 1), ("any 17 of 25, no term", 17, 0, 8, ramp(17, 25, 8), G(17, 25), .025, 1, 2),
                                                                  ("the same, four counted", 17, 0, 8, ramp(17, 25, 8), G(17, 25), .025, 1, 4),
                                                                  ("23 of all 25, dealt term", 23, 2, 12, ramp(23, 25, 12), G(23, 25), .025, 23 / 25, 1), ("all 25, no term", 25, 0, 12, 1.06 / 13, 25, .018, 1, 2)):
        cells = []
        for c in (0, 1):
            r = written(t, spare, f, m, rests, angle, "A", c, [x for x in (.5, 1, 1.5, 2, 3, 4, 5) if x <= spare] or (0,), rounds)
            answers = max(least_answers, r[8])
            paid = 44 + log2(min(1, answers / r[7]))
            honest.append(r[11](r[10] + CONTROLS, (128, 181, 256, 362)) - r[9])
            cells.append("%.1f, %d, %d, %d, %.1f, %.1f, %.2f, %.1f" % (load * r[0] + (1 - load) * .032 * (f + 1), r[7], r[8], answers, r[10], paid, r[11](paid), r[9]))
        print("   %s, %d rounds: " % (name, rounds) + "; ".join(cells), flush=True)
check("from six corrupt parties on, a free term lowers no least count of bytes by more than 5%", all(y[0] > .95 * x[0] for k, (x, y) in L.items() if k[1] >= 6))
check("the shortest sharings return 0.0788 (Proposition 6 at 17 with 8 corrupt), 2.21 and 2.27", abs(shortest(17, 17, 8) - (1 + sqrt(16 * 8 / 9))**2 / 289) < 1e-6 and abs(shortest(17, 25, 16) - 2.21) < .01 and abs(shortest(13, 25, 12) - 2.27) < .01)
check("at the honest count each of the %d rows of part 4 loses what its key allows, within 0.01 bit" % len(honest), (any if CONTROLS else all)(abs(x) < .01 for x in honest))
sys.exit(0 if checks == [not CONTROLS] * 3 + [True, not CONTROLS] else 1)
