"""A Gibbs sampler beside the formula for the damping of mixed signs, for section 4 of proofs/lower-bounds/reject-term.md, at full size and at a quarter of it.

Run:  python3 reject_term_gibbs.py   (about ten minutes on four cores)
A view is a standard normal piece plus a term: rows of a Paley matrix times secret signs, with one share of the term on each group of places. The Fisher information J
of a place is the mean square of the piece's mean given the view, and the term damps as a Gaussian share 1/J - 1. Each run draws its rows, signs and piece, starts a chain
and takes the piece's mean over three parts of it. The product of two such means estimates J, for parts 100 sweeps apart (near) and 500 apart (far).
A chain that mixes slowly errs toward less damping, so some cases start both at the true signs and at random ones. The chain turns one sign at a time, and it slows as the weight
of a sign grows, which is the term's variance over all places per sign. The last three pairs of cases take places, shares and signs from stored points of reject_term_mixed.py,
at the next order of a Paley matrix. Capacity is the sum of log2(1 + share) / 2 over places, per sign.
Errors are standard errors over the runs. All is over the reals, with no dither. The formula is that of _mixed_signs.py.
"""
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
from _mixed_gibbs import chain, mixer, paley
from _mixed_signs import mixed, mmse
from sympy import isprime

source, seen = Path(__file__).resolve().parent / "reject_term_mixed.py", []
M = {"__file__": str(source)}
exec(source.read_text().split("FRESH, PART = ")[0], M)


def point(key):
    """Signs, places by group and shares by group at a stored point with mixed signs."""
    name, _, row, *rest = key.split("|")
    y, (t, m) = np.array(M["DATA"]["points"][key]), M["SETS"][name]
    blocks, _, fixed = M["shape"](dict(row=row, stages=int(rest[5])), y)
    th = list(np.exp(np.clip(y[[3, 4, 13 if row == "basis" else 3]], -0.38, 4.2)))
    return 2816 * float(np.clip(y[8], 1, 5)), [b[0] for b in blocks], list(np.round(M["Staged"](t, 44, 2.0, blocks, m, own=[len(blocks) - 1] if fixed else ()).shares(th), 2))


CASES = {  # signs, places by group, shares by group, runs, a start at random signs
    "full": (5624, [1280, 1296, 240], [11, 2.7, 20], 128, False),
    "full, cold": (5624, [1280, 1296, 240], [11, 2.7, 20], 32, True),
    "quarter": (1424, [320, 324, 60], [11, 2.7, 20], 256, False),
    "2.5": (7040, [2816], [12], 16, False),
    "2.25": (6344, [2816], [12], 16, False),
    "2": (5624, [2816], [12], 16, False),
    "2, cold": (5624, [2816], [12], 16, True),
}
STORED = {"14 of 20 at 2^24": "14 of 20|24|plain|mixed|one|26.0|7|1.0|2|3.7", "17 of 25 at 2^24, three stages, eight rounds": "17 of 25|24|plain|mixed|one|26.0|9|1.2|3|3.7",
          "17 of 25 on the line": "17 of 25|line|plain|mixed|one|26.0|1|1.0|2|3.7"}
for name, key in STORED.items():
    k, n, th = point(key)
    k = next(x for x in range(4 * int(k // 4) + 4, 10**4, 4) if isprime(x - 1))
    CASES.update({name: (k, n, th, 12, False), name + ", cold": (k, n, th, 12, True)})


def one(job):
    name, run = job
    k, n, th, _, cold = CASES[name]
    rng = np.random.default_rng([k, len(n), run, cold])
    means, overlap = chain(*mixer(paley(k - 1), n, th, rng), rng, run, 3, cold)
    groups = lambda x: [g.mean() for g in np.split(x, np.cumsum(n)[:-1])]
    return [overlap] + groups(means[0] * means[1]) + groups(means[0] * means[2])


def check(name, holds):
    seen.append(bool(holds))
    print(("ok   " if holds else "FAIL ") + name, flush=True)


if __name__ == "__main__":
    jobs = [(name, run) for name, c in CASES.items() for run in range(c[3])]
    with ProcessPoolExecutor() as pool:
        got = dict(zip(jobs, pool.map(one, jobs)))
    had, ratio, overlap = paley(1423).astype(np.float32), {}, {}
    check("the rows of order 1,424 are orthogonal", (had @ had.T == 1424 * np.eye(1424)).all())
    for name, (k, n, th, runs, cold) in CASES.items():
        rows = np.array([got[name, run] for run in range(runs)])
        overlap[name], (g2, bits) = rows[:, 0].mean(), mixed(n, th, k)
        g1, model = k / ((np.array(n) / (np.array(th) + g2)).sum() + (k - sum(n)) / g2) - g2, np.array(th) / g2
        print("%s%s signs on %s places, shares %s: %.2f signs per place, %.2f bit per sign (capacity %.2f), weight %.1f; %d runs from %s signs, overlap %.3f (%.2f to %.2f), by the formula %.3f" % (
            name.split(", cold")[0] + ": " if runs == 12 else "", format(k, ","), " + ".join(map(str, n)), ", ".join("%g" % x for x in th), k / sum(n), bits, np.dot(n, np.log2(1 + np.array(th))) / 2 / k, np.dot(n, th) / k, runs, "random" if cold else "the true", rows[:, 0].mean(), rows[:, 0].min(), rows[:, 0].max(), 1 - mmse(g1)))
        print("  formula " + " ".join("%.2f" % x for x in model))
        for label, j in (("near", rows[:, 1:len(n) + 1]), ("far", rows[:, len(n) + 1:])):
            d, e = 1 / j.mean(0) - 1, j.std(0, ddof=1) / runs**0.5 / j.mean(0) ** 2
            ratio[name, label] = d / model
            print("  %-7s " % label + " ".join("%.2f +- %.2f" % x for x in zip(d, e)) + "; per cent off the formula " + " ".join("%+.1f +- %.1f" % x for x in zip(100 * (d / model - 1), 100 * e / model)))
    within = lambda names, x: all(np.abs(ratio[name, label] - 1).max() < x for name in names for label in ("near", "far"))
    weight = np.sort([np.dot(n, th) / k for key in M["DATA"]["points"] if "|mixed|" in key for k, n, th in [point(key)]])
    print("weights at the %d stored points with mixed signs: %d up to 6, %d from 6 to 9, and %d from %.0f to %.0f" % (len(weight), (weight <= 6).sum(), ((weight > 6) & (weight <= 9)).sum(), (weight > 9).sum(), weight[weight > 9][0], weight[-1]))
    both = lambda k, n, th: (*mixed(n, th, k), *mixed(n, th, k, 1e4))
    print("gamma_2 and bits per sign at the fixed points from a low and a high start: at twelve variances with 5,624, 5,400 and 5,200 signs " + " | ".join("%.2f, %.3f; %.2f, %.3f" % both(k, [2816], [12]) for k in (5624, 5400, 5200)))
    gap = [high - low for key in M["DATA"]["points"] if "|mixed|" in key for g, low, h, high in [both(*point(key))] if h > 1.01 * g]
    print("%d stored points have a second fixed point, near the true signs, and it carries %.2f to %.2f bit per sign more" % (len(gap), min(gap), max(gap)))
    check("the prediction is the fixed point that carries least, which is the formula's at all stored points", min(gap) > 0)
    check("control: at 5,200 signs, or 0.98 bit per sign, it is the second one, so the formula fails there", both(5200, [2816], [12])[3] < both(5200, [2816], [12])[1])
    check("in the first five cases the sampler lies within 5% of the formula", within(("full", "full, cold", "quarter", "2.5", "2.25"), 0.05))
    light, *heavy = STORED
    check("so it does at the stored point of weight 5.7, from both starts", within((light, light + ", cold"), 0.05))
    check("at the two heavier points the starts part, so the chains do not test the formula, though by capacity the view cannot fix the signs", all(overlap[x] > 0.9 and overlap[x + ", cold"] < 0.4 for x in heavy))
    k, n, th, _, _ = CASES["full"]
    check("control: the formula at nine tenths of the signs is over 5% off the sampler", np.abs(ratio["full", "far"] * mixed(n, th, 0.9 * k)[0] / mixed(n, th, k)[0] - 1).min() > 0.05)
    slow = all(ratio[name, "near"][0] * 1.2 < ratio[name, "far"][0] < 0.8 for name in ("2", "2, cold"))
    check("control: at 0.91 bit per sign near and far part by over a fifth and lie far under the formula, so chains of this length have not mixed and do not test it", slow)
    print("\n%d of %d checks hold" % (sum(seen), len(seen)))
    sys.exit(0 if all(seen) else 1)
