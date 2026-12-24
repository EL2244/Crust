"""Further cells of proofs/lower-bounds/reject-kept.md (sections 4 and 5), and the runs on kept pieces of reject-talk.md.

Run:  python3 reject_kept_cells.py      (about four minutes on four cores)

The model, the bound, the runs and the search over widths are those of reject_kept.py. All sizes are kB of opened pieces at
750 bytes, in the mean over 17 signers. One stage takes a centred row of 60,000 beside five rows of 30,000 or 31,500, values
of our choice. Widths of two stages come from _rime_levers_rows.json. There the places of a row have two widths, and the row
takes their mean of 1/sigma^2, which is rough. A fixed coefficient of the challenge lowers tau by 1. Rows for 17 of 25 rest
on the factor 2.2, a sketch.

The count with (E) for the yes alone. Let one set G serve all challenges, and let a kept piece meet its next challenge at
the same fractions. By (F) a keep of true chance g with a move of part s then has the mass g (Q(K - s) - eta) or more on
the set x > K, which has the mass (1 + eta) Q(K) or less. So Proposition 2 holds with
(sqrt(1 + eta + eta/Q(K)) + sqrt(e/Q(K)))^2 on the right, where e is the error of the yes. Each outcome takes the weight h(s) =
(e^t Q(K - s) + e^-t Q(K + s))/2Q(K) of the reason of Corollary 3, which is least at s = -t/K, and each K >= 1.5 nu serves.
"""
import json
import sys
from math import ceil, exp, log2, pi, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.special import log_ndtr

import _reject_kept_repair as repair
import reject_kept as rk

HERE, T, KINDS = Path(__file__).resolve().parent, rk.T, ("reference", 32000, 38500)
EXACT, rk.CONTROLS = rk.loses, False  # the controls of this script are its last two checks
failed, count = [], 0


def check(name, holds, shown):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name + ": " + shown, flush=True)
    if not holds:
        failed.append(name)


near = lambda x, printed, slack: abs(x / printed - 1) < slack
listed = lambda xs, form="%.3g": ", ".join(form % x for x in xs)


def means(wide, rows):
    """The mean of 1/sigma^2 and the geometric mean over six rows, as widths: one centred row and five equal ones."""
    return ((wide ** -2 + 5 * rows ** -2) / 6) ** -0.5, wide ** (1 / 6) * rows ** (5 / 6)


def yes_alone(nu, bits, least, eta, low=0.6, slack=1):
    """Rates a of a yes, and the least chance of a loss at each, if only the yes errs by at most 2^-bits times the sum of both."""
    top = (1 + eta) * min(r * exp(-lam * nu + nu * nu / 2) for lam, r, _ in rk.cuts(bits))
    a = np.concatenate([np.geomspace(min(least, top / 4), top / 2, 40), top * rk.U[40:]])
    k, t = np.arange(max(low, 1.5 * nu), 12.4, 0.1)[:, None], rk.TS[None]
    q = log_ndtr(-k)
    h = lambda s: (np.exp(t + log_ndtr(s - k) - q) + np.exp(-t + log_ndtr(-s - k) - q)) / 2
    least_h, out = h(-t / k), 0
    for o in range(2 + round(-log2(least))):  # either loss and rate sum to over 2^-o, or the error is under 2^-(bits + o)
        e = (1 + 2 * eta) * 2.0 ** -(bits + o)
        r = (np.sqrt(1 + eta + slack * eta * np.exp(-q)) + np.sqrt(e * np.exp(-q))) ** 2
        use = r[:, 0] < 2.25
        keep = ((r * np.cosh(t) / least_h)[use, :, None] - (h(nu) / least_h)[use, :, None] * a).min((0, 1))
        out = np.maximum(out, np.minimum(1 - (np.sqrt(a) + sqrt(e)) ** 2 - np.clip(keep, 0, 1), 2.0 ** -o - a))
    return a, np.maximum(out - 2 * eta, 0)


def talk(first, second, bits, factor):
    """The count of the bound on talk for a run that stops at its first pass, over 16 signers who hold all of the variance."""
    one, two, gamma = rk.shift(first, second)
    k = np.arange(2.5, 9.5, 0.01)
    x = 2.0 ** (-bits / 2) * (1 + np.sqrt((k + 1 / k) * sqrt(2 * pi) * np.exp(k * k / 2)))
    kappa = np.minimum(2, (k + k / (k * k + 2)) * sqrt(gamma * (T - 1) * factor * (one + two)))
    fits = (T - 1) * x < 1
    return ((1 - (T - 1) * x[fits]) ** 2 / 2 * (np.exp(kappa[fits]) * (1 - x[fits])) ** (T - 1)).max()


def signatures(kind, factor, count):
    """log2 of the signatures that 2^44 attempts give at the error one over their number. count is all (whole attempts, with
    those that the outside signer refuses alone), met (those that the 16 meet) or fewest (the count of the bound on talk)."""
    def attempts(w, s, p, bits):
        if count == "fewest":
            return talk(w, s, bits, min(factor, 2.2)) / p
        first = rk.level(rk.lengths(*[2 * T * factor * x for x in rk.shift(w, s)[:2]]), bits) if count == "all" else 1
        return rk.whole(w, s, bits, factor) / (T - 1) / p / first

    return brentq(lambda bits: bits + log2(rk.widths(kind, lambda w, s, p: attempts(w, s, p, bits))[0]) - 44, 24, 44, xtol=1e-3)


LOSES = {"yes": yes_alone, "far cuts": lambda *a: yes_alone(*a, low=2.5), "no slack": lambda *a: yes_alone(*a, slack=0)}


def cell(job):
    form, kind, factor, bits, tau, more = job
    rk.TAU, rk.loses, rk.CONTROLS = tau, LOSES.get(form, EXACT), form == "short"
    rk.free.cache_clear(), rk.least_losses.cache_clear()
    if form == "repair":
        return repair.check(rk)[2]
    return rk.pieces(form if form in ("turn", "part") else "bound", kind, factor, bits, **dict(more))


if __name__ == "__main__":
    forms = {"one stage, %d" % rows: means(60000, rows) for rows in (30000, 31500)}
    stages = {}
    for key, row in json.loads((HERE / "_rime_levers_rows.json").read_text()).items():
        name, rung, t, n, cap = (key.split("|") + [""] * 5)[:5]
        if (name, t, n) == ("small, centred, 2^16 offsets", "17", "17"):
            plain, fine, wide, refined = row[5], row[6], row[8], row[9] / 1280
            stages[int(rung), int(cap)] = means(wide, (refined / fine ** 2 + (1 - refined) / plain ** 2) ** -0.5)
    forms.update({"two stages, 2^%d" % cap: stages[3, cap] for cap in (20, 24, 30)})
    forms["two stages, widest of %d stored rows" % len(stages)] = widest = max(stages.values(), key=lambda w: w[1])
    life = {(kind, factor, count): signatures(kind, factor, count) for factor in (1, 2.21) for kind in KINDS for count in ("all", "met", "fewest")}
    up = lambda bits: ceil(10 * bits) / 10
    RUNS = [(form, host) for host in (0.1, 0.5) for form in ("turn", "part")]
    YES = (("yes", 8, 17), ("yes", 4, 17), ("far cuts", 4, 17), ("yes", 8, 30), ("yes", 4, 30), ("yes", 4, 70), ("bound", 4, 70), ("no slack", 4, 17))
    jobs = ([("bound", round(w[1]), factor, 64, 48, ()) for w in forms.values() for factor in (1, 2.21)]
            + [("bound", kind, factor, 64, tau, ()) for tau in (49, 48, 47, 46) for factor in (1, 2.21) for kind in KINDS]
            + [("bound", kind, 1, 34, 49, ()) for kind in KINDS]
            + [("bound", kind, factor, up(bits), 49, ()) for (kind, factor, count), bits in life.items() if factor > 1 and count != "all"]
            + [(form, "reference", 1, 64, 49, (("least", 2.0 ** -a), ("eta", 2.0 ** -eta))) for form, a, eta in YES]
            + [(form, kind, 1, 64, 49, (("host", host),)) for kind in ("reference", "both") for form, host in RUNS]
            + [(form, "reference", 1, 64, 49, ()) for form in ("repair", "short")])
    with Pool(4) as pool:
        kb = dict(zip(jobs, pool.map(cell, jobs, chunksize=1)))
    bound = lambda kind, factor, bits=64, tau=49: kb["bound", kind, factor, bits, tau, ()]
    at = lambda w: bound(round(w[1]), 2.21, tau=48)

    print("Centred forms: second width in the mean of 1/sigma^2 and in the geometric mean; the bound at 2^-64 with tau = 48, at 17 of 17 and 17 of 25")
    for name, w in forms.items():
        print("     %s: %.0f, %.0f; %.3g, %.0f" % (name, *w, bound(round(w[1]), 1, tau=48), at(w)))
    one, wider, two = forms["one stage, 30000"], forms["one stage, 31500"], stages[3, 30]
    check("one stage on rows of 30,000: about 32,000 and 33,700", near(one[0], 32000, .01) and near(one[1], 33700, .005), listed(one, "%.0f"))
    x = [stages[3, cap][i] for i in (0, 1) for cap in (20, 30)]
    check("two stages from 2^20 to 2^30: 37,100 to 39,000, and 38,700 to 40,400", all(near(a, b, .005) for a, b in zip(x, (37100, 39000, 38700, 40400))), listed(x, "%.0f"))
    check("the bound at 17 of 25, at 33,700 and 40,400: at least 2.5 and 0.75 MB", 2500 <= at(one) < 2650 and 750 <= at(two) < 800, listed((at(one), at(two)), "%.0f"))
    check("on the wider rows of both forms: at least 1.9 and 0.5 MB", 1900 <= at(wider) < 2000 and 500 <= at(widest) < 550, listed((at(wider), at(widest)), "%.0f"))

    print("\nFixed coefficients: the six cells at 2^-64, and the share that each coefficient takes off")
    shares = []
    for factor in (1, 2.21):
        for kind in KINDS:
            x = [bound(kind, factor, tau=tau) for tau in (49, 48, 47, 46)]
            shares += [1 - b / a for a, b in zip(x, x[1:])]
            print("     17 of %d, %s: %s; %s" % (17 if factor == 1 else 25, kind, listed(x, "%.4g"), listed(shares[-3:], "%.3f")))
    check("each of the first three takes 7 to 14% off", .065 < min(shares) < .075 and .135 < max(shares) < .145, "%.3f to %.3f" % (min(shares), max(shares)))

    print("\n2^44 attempts: log2 of the signatures on all whole attempts, on those that the 16 meet, and on the fewest that the bound on talk allows")
    for factor in (1, 2.21):
        for kind in KINDS:
            print("     17 of %d, %s: %s" % (17 if factor == 1 else 25, kind, listed([life[kind, factor, count] for count in ("all", "met", "fewest")], "%.2f")))
    x = life[KINDS[0], 1, "all"], life[KINDS[0], 1, "met"], life[KINDS[2], 1, "met"]
    check("17 of 17, whole attempts: about 2^34 signatures at the reference widths, and under 2^37 on the wide rows", 33.5 < x[0] < x[1] < 34.6 and 36.5 < x[2] < 37, listed(x, "%.2f"))
    x, y = ([bound(kind, 2.21, up(life[kind, 2.21, count])) for kind in KINDS] for count in ("met", "fewest"))
    check("17 of 25, whole attempts that the 16 meet: the bound at the next tenth of a bit is under 80 kB", 60 < max(x) < 80, listed(x))
    check("17 of 25, the fewest attempts: under 120 kB", 100 < max(y) < 120, listed(y))

    print("\nThe count of the bound on talk over 16 signers, over the share that the verifier takes")
    old = lambda kind, factor, bits: rk.widths(kind, lambda w, s, p: talk(w, s, bits, min(factor, 2.2)) / p / T)[0] * rk.BYTES / 1e3
    x = old("reference", 1, 64)
    check("about 450 kB in the first cell", near(x, 450, .02), "%.0f" % x)
    x = [1 - bound(kind, factor) / old(kind, factor, 64) for factor in (1, 2.21) for kind in KINDS]
    check("at 2^-64 the cells lie about 6% under it", .04 < min(x) and max(x) < .07, listed(x, "%.3f"))
    y = [1 - bound(kind, 1, 34) / old(kind, 1, 34) for kind in KINDS]
    check("at 2^-34 they lie further under it", min(y) > max(x), listed(y, "%.2f"))

    print("\nRuns at 17 of 17 and 2^-64: in turn and with moves by parts, beside an outside signer with a tenth of an equal share, then with a half")
    x, y = ([kb[form, kind, 1, 64, 49, (("host", host),)] for form, host in RUNS] for kind in ("reference", "both"))
    check("reference widths: about 3.0, 0.94, 3.4 and 1.07 MB", all(near(a, b, .02) for a, b in zip(x, (3000, 940, 3400, 1070))), listed(x, "%.0f"))
    check("both widths free and no steering: about 35, 11.4, 40 and 13 MB", all(near(a, b, .02) for a, b in zip(y, (35000, 11400, 40000, 13000))), listed(y, "%.0f"))

    print("\n(E) for the yes alone, in the first cell")
    yes = lambda a, eta, form="yes": kb[form, "reference", 1, 64, 49, (("least", 2.0 ** -a), ("eta", 2.0 ** -eta))]
    x = yes(8, 17), yes(4, 17)
    check("at eta = 2^-17: the 16 pieces of the pass alone for rates from 2^-8, and 36 kB from 2^-4", near(x[0], (T - 1) / T * rk.BYTES / 1e3, 1e-9) and 36 <= x[1] < 37, listed(x))
    print("     from 2^-4 with cuts at K >= 2.5 only: %.2f; at eta = 2^-30, from 2^-8 and 2^-4: %s" % (yes(4, 17, "far cuts"), listed((yes(8, 30), yes(4, 30)))))
    check("at eta = 2^-70 the count returns to the bound with (E)", 1 <= yes(4, 70) / yes(4, 70, "bound") < 1.05, listed((yes(4, 70), yes(4, 70, "bound"))))
    run = kb["repair", "reference", 1, 64, 49, ()]
    check("the rule that repairs keeps, with rates from 2^-4 and D - 1 under 2^-17, lies above the count", run > x[1], listed((run, x[1])))

    print("\nControls")
    check("control: with no term eta/Q(K) the count lies above this rule, so it is no bound", yes(4, 17, "no slack") > run, listed((yes(4, 17, "no slack"), run)))
    x = kb["short", "reference", 1, 64, 49, ()]
    check("control: a shift that is a tenth shorter takes the first cell under half of its value", x < bound("reference", 1) / 2, "%.0f" % x)

    print("\n%d of %d checks hold" % (count - len(failed), count))
    sys.exit(1 if failed else 0)
