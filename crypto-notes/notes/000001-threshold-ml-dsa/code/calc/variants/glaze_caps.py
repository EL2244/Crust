"""The cap of Glaze's key check far in the tail, and the cut of kappa, for proofs/glaze-variants.md (More signers; ML-DSA-87).

Run: python3 glaze_caps.py   (needs numpy, scipy and numba; about three minutes on four cores)

1. The rests that the check reads at 17 of 25, and what the sets of all sizes add to B.
2. The cap at the chance 0.02 over all rests: the quadratic fit of _glaze_costs.py, which extends quantiles sampled down to 2e-5, beside multilevel splitting
   (_glaze_key_check.py, four runs), at the shapes of the crate's rows. Control: the fit for the other format misses the splitting.
3. The rests of a key on which a small coefficient of kappa would leave its three digits with no cut, on the five centred rows for 17 of 25 on ML-DSA-65, by
   splitting in three runs. glaze_key_check.py counts them on the rows with no centred row, and its figure for 18 signers must return, but not at 2% more variance.
4. The check itself, with kappa rounded, cut and lifted, at the B of a row: the chance that a rest fails, times the rests of all sizes. Control: B lower by 1%.
Rests are read as normal, so their spectrum is a sum of independent gamma variables at each of the 128 pairs of roots.
"""
from fractions import Fraction
from multiprocessing import Pool

import _glaze_key_check as kc
from _glaze_costs import *


class Three(kc.Model):
    """The spectrum on the first part, the other rows and row 0, with given weights."""

    def __init__(self, row, weights, score):
        self.row, self.score = row, score
        self.shape, self.weight = (np.array(x, float)[:, None, None] for x in ([row.fmt.l, row.fmt.k - 1, 1], weights))

    def draw(self, rng, count):
        return rng.standard_gamma(self.shape, (3, count, 128))

    def chance(self, grid, floor, runs):
        ladder = self.ladder(1, 2000, 12, grid.max(), floor)
        return np.array([self.run(10 + s, 2000, 12, ladder, grid)[0] for s in range(runs)])


class Cap(Three):
    def parts(self, g):
        x = (self.weight * g).sum(0)
        return (x.mean(1) + self.row.fmt.spread / self.row.fmt.tau * x.std(1),) * 2


def form(r):
    one, two, v, v0 = shape(r.fmt, r.key, r.signers, r.bits, r.dev1, r.dev2, r.dev0)
    return one / (one + two), v / v0


def tail(job):
    """The fit, the fit for the other format, and the cap by splitting with its standard error."""
    r, load, wide = job
    count = rests(r.t, r.n)
    fit, other = own_cap(r.fmt, load, wide, count), (1 - load) / (r.fmt.k - 1 + wide)
    grid = fit + np.arange(-0.03, 0.0301, 0.005)
    found = [np.interp(-log(0.02 / count), -np.log(x), grid) for x in Cap(r, [load / r.fmt.l, other, other * wide], lambda p: p[0]).chance(grid, 1e-3 * 0.02 / count, 4)]
    return fit, own_cap(F87 if r.fmt == F65 else F65, load, wide, count), np.mean(found), np.std(found, ddof=1) / 2


def whole(r, score, more=1.0):
    """The model of a rest of this row, at 'more' times its variance."""
    row = gr.Row(r.fmt, tuple(round(1000 * x) for x in r.key), r.t, r.n, r.signers, r.dev1, r.dev2, round(r.b * 1e4), round(r.level * 1e3), r.chain, r.bits)
    (v1, v2), (d1, d2) = row.draw_variances, kc.deviations(row, more * kc.variance(row))
    v0 = v2 + Fraction((r.dev0 or r.dev2) ** 2 - r.dev2 ** 2, r.signers)
    return Three(row, [256 * d1 * d1 / v1, 256 * d2 * d2 / v2, 256 * d2 * d2 / v0], score)


def leave(job):
    """The mean count of rests of this size that leave the digits, and its standard error."""
    r, more = job
    count = r.signers * comb(r.n, r.signers)
    x = count * whole(r, lambda p: p[2] / (kc.CUT + 0.5), more).chance(np.array([1.0]), 1e-6 / count, 3)[:, 0]
    return x.mean(), x.std(ddof=1) / sqrt(3)


def fails(r):
    """The union bound at B lower by 1% and at B, with standard errors."""
    model, count = whole(r, kc.both), rests(r.t, r.n)
    x = count * model.chance(model.row.big_b ** 2 * np.array([0.99 ** 2, 1]), 1e-5 / count, 3)
    return x.mean(0), x.std(0, ddof=1) / sqrt(3)


if __name__ == "__main__":
    rows, ok = centred(), True
    moments(F65), moments(F87)
    print("1. Rests at 17 of 25: %d over all sizes, %d per party, %d for sets of 17" % (rests(17, 25), rests(17, 25) // 25, rests(17, 25, False)))
    r = rows[12]
    more = [pad(r.fmt, r.key, 17, 11, r.dev1, r.dev2, r.dev0, rest(17, 25, 17), rests(17, 25, x)) for x in (True, False)]
    print("   B on row 12 rises by %.2f%%; the cap is read at the chance %.1e" % (100 * (more[0] / more[1] - 1), 0.02 / rests(17, 25)))
    plains = [again(F87, key, 17, 25, 17, "plain") for key in (ONE, NARROW)]
    jobs = [("row %d, %s" % (no, name(rows[no])), rows[no]) for no in (12, 13, 16, 23, 26, 27)] + [("no centred row, " + name(r), r) for r in plains]
    with Pool(4) as workers:
        tails = workers.map(tail, [(r, *form(r)) for _, r in jobs])
        counts = workers.map(leave, [(rows[no], 1) for no in range(12, 17)] + [(built()[F65, WIDE, 17, 25, 18, 11], x) for x in (1, 1.02)])
        failed = workers.map(fails, [r for _, r in jobs])
    print("2. Row | load of the first part, variance of the other rows over that of row 0 | fit | splitting | control")
    for (text, r), (fit, line, mean, error) in zip(jobs, tails):
        print("   %s | %.3f, %.2f | %.3f | %.3f +- %.3f | %.3f" % (text, *form(r), fit, mean, error, line))
        ok = ok and abs(fit - mean) < 0.01 < abs(mean - line)
    print("   loads on the rows of 87: %s at the widths (1, 1), %s at (1, 0.663)" % tuple(", ".join("%.3f" % form(rows[no])[0] for no in x) for x in ((22, 23, 24), (25, 26, 27, 28))))
    print("   with 17 signers the cap on 87 raises B by %.1f%% over that on 65, or %.1f%% on the narrower key" % tuple(100 * (sqrt(tails[j][0] / tails[0][0]) - 1) for j in (3, 4)))
    spread = lambda load, w: load ** 2 / 5 + (1 - load) ** 2 * (5 + w * w) / (5 + w) ** 2
    power = [log((own_cap(F65, load, w, n) - 1) / (own_cap(F65, load, 1, n) - 1)) / log(spread(load, w) / spread(load, 1)) for load, w, n in ((*form(r), rests(r.t, r.n)) for r in rows.values() if r.fmt == F65)]
    print("   the power in raised() of _centred.py that returns the fit on the 21 rows of 65: %.2f to %.2f, mean %.2f" % (min(power), max(power), np.mean(power)))
    print("3. Signers at 17 of 25 | rests that leave three digits")
    for no, (mean, error) in zip(range(12, 17), counts):
        print("   %d | %.3g +- %.2g" % (rows[no].signers, mean, error))
    print("   all five sizes | %.0f +- %.0f" % (sum(x[0] for x in counts[:5]), sqrt(sum(x[1] ** 2 for x in counts[:5]))))
    known = next(x for x in (HERE / "glaze_key_check.out").read_text().split("2. The cut")[1].splitlines() if "18 sign" in x).split("|")[1].split("+-")
    print("   18 signers with no centred row | %.0f +- %.0f; glaze_key_check.py has %.0f; control, at 2%% more variance %.0f" % (*counts[5], float(known[0]), counts[6][0]))
    ok = ok and abs(counts[5][0] - float(known[0])) < 3 * (counts[5][1] + float(known[1])) < counts[6][0] - float(known[0])
    print("4. Row | union bound on the chance that a key fails | control, B lower by 1%")
    for (text, _), (mean, error) in zip(jobs, failed):
        print("   %s | %.4f +- %.4f | %.2f" % (text, mean[1], error[1], mean[0]))
        ok = ok and mean[1] < 0.02 < mean[0]
    print("all checks and controls hold" if ok else "FAILED")
