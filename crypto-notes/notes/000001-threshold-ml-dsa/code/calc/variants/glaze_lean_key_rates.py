#!/usr/bin/env python3
"""The key check on the two scales of proofs/glaze-lean.md (end of section 3): how far the rounding of kappa
raises the tested sum, and how often a dealt key passes.
Run: python3 glaze_lean_key_rates.py   (from code/calc/variants; needs numpy, scipy, mpmath and numba; about eight minutes on four cores)

A rest has independent normal coefficients, at the variance that _glaze_key_check.py gives for its row. The check runs in floating
point on the values of Gamma at the roots, with kappa rounded, cut and lifted as in KeyCheck.
1. Of 60,000 rests for each row, the 2% with the largest tested sum are scaled so that this sum is b^2 before rounding.
2. N = T: 200,000 rests for each row, drawn in the ring, on all scales at once, and again by the importance sampling of _glaze_joined.py.
   A key passes if its T rests pass.
3. N > T: the union bound over all parties of all sets of the row's size, by importance sampling. One less the bound is a floor on the pass.
   A key with one row needs no other sets. The centred rows were fitted over sets of all sizes, which is a larger count.
"""
import os
import re
from math import comb, sqrt
from multiprocessing import Pool

os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np
from scipy import fft

import _glaze_joined as joined
import _glaze_key_check as kc
import _glaze_rows as gr
from _glaze_lean_rows import RESERVE, ROWS, SCALES, OWN_ROWS, CENTRED_ROWS, derived, label, ref

COARSE, COUNT, UNMOVED = 20000, 200000, (16, 25, 26, 27)


class Key:
    """A row on a scale, with the names that _glaze_joined.key_fails reads. The scale "coarse" has b = 20,000 and Glaze's ranges."""

    def __init__(self, no, name, d0):
        r = ROWS[no]
        base = gr.Row(gr.F65 if r.fmt == 65 else gr.F87, (r.w1, r.w2), r.t, r.n, r.signers, r.dev1, r.dev2, r.b, r.level, r.chain, r.bits)
        self.fmt, self.widths, self.t, self.n, self.scale, self.omega2, self.rest = base.fmt, base.widths, r.t, r.n, base.scale, float(base.omega2), kc.variance(base)
        self.variances = [x / y for x, y in map(ref.less, ref.variances((r.fmt, r.signers, r.dev1, r.dev2, r.dev0, 0, 0, 0, 0, r.bits)))]
        self.ranges, self.d0, self.rests = SCALES.get(name, SCALES["Glaze's"]), d0 / 1000, r.signers * comb(r.n, r.signers)
        self.s, self.b = (derived(r, self.ranges)[1] / 2 ** 64, derived(r, self.ranges)[2]) if name in SCALES else (COARSE / r.b * 1e4, COARSE)
        self.big_b = self.b / self.s

    def tested(self, x):
        return self.fmt.tau * x.mean(1) + self.fmt.spread * x.std(1)

    def rounded(self, target):
        """Steps 4 to 6 of KeyCheck: the tested sum of kappa^2, or infinity where kappa_0 leaves its range."""
        kappa = np.rint(target @ kc.COS / 128)
        kappa[:, 1:] = np.clip(kappa[:, 1:], -self.ranges.cut, self.ranges.cut)
        values = kappa @ kc.BACK.T
        lift = np.ceil((target - values).max(1)) + 1
        inside = (self.ranges.low <= kappa[:, 0] + lift) & (kappa[:, 0] + lift <= self.ranges.high)
        return np.where(inside, self.tested((values + lift[:, None]) ** 2), np.inf)


def needs(gamma, key):
    """The square of B that a rest needs, under (K3) and under (K4)."""
    target = key.s * np.sqrt(np.maximum(gamma / (1 - key.omega2), 2.0 ** -20))
    return np.maximum(key.rounded(target) / key.s ** 2, key.tested(gamma) + key.d0 ** 2)


joined.needs = needs  # key_fails reads the check under this name


def rise(no):
    keys, rng = [Key(no, name, 0) for name in (*SCALES, "coarse")], np.random.default_rng(no)
    gamma = sum(w * rng.standard_gamma(a, (60000, 128)) for a, w in joined.gamma_weights(keys[0]))
    size = keys[0].tested(gamma)
    top = size >= np.quantile(size, 0.98)
    found = [k.rounded(k.b * np.sqrt(gamma[top] / size[top, None])) / k.b ** 2 - 1 for k in keys]
    return [(k.b, 100 * x.mean(), 100 * x.std() / sqrt(len(x)), 100 * x.std(), (x > 0.005).mean(), 100 * x.max()) for k, x in zip(keys, found)]


def plain(job):
    """On each scale the failed rests, and those that fail on this scale or on Glaze's but not on both."""
    keys, rng, out = [Key(job[0], name, job[1]) for name in SCALES], np.random.default_rng(1000 + job[0]), np.zeros((2, len(SCALES)), int)
    for _ in range(COUNT // 2000):
        gamma = np.zeros((2000, 128))
        for a, w in joined.gamma_weights(keys[0]):
            for _ in range(a):
                x = rng.normal(0, sqrt(w / 256), (2000, 256))
                gamma += np.abs(fft.ifft((x[:, :128] + 1j * x[:, 128:]) * kc.TWIST, norm="forward")) ** 2
        bad = [needs(gamma, k) > k.big_b ** 2 for k in keys]
        out += [[x.sum() for x in bad], [(x != bad[0]).sum() for x in bad]]
    return out


def weighed(job):
    key = Key(*job[:3])
    return joined.key_fails(key, COUNT, more=job[3])(key.big_b)


if __name__ == "__main__":
    used = {no: RESERVE[points] for no, points in OWN_ROWS + CENTRED_ROWS}
    equal = [(no, 16) for no, r in ROWS.items() if r.n == r.t and no != 220]
    reserve = [(no, d0) for no, d0 in used.items() if ROWS[no].n == ROWS[no].t and d0 == 26] + [(20, 26), (28, 26)]
    more = [(no, d0) for no, d0 in used.items() if ROWS[no].n > ROWS[no].t]
    jobs = {(no, name, d0, 1.0) for no, d0 in equal + reserve + more for name in SCALES} | {(no % 200, "Glaze's", 16, 1.0) for no in used}
    jobs |= {(no, "coarse", d0, 1.0) for no, d0 in used.items()} | {(no, "one cut", d0, 1.01) for no, d0 in equal} | {(no, "one cut", 26, 1.0) for no in UNMOVED}
    with Pool(4) as pool:
        plains = pool.map_async(plain, equal + reserve, 1)
        rises, bound = pool.map_async(rise, used, 1), dict(zip(sorted(jobs), pool.map(weighed, sorted(jobs), 1)))
        plains, rises = dict(zip(equal + reserve, plains.get())), dict(zip(used, rises.get()))

    print("1. row | b and the mean rise of the tested sum in %: Glaze's scale | one cut | two cuts | control, b = 20,000")
    for no, x in rises.items():
        print("   %s | %s" % (label(ROWS[no]), " | ".join("%d, %.3f" % y[:2] for y in x)))
    for fmt in (65, 87):
        span = [[x[j][1] for no, x in rises.items() if ROWS[no].fmt == fmt] for j in range(4)]
        print("   on ML-DSA-%d: %s" % (fmt, " | ".join("%.2f to %.2f" % (min(x), max(x)) for x in span)))
    print("   largest standard error of a mean: %.4f on the three scales, %.4f in the control" % (max(y[2] for x in rises.values() for y in x[:3]), max(x[3][2] for x in rises.values())))
    for j, name in enumerate(SCALES):
        print("   single rests, %s: deviation up to %.3f, largest rise %.2f, share over 0.5%% from %.3f to %.3f"
              % (name, max(x[j][3] for x in rises.values()), max(x[j][5] for x in rises.values()), min(x[j][4] for x in rises.values()), max(x[j][4] for x in rises.values())))
    ok = all(max(y[1] for y in x[:3]) < 0.5 < x[3][1] for x in rises.values())

    print("2. row, D_0 | pass of a key on %d rests: Glaze's scale, one cut, two cuts; largest error | less Glaze's | by importance sampling; largest error"
          " | the two agree; control, at 1%% more variance" % COUNT)
    passes = {}
    for no, d0 in equal + reserve:
        t, (bad, apart) = ROWS[no].t, plains[no, d0]
        seen, fine = (1 - bad / COUNT) ** t, [bound[no, name, d0, 1.0] for name in SCALES]
        passes[no, d0] = seen, np.array([(1 - min(x[0] / t, 1)) ** t for x in fine])
        near = lambda k, x: abs(k / COUNT - x[0] / t) < 4 * sqrt(k * (1 - k / COUNT) / COUNT ** 2 + (x[1] / t) ** 2)
        agree, wider = all(near(k, x) for k, x in zip(bad, fine)), near(bad[1], bound[no, "one cut", d0, 1.01]) if d0 == 16 and bad[1] >= 50 else None
        slope = t * (1 - bad[0] / COUNT) ** (t - 1)
        print("   %s, 0.0%d | %.4f, %.4f, %.4f; %.4f | %+.4f +- %.4f, %+.4f +- %.4f | %.4f, %.4f, %.4f; %.4f | %s; %s"
              % (label(ROWS[no]), d0, *seen, slope * sqrt(bad.max()) / COUNT, seen[1] - seen[0], slope * sqrt(apart[1]) / COUNT, seen[2] - seen[0], slope * sqrt(apart[2]) / COUNT,
                 *passes[no, d0][1], slope / t * max(x[1] for x in fine), agree, "not run" if wider is None else wider))
        ok = ok and agree and not wider
    for j, how in enumerate(("plain", "importance")):
        x = np.array([passes[k][j] for k in equal])
        print("   the %d rows at 0.016, by %s sampling: %.3f to %.3f on both scales, at most %.4f under Glaze's" % (len(equal), how, x[:, 1:].min(), x[:, 1:].max(), (x[:, :1] - x[:, 1:]).max()))
    print("   the last two lines of the table are controls: rows 20 and 28 at their old B under the reserve of the comb of 64")
    ok = ok and passes[20, 26][1].max() < 0.98 < passes[220, 26][1].min() and passes[28, 26][1].max() < 0.01

    print("3. row, D_0 | rests | union bound on a failed key: the base row on Glaze's scale at 0.016 | one cut | two cuts | control, b = 20,000")
    for no, d0 in more:
        x = [bound[no % 200, "Glaze's", 16, 1.0], bound[no, "one cut", d0, 1.0], bound[no, "two cuts", d0, 1.0], bound[no, "coarse", d0, 1.0]]
        print("   %s, 0.0%d | %s | %s" % (label(ROWS[no]), d0, f"{Key(no, 'one cut', d0).rests:,}", " | ".join("%.2g +- %.1g" % y if y[0] >= 1e-6 else "under 1e-06" for y in x)))
    print("   at their listed B under the reserve of 0.026, one cut: " + ", ".join("row %d %.2g" % (no, bound[no, "one cut", 26, 1.0][0]) for no in UNMOVED))
    ok = ok and all(bound[no, "one cut", 26, 1.0][0] > 1 for no in UNMOVED[1:])
    worst = max(bound[no, name, d0, 1.0] for no, d0 in more for name in ("one cut", "two cuts"))
    print("   largest bound on either scale %.4f +- %.4f, so a key passes with at least %.3f" % (*worst, 1 - worst[0] - 3 * worst[1]))
    over = [no % 200 for no, d0 in used.items() if bound[no, "coarse", d0, 1.0][0] > 0.02]
    print("   control: at b = 20,000 the bound passes 2%% on rows %s" % ", ".join(map(str, over)))
    stored = re.findall(r"\| ([\d.e-]+) \+- ([\d.e-]+); ", open(os.path.join(joined.HERE, "glaze_key_check.out")).read())[:12]
    by = {(ROWS[no].t, ROWS[no].n): bound[no, "Glaze's", 16, 1.0] for no, _ in OWN_ROWS}
    same = len(stored) == 12 and all(abs(by[r.t, r.n][0] - float(a)) < 0.05 * float(a) + 4 * sqrt(float(e) ** 2 + by[r.t, r.n][1] ** 2) for r, (a, e) in zip(gr.table_3(), stored))
    print("   control: on Glaze's scale the twelve rows return the bounds of glaze_key_check.out:", same)
    print("all checks and controls hold" if ok and same and over and worst[0] + 3 * worst[1] < 0.02 else "A CHECK OR A CONTROL FAILS")
