"""Numbers for proofs/atlas-estimates.md, on testing pieces first: what local tests on z alone cost under Rime's key check, and margins on c s2.

Run: python3 mixed-keys.py   (about six minutes on four cores)

The key check and the cost of rejection are Rime's (proofs/rime.md, Lemmas 8 to 10 and Appendix B; rime/_keycheck.py and rime/_renyi.py), read on
the five polynomials of s1. A nonce has the deviation of its piece on y and 1,183 on the noise that joins w. The shift is (c s1, 0), so Lemma 8
narrows the first block alone, down to 6,692 = 1,183 root 32, and the good matrices are Rime's. One challenge stands for Rime's eight.
Part 1: counts and rates. Part 2: one row in full, for three stock pieces of which one is hidden. Part 3: for six sharings of a stock key, a search
over nom, the tilt and the total deviation of z for the best chance that all local tests pass and z fits, at a cost Lambda of at most 1,640, the
budget of Rime's rows (rime/_fit.py). The counts of attempts are set above the mean of 2^64 signatures. The budget of the check is the point
that 98.7% of sampled keys meet, which 100 to 200 keys fix only roughly. The search runs on a grid, so each M serves and may lie a little over
the least. Part 4: the chance in one attempt that c s2 crosses a cut or a step from outside a margin, against 2^-68.
The key check runs in floating point, and in the integers of the specification on a sample. mixed-tests.py and mixed-three.py read the output.
"""
import importlib
import sys
from fractions import Fraction
from functools import lru_cache
from math import ceil, comb, cosh, e, exp, log, log2, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "rime"))
R, KC, ST, F, TABLE = (importlib.import_module(x) for x in ("_renyi", "_keycheck", "_steer", "_mldsa", "_table"))
PS, Q, ORDER, BUDGET, RESERVE = F.SETS[65], F.Q, 4096, 1640, 1183 * sqrt(32)
DEVIATION, M, NOM, TILT, OMEGA, ATTEMPTS = 68100, 1.092, 543573, 32, 27.343, 6      # the row of part 2: a piece of y, the test, the check, and 6 x 2^64 attempts
results = []


def check(name, holds):
    results.append(bool(holds))
    print(("ok   " if holds else "FAIL ") + name, flush=True)


class Row(R.Row):
    """A row on the first block: v is the variance of a signer's piece of y, and size the number of honest signers."""
    @property
    def d(self): return KC.denominator(self.t, self.n)
    @property
    def z(self): return 2 * self.d ** 2 * self.v


def cost(t, n, honest, attempts, deviation, ln_m, nom, tilt, omega, picks=1, cells=1 << 14):
    row = Row(PS, t, n, None, attempts, deviation ** 2, 0, 0, nom, tilt, -ceil(omega * 2 ** 30), 5, 1, honest)
    row.ell = ln_m * row.z
    return dict(R.cost(row, picks=picks, cells=cells, width=RESERVE), b0=row.b0)


def least(t, n, honest, attempts, deviation, row, cells=2048):
    low, high = 0.005, 4.0
    for _ in range(30):
        mid = (low + high) / 2
        low, high = (low, mid) if cost(t, n, honest, attempts, deviation, mid, *row, cells=cells)["lam"] <= BUDGET else (mid, high)
    return high


def challenges(count, rng):
    c = np.zeros((count, 256))
    np.put_along_axis(c, np.argsort(rng.random((count, 256)), 1)[:, :PS.tau], rng.choice([-1.0, 1.0], (count, PS.tau)), 1)
    return c


def filtered(seed):
    """How many of 100,000 uniform challenges fail Rime's filter. The squares of c c* off its constant come from the spectrum of c."""
    c = challenges(100000, np.random.default_rng(seed))
    squares = np.rint(((abs(np.fft.fft(c * KC.TWIST, axis=1)) ** 4).mean(1) - PS.tau ** 2) / 2)
    assert all(ST.admissible(PS, x.astype(np.int64)) == (s <= ST.FILTER[65]) for x, s in zip(c[:300], squares[:300]))
    return int((squares > ST.FILTER[65]).sum())


def passing(job):
    seed, nom = job
    return KC.key_statistics(PS, None, 3, 3, nom, [TILT], 2500, seed, 0)[TILT] <= OMEGA


@lru_cache(2)
def spectra(t, n, keys):
    """The spectra of all shares of so many keys over their mean, in lots of about 1,000 shares."""
    rng, w = np.random.default_rng(6), KC.weights(t, n)
    each = [KC.spectra(PS, KC.draw(PS, None, comb(n, t - 1), rng)[:, :PS.l], w, 0) / KC.nominal(PS, None, t, n, 0) for _ in range(keys)]
    lot = max(1, 1024 // len(w))
    return [np.concatenate(each[i:i + lot]) for i in range(0, keys, lot)], len(w)


def tried(job):
    """For one nom and tilt: the budget that 98.7% of the keys meet, and the best deviation of z with its least ln M."""
    (name, t, n, attempts, honest, keys), scale, tilt = job
    lots, shares = spectra(t, n, keys)
    worst = np.zeros(0)
    for xi in lots:
        worst = np.append(worst, KC.statistic(PS, xi / scale, tilt).reshape(-1, shares).max(axis=1))
        if np.isinf(worst).sum() > 0.013 * keys:
            return None
    omega = float(np.quantile(worst, 0.987, method="higher"))
    if not np.isfinite(omega):
        return None
    row = (scale * KC.nominal(PS, None, t, n, 0), tilt, ceil(omega * 1000) / 1000)
    return min((t * ln_m - log(ST.z_rate(PS, total)), total, ln_m, row) for total in range(106000, 156001, 4000) for ln_m in [least(t, n, honest, attempts, total / sqrt(t), row)])


GRID, LEAN = 2j * np.pi * np.arange(512) / 512, 1.0


def law(counts):
    """The masses of a coefficient of c s at 100 to 196, for a polynomial with these counts of sizes 0 to 4: the coefficient of x^49 in the product
    of (1 + x cosh(a z))^count, on a circle that leans toward the upper tail."""
    p = np.zeros((50, 512), complex)
    p[0] = 1
    for size, count in enumerate(counts):
        terms = [comb(count, k) * np.cosh(size * (LEAN + GRID)) ** k for k in range(min(count, 49) + 1)]
        p = np.array([sum(terms[k] * p[j - k] for k in range(min(j, len(terms) - 1) + 1)) for j in range(50)])
    return (np.fft.fft(p[49]).real / 512 / comb(256, 49) * np.exp(-LEAN * np.arange(512)))[100:197]


def law_direct(counts):
    p = np.zeros((50, 393))
    p[0, 196] = 1
    for size, count in enumerate(counts):
        new = np.zeros_like(p)
        for k in range(min(count, 49) + 1):
            for plus in range(k + 1):
                new[k:] += comb(count, k) * comb(k, plus) / 2.0 ** k * np.roll(p[:50 - k], size * (2 * plus - k), axis=1)
        p = new
    return (p[49] / comb(256, 49))[296:]


def excess(seed):
    """For 250 parts of six polynomials, the sum over 1,536 coefficients of the mean of (|c s| - margin)+, at the margins 145, 150, 155 and 160."""
    rng, over = np.random.default_rng(seed), np.maximum(np.arange(100, 197)[:, None] - np.array([145, 150, 155, 160]), 0)
    return np.array([sum(2 * 256 * law(np.bincount(abs(p), minlength=5).tolist()) @ over for p in rng.integers(-4, 5, (6, 256))) for _ in range(250)])


def share(hits, count):
    return "%d of %d (%.2f%%, error %.2f)" % (hits, count, 100 * hits / count, 100 * sqrt(hits * (count - hits) / count ** 3))


if __name__ == "__main__":
    pool = Pool(4)
    SHARINGS = [("two parts", 2, 2, 8, 1, 2000), ("three pieces", 3, 3, 6, 1, 2000), ("3 of 5", 3, 5, 7, 3, 600), ("4 of 7", 4, 7, 10, 4, 200),
                ("5 of 9", 5, 9, 30, 5, 100), ("7 of 10", 7, 10, 128, 7, 100)]      # name, T, N, attempts in units of 2^64, honest signers, keys
    GRID_OF_ROWS = [(scale, tilt) for scale in (1.2, 1.25, 1.3, 1.35, 1.4) for tilt in range(20, 37, 2)]

    print("1. Counts and rates")
    print("   share of s2 in the squared shift at Rime's ratio of variances, 32: %.1f%%" % (100 * 32 * PS.n2 / (PS.n1 + 32 * PS.n2)))
    print("   1,183 over the deviation of a signer's second block in Rime: " + ", ".join("%.3f at %s" % (1183 / sqrt(r.V), r.cell) for r in (TABLE.row("STOCK_65", t, 3) for t in (2, 3))))
    print("   summed honest nonces keep half of a variance (Lemma 3(b)), so y' takes 1,183 root 2 = %.0f" % (1183 * sqrt(2)))
    smooth = R.log2_dual_mean(PS, 1183, 32) + 110
    print("   a matrix fails to smooth at (%.0f, 1183) with chance 2^%.1f" % (RESERVE, smooth))
    check("this lies under the 2^-219 of Rime's theorem; control: at (12000, 600) the bound is void", smooth < -219 and R.log2_dual_mean(PS, 600, 400) > 0)
    fails = sum(pool.map(filtered, range(10)))
    print("   challenges that pass the filter: %.5f, from %d failures in 1,000,000 (error %.5f)" % (1 - fails / 1e6, fails, sqrt(fails) / 1e6))

    print("2. A row for three pieces: nom %d, tilt %d, budget %.3f; deviation %d, M %.3f, %d x 2^64 attempts" % (NOM, TILT, OMEGA, DEVIATION, M, ATTEMPTS))
    print("   nom over the mean of |c s1|^2: %.3f" % (NOM / KC.nominal(PS, None, 3, 3, 0)))
    passed = np.concatenate(pool.map(passing, [(100 + i, NOM) for i in range(8)]))
    keys = passed.all(axis=1).mean()
    print("   keys of three pieces that pass: %s; pieces: %s" % (share(int(passed.all(axis=1).sum()), len(passed)), share(int(passed.sum()), passed.size)))
    pieces = np.random.default_rng(3).integers(-4, 5, (2000, 11, 256))
    real = np.concatenate([KC.statistic(PS, KC.spectra(PS, x, np.eye(100), 0) / NOM, TILT) for x in np.split(pieces, 20)])
    pick = np.argsort(real)[-40:]
    whole = [KC.exact_statistic(PS, pieces[i, :5], NOM, TILT) for i in pick]
    check("the check in integers gives the same verdict on the 40 worst of 2,000 pieces, %d of which fail" % (real > OMEGA).sum(),
          all((x is not None and x <= ceil(OMEGA * 2 ** 30)) == (real[i] <= OMEGA) for i, x in zip(pick, whole)) and (real > OMEGA).any())
    c = cost(3, 3, 1, ATTEMPTS, DEVIATION, log(M), NOM, TILT, OMEGA)
    sampler = (ATTEMPTS * 2.0 ** 64 + 1) * (2816 * 2 ** -92.43 + 2 ** -118.1)      # Lemma 4, one hidden nonce an attempt
    factor, power = exp(c["lam"] / ORDER + sampler), (1 - 1 / (ORDER * (1 - 1 / 256))) * (1 - 2.0 ** -14)
    print("   nu_0 %.5f, nu_max %.5f; -log2 of the clipped mass, the costs of a flag and a release, and the mean cost: %.1f, %.1f, %.1f, %.1f"
          % (c["b0"], c["b_max"], *(-log2(c[k]) for k in ("clip", "f_flag", "f_rel", "g_bar"))))
    print("   Lambda %.0f; factor %.3f, or %.3f over the share of keys that pass; exponent %.5f" % (c["lam"], factor, factor / keys, power))
    print("   the longest shift that check and filter let pass is %.2f times the root of the mean square" % (c["b_max"] * DEVIATION / sqrt(KC.nominal(PS, None, 3, 3, 0))))
    print("   three tests pass together with chance %.3f; the least M at Lambda = 1,640 is %.4f" % (M ** -3, exp(least(3, 3, 1, ATTEMPTS, DEVIATION, (NOM, TILT, OMEGA), 1 << 14))))
    check("the row meets the premises of Lemma 10, and stays within Rime's factor 1.51 and exponent 0.9996",
          OMEGA < 4 * TILT and c["clip"] <= 0.5 and c["cond"] <= 6 and factor / keys < 1.51 and power > 0.9996)
    eight, low = (cost(3, 3, 1, ATTEMPTS, DEVIATION, log(m), NOM, TILT, OMEGA, picks)["lam"] for m, picks in ((M, 8), (1.09, 1)))
    check("controls: Lambda passes 1,640 with a pick among eight challenges (%.0f) and at M = 1.09 (%.0f)" % (eight, low), min(eight, low) > BUDGET)
    plain = passing((100, KC.nominal(PS, None, 3, 3, 0))).all(axis=1).mean()
    check("control: with nom at the mean, %.1f%% of keys pass" % (100 * plain), plain < 0.5)
    x = next(x for x in TABLE.lines("STOCK_65") if x[:2] == [2, 3])
    rime = R.cost(R.Row(PS, *x[:2], None, *x[4:12]))["lam"]
    check("Rime's own row at 2 of 3 returns the 1,612 of its Table 4 within 0.5%% (%.0f on this grid)" % rime, abs(rime / 1612 - 1) < 0.005)

    print("3. Stock pieces, split evenly among their holders; the shift is the root of the mean of |c s|^2, in deviations of a signer's nonce")
    slopes, enough = {}, []
    for sharing in SHARINGS:
        name, t, n, attempts, honest, count = sharing
        loss, total, ln_m, row = min(x for x in pool.map(tried, [(sharing, *x) for x in GRID_OF_ROWS], 1) if x)
        m = KC.energy(t, n) / KC.denominator(t, n) ** 2
        shift = sqrt(PS.tau * PS.n1 * 20 / 3 * m * t) / total
        slopes[name] = ln_m / shift
        enough.append(exp(loss) / (0.155 if t == 2 else 0.27) < attempts)      # what low bits and hints pass in mixed-three.out, rounded down
        print("   %s: m %.2f, deviation of z %d, shift %.4f, ln M %.4f, slope %.2f; tests pass %.3f, z fits %.3f; nom over the mean %.2f, tilt %d, budget %.3f; %d x 2^64 attempts, %d keys"
              % (name, m, total, shift, ln_m, slopes[name], exp(-t * ln_m), ST.z_rate(PS, total), row[0] / KC.nominal(PS, None, t, n, 0), *row[1:], attempts, count))
    check("each count of attempts lies above the mean of a signature", all(enough))
    check("the slope grows with the number of shares", list(slopes.values())[1:] == sorted(list(slopes.values())[1:]))

    print("4. Margins on c s2")
    masses = [1]
    for _ in range(49):
        masses = np.convolve(np.array(masses, dtype=object), np.ones(9, dtype=object))
    mean = lambda m: log2(Fraction(2 * PS.n2 * sum(int(masses[196 + v]) * (v - m) for v in range(m + 1, 197)), 9 ** 49 * 2 * PS.gamma2))
    print("   16 cuts, mean over keys, log2 of the chance: " + ", ".join("%.1f at %d" % (mean(m), m) for m in (143, 150, 173, 185)))
    sizes, leans = np.array([0, 1, 1, 2, 2, 3, 3, 4, 4]), np.linspace(0.2, 1.6, 29)

    def high(lean, bits):
        """The mean of cosh(lean s) over a polynomial stays under this value but for a chance of 2^-bits (Chernoff)."""
        x = np.cosh(lean * sizes)
        return min([x.max()] + [(log(np.exp(t * (x - x.max())).mean()) + t * x.max() + bits * log(2) / 256) / t for t in np.linspace(0.005, 6, 1200)])

    def margin(means):
        """E exp(lean c s) is at most the mean to the power 49 (Maclaurin's inequality), and x+ is at most exp(lean x) / (e lean)."""
        bound = lambda m: min(49 * log2(x) - lean * m * log2(e) - log2(e * lean) for lean, x in zip(leans, means)) + log2(2 * PS.n2 / (2 * PS.gamma2))
        return next(m for m in range(100, 197) if bound(m) <= -68 or m == 196)

    every, usual = margin([high(x, 128 + log2(6 * len(leans))) for x in leans]), margin([np.cosh(x * sizes).mean() for x in leans])
    print("   16 cuts, least margin at 2^-68 by a moment bound: %d for all keys but a share 2^-128, and %d for a polynomial with the mean counts" % (every, usual))
    check("the bound lies above the exact mean over keys at its own margin", mean(usual) <= -68 < mean(usual - 6))
    counts = [28, 58, 55, 60, 55]
    check("the law of c s on the leaning circle meets a direct count from 130 to 185", np.allclose(law(counts)[30:86], law_direct(counts)[30:86], rtol=1e-6, atol=0))
    parts = np.concatenate(pool.map(excess, range(8))) * 256 / Q
    for margin_, column in zip((145, 150, 155, 160), parts.T):
        print("   256 steps, margin %d: parts within 2^-68 by their counts %s; median 2^%.1f" % (margin_, share(int((column <= 2.0 ** -68).sum()), len(column)), log2(np.median(column))))
    check("99% of parts or more pass at 155; control: under half at 145", (parts[:, 2] <= 2.0 ** -68).mean() >= 0.99 and (parts[:, 0] <= 2.0 ** -68).mean() < 0.5)
    print("%d of %d checks hold" % (sum(results), len(results)))
    sys.exit(0 if all(results) else 1)
