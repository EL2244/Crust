"""Sealed attempts with one number: without the term in the autocorrelation, the pass rate shows it.

Run: python3 attacks-sealed-scalar-autocorrelation.py   (about a minute on four cores)
Text: "The term in Gamma stays" in ideas/test-hidden/sealed-scalar.md. Constants: the small set.
The test. With scales g = (5, 20) put Gamma = sum of g_i^2 s_i s_i*, and cc = 2 ((c c*)_1, ..., (c c*)_127). In units
of U the log-ratio is theta = -12 <c, u> - 12 <cc, Gamma_+> - 588 Gamma_0, where u is linear in the nonce. An attempt
passes if theta plus a secret exponential lies in a window, which has a chance proportional to the mean of e^theta.
The rule dropped: the term -12 <cc, Gamma_+>. The chance to pass then carries the factor e^(12 <cc, Gamma_+> / U).
The move: anyone who sees challenges and verdicts regresses the verdicts on the 127 values of cc. After n attempts the
estimate has the correlation sqrt(n / (n + n0)) with Gamma_+, where n0 = 127 (1 - p) / (p d^2), p is the pass rate and d
the deviation of 12 <cc, Gamma_+> / U over challenges. The judge prints this correlation. No key is sought.
  Part 1 checks the formula for theta on whole nonces.
  Part 2 runs 2^29 single attempts on keys that are 4, 6 and 8 times as long, with the window moved up to fit. Such
         keys fail the key test. They check the rule, and the slope of the passes on the tilt that the formula for
         the chance to pass gives, which must be one.
  Part 3 takes the true sizes and runs no attempt. It draws the count of passes on each challenge from this formula.
         Its last lines give the observer the accepted challenges alone, which any holder of the signatures has.
With no signal the correlation has a deviation of 0.09, and the verdict takes 0.3 as its bar. Control: the term is kept.
Ideal: shares, MACs and the store. The exponential is exact, the window is read whole and not by cells, and 16,384
challenges within the cap serve in turn. In parts 2 and 3 the term in u is drawn from its normal law.
"""
import multiprocessing

import numpy as np
from numba import njit
from scipy.special import ndtr

from _mldsa65 import N, TAU, conjugate, report, zmul

VAR = 472433829120
U, SCALE = 6 * VAR, np.repeat([5, 20], [5, 6])
LOW, HIGH, COUNT = 1341888974713 / U, 10705314658420 / U, 2**14
rng = np.random.default_rng(1)


def challenge():
    while True:
        c = np.zeros(N, dtype=np.int64)
        c[rng.choice(N, TAU, replace=False)] = rng.choice([-1, 1], TAU)
        cc = zmul(c, conjugate(c))[1:128]
        if cc @ cc <= 1250:
            return c, 2 * cc


while True:
    s = rng.integers(-4, 5, (11, N))
    gamma = sum(g * g * zmul(p, conjugate(p)) for g, p in zip(SCALE, s))[:128]
    if gamma[0] <= 25 * 181888 and (gamma[1:]**2).sum() <= 625 * 3184000000:
        break

worst = 0
for _ in range(50):
    (c, cc), x = challenge(), np.rint(rng.normal(0, VAR**0.5, (11, N))).astype(np.int64)
    u = sum(g * zmul(conjugate(p), v) for g, p, v in zip(SCALE, s, x))
    y, shift, dev = x / (2 * SCALE[:, None]), zmul(c, s), VAR**0.5 / (2 * SCALE[:, None])
    ratio = -((2 * y * shift + shift**2) / (2 * dev**2)).sum()
    worst = max(worst, abs(ratio - (-12 * (c @ u + cc @ gamma[1:]) - 588 * gamma[0]) / U))
report("event", "part 1: the formula and the log-ratio of whole nonces, on 50 attempts", worst < 1e-12, ("equal within 1e-12", "apart"))

CC = np.array([challenge()[1] for _ in range(COUNT)], dtype=np.float64)


def laws(times, kept):
    """For each challenge the mean and the deviation of theta, and the window."""
    square = times**2 * (TAU * gamma[0] + CC @ gamma[1:])
    dev = (24 * square / U)**0.5
    mean = -12 * (square if kept else np.full(COUNT, times**2 * TAU * gamma[0])) / U
    return mean, dev, (max(LOW, 4.5 * dev.max()), HIGH)


def chance(mean, dev, window):
    """The chance that a normal value plus an exponential one lies in the window."""
    below = lambda a: ndtr((a - mean) / dev) - np.exp(mean - a + dev**2 / 2) * ndtr((a - mean) / dev - dev)
    return below(window[1]) - below(window[0])


@njit(cache=False)
def attempts(mean, dev, low, high, each, seed):
    np.random.seed(seed)
    passes = np.zeros(len(mean), dtype=np.int64)
    for j in range(len(mean)):
        for _ in range(each):
            v = mean[j] + dev[j] * np.random.standard_normal() + np.random.exponential()
            passes[j] += low <= v < high
    return passes


def part(job):
    times, kept, each, seed = job
    mean, dev, window = laws(times, kept)
    return attempts(mean, dev, *window, each, seed)


def line(kind, text, times, passes, each, blind=False):
    """The observer's regression, and the judge's correlation. A blind observer does not see rejected challenges."""
    rate = passes / each
    estimate = np.linalg.lstsq(CC - CC.mean(0), passes / passes.mean() - 1, rcond=None)[0]
    seen = np.corrcoef(estimate, gamma[1:])[0, 1]
    d = (12 * times**2 * CC @ gamma[1:] / U).std()
    n, n0 = COUNT * each, 127 * (1 - rate.mean() * (not blind)) / (rate.mean() * d * d)
    rule = f", rule {(n / (n + n0))**0.5:.2f} with n0 = 2^{np.log2(n0):.1f}" if kind != "control" else ""
    text = f"{text}, 2^{np.log2(n):.0f} attempts, pass rate {rate.mean():.3f}: correlation {seen:.2f}{rule}"
    if kind == "drawn":
        print(f"drawn   | {text}")
        assert abs(seen - (n / (n + n0))**0.5) < 0.25
    else:
        report(kind, text, seen > 0.3, ("Gamma shows", "nothing shows"))


with multiprocessing.get_context("fork").Pool(4) as pool:
    for kind, times, kept in (("event", 4, False), ("event", 6, False), ("event", 8, False), ("control", 8, True)):
        passes = sum(pool.map(part, [(times, kept, 2**13, 10 * times + i) for i in range(4)]))
        line(kind, f"part 2, key times {times}, term {'kept' if kept else 'dropped'}", times, passes, 2**15)
        p = chance(*laws(times, kept))
        assert abs(passes.sum() - 2**15 * p.sum()) < 4 * (2**15 * p.sum())**0.5
        if not kept:
            tilt = p - p.mean()
            slope, within = tilt @ passes / 2**15 / (tilt @ tilt), (p.mean() * (1 - p.mean()) / 2**15 / (tilt @ tilt))**0.5
            print(f"          slope of the passes on the tilt of the formula: {slope:.2f} +- {within:.2f}")
            assert abs(slope - 1) < 4 * within
for kind, bits, kept in (("drawn", 32, False), ("drawn", 34, False), ("drawn", 36, False), ("drawn", 38, False), ("drawn", 40, False), ("control", 40, True)):
    each = 2**bits // COUNT
    line(kind, f"part 3, term {'kept' if kept else 'dropped'}", 1, rng.binomial(each, chance(*laws(1, kept))), each)
for kind, bits, kept in (("drawn", 36, False), ("drawn", 38, False), ("drawn", 40, False), ("control", 40, True)):
    each = 2**bits // COUNT
    line(kind, f"part 3, signatures alone, term {'kept' if kept else 'dropped'}", 1, rng.poisson(each * chance(*laws(1, kept))), each, True)
