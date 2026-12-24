"""The attempts of a masked session at 3 of 5 if the proof paid each release at the worst challenge (ideas/test-split/rime.md, Figure 5).

Run: python3 release_worst_case.py   (under a minute)

Lemma 10 of proofs/rime.md pays releases at the mean cost of Lemma 9(c). Here the cost G at the longest admitted shift stands in its place.
M is the least value at which Lambda keeps the budget of the printed rows, 1,640 at order 4,096 and 2^64 sessions (0.58 bit), and K is the
least count at which a session fails with chance 2^-8, as in _fit.py. Lambda is counted at this K. Line 1 keeps the width and the key check
of the printed row. Line 2 chooses the width again. Lines 3 and 4 also take the check that bounds the worst challenge alone (the rule of
specs/rime-variants.md), at the level that 98.7% of sampled keys pass. Rates of combining come from the measured curves: that of _fit.py
at the filter 2,048, and that of ../variants/ramp_hints.py at 1,250. At 1,250 the bound p_0 of Lemma 9(b) falls, so the simulator of
Lemma 11 needs a longer loop, which the last lines give. All is in double precision, and no row is written in integers.
"""
import re
from dataclasses import replace
from math import ceil, comb, exp, isqrt, log, log2, sqrt
from pathlib import Path

import numpy as np

import _fit
import _keycheck
import _renyi
from _mldsa import SETS
from _steer import z_rate
from _table import control, lines

PS, T, N, A, KEYS = SETS[65], 3, 5, 4096, 8000
ROW = _renyi.Row(PS, T, N, None, *next(x for x in lines("STOCK_65") if x[:2] == [T, N])[4:12])


def lam(row, x, mean=None):
    """Lambda of Lemma 10 with the longest shift at b0 sqrt(x), and with G there in place of the mean cost."""
    m, b, theta = exp(row.ln_m), row.b0 * sqrt(x), _renyi.WIDTH[65, 32]**2 / row.v
    plus, mg = np.exp(_renyi.tails(b, row.ln_m, A, theta))
    clip = plus + m * _renyi.D0
    flag = 3 * _renyi.EPS + clip
    f_flag = A * A * flag * flag / (2 * (m - 1)) * exp(min(A * flag * max(1, 1 / (m - 1)), 700))
    f_rel = exp(min(2 * A * clip, 700)) * (mg + (A * _renyi.D0 * m)**2 * exp(b * b) / 2)
    rel = max(h * m**(1 - h) for h in range(1, T + 1)) * exp(min(256 * T * f_rel + 2 * A * clip, 700)) * ((mean or mg / m) + 3 * (A * _renyi.D0)**2)
    return 2.0**64 * row.k * (rel + T * (f_flag + 2 * A * _renyi.EPS))


def least(row, x, c):
    """The row at the least M that keeps the budget."""
    at = lambda y: replace(row, ell=y * row.z, k=_fit.attempts("masked", c * exp(-T * y), T))
    lo, hi = 0.3, 2.0
    for _ in range(40):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if lam(at(mid), x) <= _fit.BUDGET else (mid, hi)
    return at(hi)


def widths(x, curve, lo, hi):
    """The width with the fewest attempts for a signature, on the grid of _fit.best_row."""
    found = []
    for hidden in range(lo, hi + 1, 125):
        v = (hidden**2 // T - _fit.ROUNDING) // 10**5 * 10**5
        hidden = isqrt(T * (v + _fit.ROUNDING))
        c = curve(hidden) * z_rate(PS, sqrt(32 * v * T)) - _fit.MARGIN
        row = least(replace(ROW, v=v, hidden=hidden), x, c)
        found.append((T * row.ln_m - log(c), row, c))
    return min(found, key=lambda y: y[0])[1:]


def longest(seed, bound):
    """For each key, the largest bound over its shares on the squared shift at challenges that pass the filter, in units of nom."""
    rng, w, out = np.random.default_rng(seed), _keycheck.weights(T, N), []
    for _ in range(KEYS):
        xi = _keycheck.spectra(PS, _keycheck.draw(PS, None, comb(N, T - 1), rng), w) / ROW.nom
        out.append([(PS.tau * xi.mean(1) + sqrt(2 * f) * xi.std(1)).max() for f in bound])
    return np.array(out)


def show(name, row, x, c):
    kb = _fit.price("masked", row, row.k, c, 10)["up"] / 1e3
    print(f"{name} | {row.v / 1e6:.1f} | {row.b0 * sqrt(x):.4f} | {exp(row.ln_m):.3f} | {c:.3f} | {row.k} | {exp(T * row.ln_m) / c:.1f} | {kb:.0f}")


curve, lo, hi = _fit.hint_curve(65)
c0, x0 = curve(ROW.hidden) * z_rate(PS, sqrt(32 * ROW.v * T)) - _fit.MARGIN, _renyi.x_max(ROW)
rates = re.findall(r"^(\d+) \| [\d.]+ \| [\d., ]+ \| ([\d.]+),", (Path(__file__).resolve().parents[1] / "variants" / "ramp_hints.out").read_text(), re.M)
h, p = np.array(rates, float).T
narrow = np.polynomial.Polynomial.fit(h, np.log(p / (1 - p)), 3)
levels, fresh = np.quantile(longest(1, (2048, 1250)), 0.987, axis=0, method="higher"), longest(2, (2048, 1250))

print("form | V in millions | longest shift | M | rate of combining | K | attempts for a signature | kB sent")
show("the printed row, at the mean cost", ROW, x0, c0)
one = least(ROW, x0, c0)
show("1. worst case, its width and key check", one, x0, c0)
show("2. the width chosen again", *(lambda r, c: (r, x0, c))(*widths(x0, curve, lo, hi)))
show("3. a check of the worst challenge alone", *(lambda r, c: (r, levels[0], c))(*widths(levels[0], curve, lo, hi)))
show("4. the same with the filter at 1,250", *(lambda r, c: (r, levels[1], c))(*widths(levels[1], lambda s: 1 / (1 + exp(-narrow(s))), int(h[0]), int(h[-1]))))
passed = (fresh <= levels).sum(0)
print(f"of {KEYS} fresh keys, {passed[0]} and {passed[1]} pass the levels of lines 3 and 4 (an error of {sqrt(KEYS * 0.013):.0f} for each sample)")
bits = lambda row: lam(row, x0) / (A * log(2))
print(f"bits lost at the worst case: {bits(ROW):.3g} on the printed row, {bits(one):.2f} on line 1, and {bits(replace(one, k=ROW.k)):.2f} there if Lambda is counted at K = {ROW.k}")
p0 = [1 - (254 * 49 * 48 / (510 * f))**8 for f in (2048, 1250)]
print(f"p_0 is {p0[0]:.4f} at 2,048 and {p0[1]:.3f} at 1,250, where 2,330 trials fail with chance 2^{2330 * log2(1 - p0[1] / 8):.0f} and {ceil(-443 / log2(1 - p0[1] / 8)):,} keep 2^-443")
mean = _renyi.cost(ROW)
assert abs(p0[0] - _renyi.p0(PS)) < 1e-12 and abs(lam(ROW, x0, mean["g_bar"]) / mean["lam"] - 1) < 1e-9 and mean["lam"] <= _fit.BUDGET
assert _fit.attempts("masked", c0 * exp(-T * ROW.ln_m), T) == ROW.k and abs(passed - 0.987 * KEYS).max() < 4 * sqrt(2 * KEYS * 0.013)
stored = float(re.search(r"bits lost: (\S+) at the bound", Path(__file__).with_name("release_cost.out").read_text())[1])
assert abs(bits(ROW) / stored - 1) < 0.01
print("ok   with the mean cost the count returns Lambda and K of the printed row, and with the worst case the bits of release_cost.py")
control("with ln M of line 1 lower by 1%, Lambda exceeds the budget by over a half", lam(replace(one, ell=0.99 * one.ell), x0) > 1.5 * _fit.BUDGET)
control("at levels lower by 10% most keys are refused", ((fresh <= 0.9 * levels).mean(0) < 0.5).all())
