"""The numbers that Figures 1 and 2 of ideas/test-skipped/short-lived-keys.md draw, and the gains in the caption of Figure 3.

Run: python3 figure_inputs.py   (under a minute)

Figure 1 takes a L + b sqrt(L) for the largest of the 128 sums of |c(zeta)|^2 after L responses. Part 1 reads a, b and the rows from
the source of the figure, and holds them against the rows of _rows.py, the lives in lives.out and sampled challenges. Part 2 splits
the variance of the gap on Nilas's rows, with t0 and rounding errors uniform. The cap of 11,800 on the signers' part is an input of
these rows, and failures.py measures how often such a gap needs more than 55 hints. Part 3 reads the lives from lives.out.
"""
import re
import sys
from math import erfc, sqrt
from pathlib import Path

import numpy as np

from _ring import challenges, values
from _rows import Q, TAU, nilas, width

HERE = Path(__file__).resolve().parent
source = lambda name: (HERE.parents[2] / "figures/src" / (name + ".fig.mjs")).read_text()
bad = []


def check(name, holds):
    print("ok  " if holds else "FAIL", name)
    bad.extend([] if holds else [name])


def largest(rng, length, keys):
    """The largest sum over the roots after length responses, for each key."""
    out = []
    for _ in range(keys):
        parts = (challenges(rng, min(5000, length - i)) for i in range(0, length, 5000))
        out.append(sum((np.abs(values(c)[:, :128]) ** 2).sum(0) for c in parts).max())
    return np.array(out)


text = source("short-posterior")
a, b = map(float, re.search(r"spent = \(L\) => (\d+) \* L \+ (\d+) \* Math.sqrt", text).groups())
drawn = [tuple(map(float, x)) for x in re.findall(r"\[(\d+), ([\d.]+), ([\d.]+), (\d+)\]", re.search(r"const rows = (.*?;)", text).group(1))]
left = lambda s, y, spent: (1 / s**2 + spent / y**2) ** -0.5
life = lambda budget, a=a: ((-b + sqrt(b * b + 4 * a * budget)) / (2 * a)) ** 2
lives = {int(t): (int(x), int(n)) for t, x, n in re.findall(r"^(\d+) \d{5,} (\d+) \d+ \(.*?\) (\d+)$", (HERE / "lives.out").read_text(), re.M)}
print(f"1. Figure 1, with {a:.0f} L + {b:.0f} sqrt(L) for the largest sum")
for t, s, y, budget in drawn:
    r, served = nilas(int(t)), lives[int(t)][0]
    check(f"T = {t:.0f}: the figure's widths and budget are the row's, {width(r['s2']):.2f}, {width(r['y2']):.1f} and {r['B']}, which leave the deviation {left(s, y, budget):.2f}",
          abs(s - width(r["s2"])) < 0.01 and abs(y - width(r["y2"])) < 0.1 and budget == r["B"])
    check(f"T = {t:.0f}: the curve meets the budget at L = {life(budget):.0f}, within 2% of the {served} of lives.out; control: with {a + 2:.0f} L it meets it at {life(budget, a + 2):.0f}",
          abs(life(budget) / served - 1) < 0.02 < abs(life(budget, a + 2) / served - 1))
print("   L, keys | mean of the largest sum, its error | the curve | deviation left at T = 17 and 128: sampled; drawn")
rng, gaps, plain = np.random.default_rng(1), [], []
for length, keys in ((1, 4000), (10, 2000), (100, 1000), (235, 600), (2230, 100), (20000, 12)):
    top, fit = largest(rng, length, keys), a * length + b * sqrt(length)
    pairs = [(left(s, y, top.mean()), left(s, y, fit), left(s, y, a * length)) for _, s, y, _ in drawn]
    gaps += [(length, abs(d / x - 1)) for x, d, _ in pairs]
    plain += [(length, abs(m / x - 1)) for x, _, m in pairs]
    print(f"   {length}, {keys} | {top.mean():.0f}, {top.std(ddof=1) / sqrt(keys):.0f} | {fit:.0f} | " + ", ".join(f"{x:.2f}; {d:.2f}" for x, d, _ in pairs))
most = lambda pairs, start: max(x for length, x in pairs if length >= start)
check(f"the drawn deviation lies within {100 * most(gaps, 1):.1f}% of the sampled one, and within {100 * most(gaps, 235):.2f}% from L = 235 on; "
      f"control: with the mean sum {a:.0f} L it is off by up to {100 * most(plain, 1):.0f}% and {100 * most(plain, 235):.0f}%",
      most(gaps, 1) < 0.05 < most(plain, 1) and most(gaps, 235) < 0.005 < most(plain, 235))
edge = float(re.search(r"y1: ([\d.]+), barred", text).group(1))
print(f"   a stock secret has deviation {sqrt(20 / 3):.2f}; at the edge of the band, {edge}, rounding gets all 1,536 coefficients with chance "
      f"{(1 - erfc(0.5 / edge / sqrt(2))) ** 1536:.2f}, and at 1.2 times the edge with {(1 - erfc(0.5 / edge / 1.2 / sqrt(2))) ** 1536:.2f}")

low = sqrt(TAU * 2**26 / 12)
print(f"\n2. Figure 2: c t0 has deviation {low:.0f}\n   T | the signers' part | the whole gap | share of c t0 | shares of a slice: y', c s2, rounding")
for t in (9, 17, 67):
    r = nilas(t)
    parts = width(r["y2"]) ** 2, TAU * width(r["s2"]) ** 2, (Q / 2 ** r["b"]) ** 2 / 12
    whole = low**2 + t * sum(parts)
    print(f"   {t} | {sqrt(t * sum(parts)):.0f} | {sqrt(whole):.0f} | {low**2 / whole:.3f} | " + ", ".join(f"{x / sum(parts):.3f}" for x in parts))
    if t == 17:
        bar = float(re.search(r"a = w \* ([\d.]+)", source("short-gap")).group(1))
        check(f"the bar of the figure gives c t0 a share of {bar}, within 0.002 of this row's; control: T = 17 with no rounding misses it",
              abs(low**2 / whole - bar) < 0.002 < abs(low**2 / (whole - t * parts[2]) - bar))

print("\n3. Figure 3: T | sessions under a ledger, under a count | gain")
for t in (17, 67):
    print(f"   {t} | {lives[t][0]}, {lives[t][1]} | {lives[t][0] / lives[t][1]:.2f}")
sys.exit(bool(bad))
