"""Caps on draws, counts of queries, sums of small terms and ranges of times on the pages on Ogive.

Run: python3 code/calc/terms/ogive.py
Reads variants/ogive_grid.out and benchmarks/rows/ogive.jsonl. Other inputs are stated below with their page.
"""
import json
import re
import sys
from decimal import Decimal
from fractions import Fraction as F
from math import log1p, log, log2
from pathlib import Path

NOTE = Path(__file__).resolve().parents[3]
good = True


def check(label, holds):
    global good
    good &= holds
    print("ok  " if holds else "FAIL", label)


def lg(x):
    x = F(x)
    return log2(x.numerator) - log2(x.denominator)


def near(label, x, printed):
    """The printed exponent is log2 x to one decimal."""
    check(f"{label}: 2^{lg(x):.1f}, printed 2^{printed}", round(lg(x), 1) == printed)


def most(label, x, printed):
    """The printed exponent is log2 x rounded up to one decimal or less."""
    check(f"{label}: 2^{lg(x):.2f}, printed 2^{printed}", printed - 0.1 < lg(x) <= printed)


def miss(rate, n):
    """log2 of the chance that n trials at this rate all miss."""
    return n * log1p(-rate) / log(2)


def two(e):
    return F(2) ** e


QA3 = two(70)  # cap on Q_a among three signers, ogive.md Theorem 1
QA2 = 12 * two(64)  # among two pairs, 2^64 K at K = 12 (9 on Gaussian pieces), ogive.md Theorem 2
END3 = 0.38 * 0.008 / 8  # glaze-committees.md Lemma 7 (0.38), ogive.md condition on q(c) (0.008)
END2 = 0.1235  # checked below from p_0, with room for the smoothing factor
KEEP = 0.06  # ogive.md Lemma 5

print("1. proofs/ogive.md, section 5, after Lemma 5: one cap on all draws of an attempt")
near("caps multiplied, three signers", two(20) * two(13), 33)
near("the same at Q_a = 2^70", two(33) * QA3, 103)
near("caps multiplied, two pairs", 2330 * two(13), 24.2)
p0 = 1 - F(254 * 49 * 48, 255 * 4096) ** 8  # rime.md Lemma 9 (b) and its proof
check(f"a trial ends the loop among two pairs with chance {float((p0 - two(-71)) / 8):.5f}, over 0.1235", (p0 - two(-71)) / 8 > F(1235, 10000) * (1 + two(-12)))
kept = {int(r): Decimal(g) for r, g in re.findall(r"^row (\d+): V.*on any matrix ([\d.]+)", (NOTE / "code/calc/variants/ogive_grid.out").read_text(), re.M)}
check(f"a draw is kept with chance {kept[7]} on rows 7 to 9 and {kept[10]} on rows 10 to 12, over 0.5", min(kept[7], kept[10]) > Decimal("0.501"))
check(f"and with chance {kept[15]} and {kept[16]} on rows 15 and 16, over 0.06", min(kept[15], kept[16]) > Decimal("0.061"))
caps = {}
for name, rate, cap, printed in (("three signers", KEEP * END3, 23, -275), ("two pairs", KEEP * END2, 16, -700), ("three signers on rows 7 to 12", 0.5 * END3, 20, -287)):
    caps[name] = miss(rate, 2**cap)
    check(f"{name}, 2^{cap} draws run out with chance 2^{caps[name]:.1f}, under 2^{printed}", caps[name] < printed)
    check(f"control seen to fail: half this cap gives 2^{miss(rate, 2 ** (cap - 1)):.1f}", miss(rate, 2 ** (cap - 1)) > printed)
trials3, trials2 = miss(END3, 2**20), miss(END2, 2330)  # the caps on trials; 2^-197.9 is the event at the toss in glaze-committees.md Lemma 7
for name, terms, eps in (("three signers", (-197.9, trials3, -275), -197), ("two pairs", (trials2, -700), -443)):
    total = log2(sum(2.0 ** (t - eps) for t in terms)) + eps
    check(f"{name}, room in eps_3: " + " + ".join(f"2^{t:.1f}" for t in terms) + f" = 2^{total:.1f}, under 2^{eps}", total < eps)

print("2. proofs/ogive-as-specified.md, section 2, after Theorem 1: work of the solvers at the caps on Q_a")
check("16 inputs in each of 2^20 and 2,331 trials: 2^24 and 37,296", (16 * 2**20, 16 * 2331) == (2**24, 37296))
most("queries beyond Q_h in (a)", two(24) * QA3, 94)
most("queries beyond Q_h in (b)", 37296 * QA2, 82.8)
most("draws on a grid in (a)", two(20) * QA3, 90)
most("draws on a grid in (b)", two(16) * QA2, 83.6)

print("3. proofs/ogive-notions.md, section 1, after Corollary 4")
for name, r, qa, printed in (("three signers", 2**20 + 1, QA3, 94.1), ("two pairs", 2651, QA2, 83.1)):
    most(f"17 R Q_a among {name}", 17 * r * qa, printed)
    a, b = r * qa * two(-512), 13 * (r * qa) ** 2 * two(-512)
    check(f"eps_r among {name}: Q_h 2^{lg(a):.1f} + 2^{lg(b):.1f}, under Q_h 2^-421 + 2^-328", a < two(-421) and b < two(-328))

print("4. proofs/ogive-committees.md, section 2, after Theorem 1: Q_h = 2^128, 2^20 seeds")
QH, SEEDS = two(128), two(20)


def traces(form, h, qs):
    """eps_tr of signer-tries.md, Theorem 1 with Corollary 2, for a classical adversary; 2^-257.9 + 2^-254.9 < 2^-254."""
    beta = (h + two(17) * (qs + 1)) * two(-256)
    rest = qs * two(-317) + two(-254)
    if form == "a":
        return (3 + (5 * qs + 2) * two(-256)) * beta + qs**2 * two(-256) + rest
    return (4 + (3 * qs + 5) * two(-256)) * beta + (qs + 1) ** 4 * two(-515) + rest


guess = SEEDS * QH * two(-256)
near("n_id Q_h 2^-256", guess, -108)
near("the step from traces at 2^20 signatures, times n_id", SEEDS * traces("a", QH, two(20)), -106.4)
near("the two terms", guess + SEEDS * traces("a", QH, two(20)), -106)
near("2^64 runs of strangers", two(64) * two(-256), -192)
near("2^65 signatures, form (a), beyond 3 Q_h 2^-256", traces("a", QH, two(65)) - 3 * QH * two(-256), -126)
near("2^65 signatures, form (b), beyond 4 Q_h 2^-256", traces("b", QH, two(65)) - 4 * QH * two(-256), -172)
near("the sum with form (a)", guess + SEEDS * traces("a", QH, two(65)), -105)
near("the sum with form (b)", guess + SEEDS * traces("b", QH, two(65)), -105.7)

print("5. proofs/ogive.md, Table 5 and item 7 of section 7: ms for a signature, least and most median over the settings with blocks of 24")
rows = [json.loads(line, parse_float=Decimal) for line in (NOTE / "benchmarks/rows/ogive.jsonl").read_text().splitlines()]
rows = [r for r in rows if r["setting"].get("block") == 24 and "stock" not in r["setting"]]


def span(label, what, count, printed, **setting):
    v = [Decimal(r["value"]) for r in rows if r["what"] == what and r["unit"] == "ms" and all(r["setting"][k] == x for k, x in setting.items())]
    check(f"{label}: {min(v)} to {max(v)} on {len(v)} settings, printed {printed}", len(v) == count and f"{min(v):.1f} to {max(v):.1f}" == printed)


span("cpu-party, three of three", "cpu-party", 4, "4.1 to 8.5", form="three signers", n=3)
span("cpu-party, three of four", "cpu-party", 4, "4.4 to 9.2", form="three signers", n=4)
span("cpu-party, three of five", "cpu-party", 4, "4.6 to 9.8", form="three signers", n=5)
span("cpu-party, two pairs", "cpu-party", 4, "1.8 to 6.0", form="two pairs")
span("cpu-party, two pairs with slots", "cpu-party", 4, "2.2 to 6.1", form="two pairs with slots")
span("cpu-party-online, all", "cpu-party-online", 20, "1.2 to 3.5")
span("cpu-coordinator, all", "cpu-coordinator", 20, "1.4 to 3.4")
sys.exit(0 if good else 1)
