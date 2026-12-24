#!/usr/bin/env python3
"""Pools the runs that recover t0 from stock ML-DSA-65 signatures, beside the ideal distribution and Wendel's theorem.

Use: python3 ladder-t0-run.py
It reads _ladder-t0-runs.jsonl, which code/experiments/t0-recovery/runs/run.sh makes. It prints one line for each key,
then the pooled counts. A line marked control tests a false distribution and must show a large z, or gives the search
false rows or too few and must show nothing pinned. The least count is found with t0 known.
"""
import json
from math import inf, log, sqrt
from statistics import mean, stdev

W = 2 * 261691 + 1
lines = [json.loads(l) for l in open("_ladder-t0-runs.jsonl")]
runs, cubes = [r for r in lines if "key" in r], [r for r in lines if "cube" in r]
assert all(needed <= tight and count > 0 for r in runs for tight, needed, count in r["least"]), "a run has no certificate"


def after(seq, ok):
    """The first count from which ok holds to the end of the run."""
    return next((s[0] for i, s in enumerate(seq) if all(ok(x) for x in seq[i:])), None)


span = lambda v: f"{min(v):,} to {max(v):,}, mean {mean(v):,.0f}"
print("key signer | program: rounding right from, all six pinned at, least count | projection: right from, square under 1/4 from")
cols, rates, prompt = [[] for _ in range(5)], [], 0
for r in runs:
    row = [after(r["steps"], lambda s: s[1] == 0), after(r["steps"], lambda s: s[2][:6] == "pppppp"), max(l[2] for l in r["least"]),
           after(r["projection"], lambda s: s[1] == 0), after(r["projection"], lambda s: s[2] < 0.25)]
    print(r["key"], r["signer"], "|", *row[:3], "|", *row[3:])
    prompt += row[1] == next(s[0] for s in r["steps"] if s[0] >= row[2])
    for c, v in zip(cols, row):
        c += [v] if v else []
    sq = dict(r["squares"]); last = max(sq)
    if last > 2**21:
        rates += [(log(sq[2**21][i] / sq[last][i]) * W / (last - 2**21), last - 2**21) for i in range(6)]
for name, c in zip(["rounding right from", "all six pinned at", "least count for all six", "projection right from", "projection under 1/4 from"], cols):
    print(f"{name}: {span(c)} ({len(c)} keys)")
print(f"keys with all six pinned at the first step that reaches the least count: {prompt}")
for radius in ("1.0", "0.5"):
    print(f"polytope inside the open cube of radius {radius}: {span([c[radius] for c in cubes])} ({len(cubes)} polynomials)")
exact = {f"{r['key']}-{i}": l[2] for r in runs for i, l in enumerate(r["least"])}
print(f"  cubes reached in order, and within a step of 4,096 of the exact count or before it: {all(c['1.0'] <= c['0.5'] < exact[c['cube']] + 4096 for c in cubes)}")

n = sum(r["n"] for r in runs)
total = lambda k: [sum(x) for x in zip(*(r[k] for r in runs))]
plus, minus, cell0, band, hints = map(total, ["plus", "minus", "cell0", "band", "hints"])
e = 1536 * n / W
print(f"keys {len(runs)}, signatures {n:,}, rows over B {plus[0] + minus[0]}, wrong points pinned {sum('P' in s[2] for r in runs for s in r['steps'])}")
print(f"tight rows at +B {plus[1]:,}, at -B {minus[1]:,}, ideal {e:,.0f} each; both over ideal {(plus[1] + minus[1]) / 2 / e:.4f} +- {1 / sqrt(2 * e):.4f}")
print(f"signatures for one tight row of a polynomial: {W / 512:.1f}")
bins = plus[1:] + minus[1:]
print(f"128 values nearest the ends over ideal {mean(bins) / e:.4f} +- {1 / sqrt(128 * e):.4f}")
for name, mu in (("0.999 of ideal", 0.999 * e), ("control, 0.99 of ideal", 0.99 * e)):
    chi = sum((b - mu) ** 2 / mu for b in bins)
    print(f"  against {name}: chi-square {chi:.0f} on 128, z {(chi - 128) / 16:.1f}")
print(f"cell 0: tight at +B {cell0[1]:,}, at -B {cell0[2]:,}, ideal {cell0[0] / W:,.0f} each")
eb = band[0] * 1024 / W
print(f"last 1,024 values over ideal: end with a hint {band[1] / eb:.4f}, other end {band[2] / eb:.4f}, each +- {1 / sqrt(eb):.4f}; hints against the rule {band[3]}")
model = sum(r["ratio"] * r["n"] for r in runs) / n
print(f"share with at most 54 hints {1 - hints[55] / n:.5f} +- {sqrt(hints[55]) / n:.5f}, ideal {model:.5f}; mean hints {sum(i * h for i, h in enumerate(hints)) / n:.2f}")
print(f"over all signatures, given c: least P[X <= 54]/P[X <= 55] {min(r['low'] for r in runs):.4f}, largest mean of X {max(r['most'] for r in runs):.1f}")
print(f"P[X <= 55] by key: {min(r['passes'] for r in runs):.4f} to {max(r['passes'] for r in runs):.4f}")
need = [l[1] for r in runs for l in r["least"]]
se = stdev(need) / sqrt(len(need))
print(f"tight rows needed: {len(need)} polynomials, mean {mean(need):.1f} +- {se:.1f}, deviation {stdev(need):.1f}, {min(need)} to {max(need)}")
for d in (256, 240):
    # m symmetric rows in general position span R^d positively with chance P[Bin(m - 1, 1/2) >= d].
    print(f"  {'Wendel' if d == 256 else 'control'}, d = {d}: mean {2 * d + 1}, deviation {sqrt(2 * d):.1f}, z {(mean(need) - 2 * d - 1) / se:.1f}")
print(f"signatures needed by one polynomial: {span([l[2] for r in runs for l in r['least']])}; 513 (2B + 1)/512 = {513 * W / 512:,.0f}")
for k in (12, 16, 19):
    print(f"projection: squared distance times N^2 at N = 2^{k}: {mean(mean(dict(r['squares'])[2**k][:6]) for r in runs) * 4**k:.2e}")
w = sum(x[1] for x in rates); g = sum(x[0] * x[1] for x in rates) / w
print(f"rate g from 2^21 on: {g:.3f} +- {sqrt(sum(x[1] * (x[0] - g) ** 2 for x in rates) / w / len(rates)):.3f} ({len(rates)} polynomials, weighted by length)")
for r in runs:
    last, sq = r["squares"][-1]
    if last > 2**22:
        print(f"  key {r['key']} at {last:,}: largest square {max(sq[:6]):.1e}; with B + 1 {sq[6]:.2f}, with B - 1 {sq[7]:.2f}")
spectrum = [x for r in runs for x in r["spectrum"]]
print(f"E[ratio |c(z)|^2]/49 over keys and roots: mean {mean(spectrum):.4f}, deviation {stdev(spectrum):.4f} (sampling {1 / sqrt(runs[0]['n']):.4f}), least {min(spectrum):.4f}")
for i, name in ((6, "B + 1"), (7, "B - 1"), (9, "cell 0 lowered")):
    ends = sorted({r["steps"][-1][2][i] for r in runs})
    print(f"control {name}: last verdicts {ends}, keys ever pinned {sum(any(s[2][i] == 'p' for s in r['steps']) for r in runs)}")
print(f"control too few: polynomials pinned below 400,000 signatures {sum(s[2][:6].count('p') for r in runs for s in r['steps'] if s[0] < 400000)}")
# Raising a negative u breaks no row, since |c t0| < B. It only takes tight rows away, so this search is no control.
pins = lambda r, i: after(r["steps"], lambda s: s[2][i] == "p") or inf
delay = [pins(r, 8) - pins(r, 0) for r in runs]
print(f"cell 0 raised, which should pin no sooner than the true rows: keys sooner {sum(d < 0 for d in delay)}, at the same step {delay.count(0)}, later {sum(d > 0 for d in delay)}")
print(f"seconds of wall time, summed over tasks, two jobs at once: search to {runs[0]['n']:,}: {span([round(r['seconds'][0]) for r in runs])}; projection for each million signatures {mean(r['seconds'][1] / r['squares'][-1][0] * 1e6 for r in runs):.0f}")
print(f"most rows held {max(r['rows'] for r in runs):,}; largest process {max(r['kb'] for r in runs) // 1000} MB")
