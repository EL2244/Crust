"""The estimated attempts and bytes of Rime on a ramp: Table 2 and section 7 of proofs/rime-wider.md, the estimated figures of
ideas/test-split/rime-wider.md.

Run: python3 rime_wider_costs.py   (needs numba; under a minute)

Rows on a table take price() of _ramp.py, with the rates of hints that ramp_hints.py measures at the ramp's filter, 1,250. The
widths are those with the fewest attempts at which one key generation in a hundred fails a key check, by a union bound on a
fitted tail. The rests of the family differ, so its row takes the one variance at which equal rests fail as often. Bytes are the
lengths of Table 4 of specs/rime-wider.md with their heads, in sessions of the mean number of attempts, rounded. Rows with
Rime's own test are those of rime_wider_own_test.py. A centred row takes the pass of _centred.py at the same slope, or for Rime's
test at the same ratio of ln M to the mean shift. That pass belongs to Glaze's pick, which has more choices than the ramp's, so this
column is rough. It also needs new tables, and no theorem covers it. The fourth digit of a free B follows the grid of widths.
Rounds count from the message on, with spare commitments ready. Bounds on tables are in double precision.
"""
import ast
import json
import re
import sys
from itertools import product
from math import comb, exp, log, sqrt
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.stats import norm

import _centred as CE
import _ramp
import rime_wider_checks as CK
from _local_tables import TABLES
from rime_wider_rime_rows import RHO_H, ramp_optimum

HERE, bad = Path(__file__).resolve().parent, []
read = lambda name: (HERE / name).read_text()
OLD = _ramp.WIDE
TABLE = [(float(b), float(s)) for b, s in re.findall(r": B ([\d.]+), p [\d.]+, slope ([\d.]+);", read("rime_wider_tables_bound.out"))]      # B and slope
slack = lambda z: (1 + .027 * z + .31 * np.sqrt(1 + .115 * z + .005 * z * z)) / 1.428      # the fitted tail of price()
point = lambda N, T: norm.isf(0.01 / (N * comb(N - 1, T - 1)))


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def sent(T, attempts, bits, fit, K=0, part=0, bound=False):
    """kB for a signature, or rounds. Heads take 19 bytes at Commit and 67 at each later reply, and a bound session sends 32T + 35 more (Table 5 there)."""
    K = K or max(round(attempts), (T - 1) // 2)
    return _ramp.session(attempts, bits, fit, K, 153 + 67 * (1 - (1 - 1 / (attempts * fit))**K) + bound * (32 * T + 35))[part]


def within(T, row, rounds):
    """The fewest kB over the sizes of a session that keep this mean number of rounds."""
    a, _, _, bits, fit = row
    return min(sent(T, a, bits, fit, K) for K in range((T - 1) // 2, round(2 * a)) if sent(T, a, bits, fit, K, 1) <= rounds)


def energy(T, N, f):
    """The least variance of a rest, in hard keys, on the even split or with pairs or triples."""
    even = sum(comb(T - 1, a) * comb(N - T, N - T - a) / (a + 1)**2 for a in range(N - T + 1)) / comb(N - f, N - T + 1)
    return min([(even, "none")] + [(ramp_optimum(T, N, f, [s])["e"] + 1e-6, name) for s, name in ((2, "pairs"), (3, "triples")) if s <= N - T])


def on_family(row):
    """The mean and the largest variance of a rest, and the variance at which equal rests fail as often."""
    r1, counts, _ = CK.rests(row)
    e, z = r1 / RHO_H[0]**2, np.linspace(0, 30, 30001)
    level = brentq(lambda x: log(counts @ norm.sf(np.interp(x / e, slack(z), z)) / 0.01), 1.05 * e.min(), 1.4 * e.max())
    return counts @ e / counts.sum(), e.max(), level / slack(point(row["N"], row["T"]))


def matched(T, N, e, slope, table=None, centred=False):
    a, B, bits, fit, _ = _ramp.price(N, T, e, slope, centred, table=table, one_piece=False)
    return a, sent(T, a, bits, fit), B, bits, fit


def own_centred(T, e, ln_m, v):
    """Attempts and the share that fits beside a centred row of deviation 50,000, as _packed.py prices Rime's test."""
    cells, (a, b), found = (_ramp.Q / 2**10)**2 / 12, RHO_H, []
    ratio = ln_m / sqrt(e * (40 * a * a + 1536 * b * b) / v)
    for first, five in product(range(95000, 140001, 2500), range(22000, 33001, 250)):
        v1, v2, v0 = first**2 / T, five**2 / T - cells, 50000**2 / T - cells
        one, two, fit = 1280 * a * a / v1, 256 * b * b * (5 / v2 + 1 / v0), float(CE.hints(five, 50000) * CE.box(first))
        found.append((exp(T * ratio * sqrt(CE.raised(1.4, one / (one + two), v2 / v0) / 1.4 * e * (one + two))) / fit, fit))
    return min(found)


def bounds():
    """The rows of the crate, and the largest log2 Xi at order 256 of one of its tables, by rime_wider_tables_bound.py."""
    ns = {"__file__": str(HERE / "rime_wider_tables_bound.py"), "__name__": "part"}
    exec(read("rime_wider_tables_bound.py").split("bad = 0")[0], ns)

    def xi(place, counts):
        row = ns["ramp"][place]
        name, cells = ns["names"][row[18]]
        psi = [int(w, 16) / 2.0**64 for w in re.findall(r"0x([0-9a-f]+)", ns["tables"].split("const %s:" % name)[1].split("];")[0])]
        return max(ns["bound"](ns["Plain"](row[13] / row[14], int(cells), psi, 2.0**-57), h, 1)[1] for h in counts)
    return ns["ramp"], xi


crate, xi = bounds()
mean, top, alike = on_family(CK.rows()[4])
E = {(T, N): energy(T, N, f) for T, N, f in ((3, 5, 1), (5, 7, 2), (7, 10, 3), (9, 13, 4), (11, 16, 5), (13, 19, 6), (15, 22, 7), (17, 25, 8), (23, 34, 11))}
print("1. The variance of a rest, in hard keys:", "; ".join(f"{T} of {N} {e:.4f} ({s})" for (T, N), (e, s) in E.items()))
print(f"   the family of 30,000 holder sets: mean {mean:.4f}, largest {top:.4f}, and equal rests fail as often at {alike:.4f}")
five = [(r[0], r[1], alike if r[3] else E[r[0], r[1]][0]) for r in crate]
at_one = [1e6 * float(x) for x in re.findall(r"\| ([\d.]+) million", read("rime_wider_checks.out"))]
V = lambda T, N, e, B: _ramp.RESERVE + 346000 * slack(point(N, T)) * e / B**2
gap = [V(*x, B) / v - 1 for x, (B, _), v in zip(five, TABLE, at_one, strict=True)]
check("on nonces of variances 32V and V the fitted tail gives the V of Table 4 at a chance of 1% within " + ", ".join(f"{100 * g:+.1f}%" for g in gap), max(map(abs, gap)) < 0.01)
gap = [V(17, 25, e, TABLE[4][0]) / at_one[4] - 1 for e in (mean, top)]
check("control: at the mean or the largest variance the family misses it by " + " and ".join(f"{100 * g:+.1f}%" for g in gap), min(map(abs, gap)) > 0.04)

print("2. Table 2: row | B; slope | attempts; kB | bits, share that fits | B and attempts at widths picked with no table in mind")
for (T, N, e), (B, s), r in zip(five, TABLE, crate):
    x, free = matched(T, N, e, s, B), matched(T, N, e, s)
    print(f"   {T} of {N}{', the family' * bool(r[3])} | {B}; {s} | {x[0]:.1f}; {x[1]:.0f} | {x[3]}, {x[4]:.2f} | {free[2]:.4f}, {free[0]:.1f}")
print("   the family if all rests had the mean or the largest variance:", "; ".join("%.0f attempts, %.0f kB" % matched(17, 25, e, *TABLE[4][::-1])[:2] for e in (mean, top)))
small = lambda y: "%.0f kB in %.1f rounds, %.0f in 5, %.0f in 8, and %.0f in sessions of 18" % (y[1], sent(17, y[0], *y[3:], part=1), within(17, y, 5), within(17, y, 8), sent(17, y[0], *y[3:], 18))
print("   17 of 25 in smaller sessions:", small(matched(*five[3], *TABLE[3][::-1])))
new, _ramp.FIT = _ramp.FIT, OLD
print("   on the rates at Rime's filter 2,048, with 1.62 commitments for each attempt and 6 kB:",
      ", ".join("%.1f; %.0f" % (y[0], 1.62 * y[0] * 0.192 * y[3] + 6) for y in (matched(*x, s, B) for x, (B, s) in zip(five, TABLE))))
print("   on these rates and by lengths, 17 of 25 sends", small(matched(*five[3], *TABLE[3][::-1])))
_ramp.FIT = new

print("3. At the crate's V, bits and K: row | share that fits, attempts, kB | each run: share that fits and its error, attempts, kB, signatures (b: with bound sessions)")
runs, off, pooled = {}, [], []
for x in map(json.loads, read("../../../benchmarks/rows/rime-majority.jsonl").splitlines()):
    s = x["setting"]
    if s.get("share") != "one party keeps its pieces":
        runs.setdefault((s["t"], s.get("family", 0), "b" * ("sessions" in s), s.get("keygen", "")), {})[x["what"]] = x["value"], x["runs"]
for r, (B, s) in zip(crate, TABLE):
    T, v, bits, hid, K = r[0], r[12], r[15], r[16], r[17]
    fit, old = ((1 - 2 * norm.sf(_ramp.BOUND / sqrt(32 * v * T)))**1280 / (1 + exp(-np.polyval(c, hid / 1e4))) for c in (new, OLD))
    a = exp(T * (s * B + B * B / 2)) / fit
    seen = [(*y["format-success"], 1 / y["accept"][0] / y["format-success"][0], y["bytes-later"][0] / 1e3, y["bytes-later"][1], k[2]) for k, y in sorted(runs.items()) if k[:2] == (T, r[3]) and "accept" in y]
    print(f"   {T} of {r[1]}{', the family' * bool(r[3])} | {fit:.3f}, {a:.1f}, {sent(T, a, bits, fit, K):.1f} |",
          "; ".join("%.3f +- %.3f, %.1f, %.1f, %d%s" % (c, sqrt(fit * (1 - fit) / n), *y) for c, n, *y in seen))
    off += [(a / y[0] - 1, *(sent(T, a, x, fit, K, bound=bool(y[3])) / y[1] - 1 for x in (bits, bits + 1)), y[2]) for c, n, *y in seen]
    n = sum(y[1] for y in seen)
    pooled.append([(x - sum(y[0] * y[1] for y in seen) / n) / sqrt(x * (1 - x) / n) for x in (fit, old)])
long = [x for x in off if x[3] >= 300]
check("on the eight runs of 300 signatures or more the model lies within 7% of the attempts and 4% of the bytes (" + "; ".join("%+.1f, %+.1f" % (100 * x[0], 100 * x[1]) for x in long) + ")",
      len(long) == 8 and all(abs(x[0]) < 0.07 and abs(x[1]) < 0.04 for x in long))
check("on all runs it lies within 2.5 over the root of the signatures", all(max(abs(x[0]), abs(x[1])) < 2.5 / sqrt(x[3]) for x in off))
check("control: with one bit more for a cell the bytes lie %.0f to %.0f%% over the eight runs, outside the 4%%" % tuple(100 * f(x[2] for x in long) for f in (min, max)), min(x[2] for x in long) > 0.04)
print("   the share that fits less the pooled measured one, in errors, at the filter 1,250 and at 2,048:", "; ".join("%+.1f, %+.1f" % tuple(x) for x in pooled))
print("   the squares sum to %.1f and %.1f, so these rows do not tell the two rates apart; part 2 of ramp_hints.py does" % tuple(np.square(pooled).sum(0)))

print("4. Plain; centred: row | test or table, honest signers, and on the table of another row the largest log2 Xi at order 256 | attempts | kB")
own = ast.literal_eval(re.search(r"^ROWS = (\(.*?^\))", read("rime_wider_own_test.py"), re.M | re.S)[1])
for r in own[:2]:
    T, N, f, v, ln_m = *r[:3], r[7], r[9] / 1e4
    a, kb = re.search(rf"{T} of {N}, f = {f}: share that fits [\d.]+; ([\d.]+); at K = {r[8]} ([\d.]+),", read("rime_wider_own_test.out")).groups()
    b, fit = own_centred(T, E[T, N][0], ln_m, v)
    print(f"   {T} of {N} | Rime's test, in sessions of {r[8]}; {min(r[8], int(b) + 1)} | {a}; {b:.1f} | {kb}; {sent(T, b, 10, fit, min(r[8], int(b) + 1)):.1f}")
lent = []
for T, N, f, place in ((7, 10, 3, 0), (9, 13, 4, 1), (11, 16, 5, 1), (13, 19, 6, 2), (15, 22, 7, 2), (17, 25, 8, 3), (17, 25, 8, 4), (23, 34, 11, 3)):
    mine, (B, s) = crate[place][0] == T, TABLE[place]
    e = five[place][2] if mine else E[T, N][0]
    x, y = matched(T, N, e, s, B), matched(T, N, e, s, centred=True)
    lent += [] if mine else [xi(place, range(T - f, T + 1))]
    print(f"   {T} of {N}{', the family' * (place == 4)} | {'its own' if mine else 'that of %d of %d' % tuple(crate[place][:2])}, {T - f} to {T}{'' if mine else ', %.1f' % lent[-1]}"
          f" | {x[0]:.1f}; {y[0]:.1f} | " + "; ".join(f"{z[1]:.{z[1] < 99.5:d}f}" for z in (x, y)), flush=True)
check("the tables of other rows keep 2^-59 on these counts; control: that of 9 of 13 gives %.1f at four honest signers" % xi(1, [4]), max(lent) < -59 < xi(1, [4]))

slow = float(re.search(r"standard key, p = [\d.]+: six rounds ([\d.]+)", read("../moulin/majority-costs.out"))[1])
e, low, rounds = E[23, 34][0], TABLES["all-live"], (6, 8, slow)
print(f"5. At 23 of 34 a party keeps {comb(33, 11):,} seeds ({32 * comb(33, 11) / 1e9:.1f} GB). Majority Moulin takes {slow} rounds for a signature (moulin/majority-costs.py).")
print("   table | B; slope | log2 Xi on 12 to 23 honest signers | attempts | kB in sessions of the mean, rounds | kB in %g, %g and %g rounds | the least at any size" % rounds)
for name, s, B, bound in [(f"that of {r[0]} of {r[1]}{', the family' * bool(r[3])}", s, B, "%.1f" % xi(i, range(12, 24))) for i, (r, (B, s)) in enumerate(zip(crate, TABLE))] + [("none", low["slope"], None, "-"), ("none", 4.7, None, "-")]:
    y = matched(23, 34, e, s, B)
    print(f"   {name} | {y[2]:.4f}; {s} | {bound} | {y[0]:.0f} | {y[1]:.0f}, {sent(23, y[0], *y[3:], part=1):.1f} | " + ", ".join(f"{within(23, y, x):.0f}" for x in rounds) + f" | {within(23, y, 1e9):.0f}")
print("   slopes of the tables in _local_tables.py, by honest signers and B:", "; ".join(f"{x['h']}, {x['B']}: {x['slope']}" for x in sorted(TABLES.values(), key=lambda x: (x["h"], x["B"]))))
sys.exit(1 if bad else 0)
