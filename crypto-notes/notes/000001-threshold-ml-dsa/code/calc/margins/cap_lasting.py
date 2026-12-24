#!/usr/bin/env python3
"""Glaze on a lasting engine key past 2^180 hash queries: the constants that hold a term in Q_h, and the margins with these terms written out.

Run: python3 cap_lasting.py
Part 1 tests the table of the section on this key in proofs/hash-query-cap.md. Part 2 adds the terms to the entries of _data
and prints each margin before and after. Part 3 bounds the formula for Arora-Ge from below at each count of samples.
Controls: the constant of X15 does not hold its seeds at 2^200 queries, and a made-up term of 2^-180 per query moves a margin.
"""
import copy
import json
import os
from fractions import Fraction as F
from math import log, log2

import _algebraic as algebraic
import _margins as margins
import _model as model

HERE = os.path.dirname(os.path.abspath(__file__))
two = lambda e: F(2) ** e


def check(name, holds, due=True):
    print("%s: %s" % (name, ("pass" if holds else "WRONG") if due else ("fails as due" if not holds else "HOLDS, so the control failed")))


print("1. Strings of 64 bytes for each run: count; log2 of the term at 2^180 and 2^192 queries; constant")
for name, count, printed in (("Theorem 5", 774, -322), ("Lemma Y3", 6453, -319), ("Theorem X15", 2 ** 20, -312)):
    print("%s: %d; %.1f, %.1f; %d" % (name, count, log2(count) + 180 - 512, log2(count) + 192 - 512, printed))
    check("  the constant holds the term at 2^180 queries", count * two(180 - 512) <= two(printed))
check("control, 2^-299 holds the seeds of X15 at 2^200 queries", two(20 + 200 - 512) <= two(-299), False)
check("eps_run = Q_h 2^-246 holds Q_h 2^-510 beside 573 strings of a deal, and so beside a numbered name", (573 + 1) * two(-256) + two(-510) <= two(-246))

print("2. Margins in the models core, rough and gates: entry; with the terms; log2 Q_h where the bound reaches 1")
NAMES = ("yardstick", "short-keys", "rime-gyre", "hidden", "aggregates-seeds", "explored", "further")
files = [os.path.join(HERE, "_data", f + ".json") for f in NAMES]
rows = [r for f in files for r in json.load(open(f)).get("rows", [])]
instances, designs = margins.load(files)
pricers = {name: margins.Pricer(instances, designs, m) for name, m in margins.models().items()}
IDS = ("glaze-lasting-pool", "glaze-lasting-samples")
# The seeds on the calls of the attacker and of honest code, the engine's seeds and tosses, and the write of trapdoors.
ADDED = ["2*Qh - 511", "Qh + own + 1 - 511", "Qh + Qe + 3 - 512", "Qh - 510"]


def widened(d, extra):
    """The entry with further terms, under the factors of the term for collisions on 48 bytes."""
    under = next(h.get("under", {}) for h in d["hash"] if "384" in str(h["log2"]))
    d = copy.deepcopy(d)
    d["hash"] += [{"log2": x, "short": "added", "under": under} for x in extra]
    return d


def compare(d, counts, parts=False):
    old, new = margins.row(d, pricers, counts, parts), margins.row(widened(d, ADDED), pricers, counts, parts)
    moves = [abs(old[m]["margin"] - new[m]["margin"]) for m in old] + [abs(old[m]["added"][0] - new[m]["added"][0]) for m in old if old[m].get("added")]
    return old, new, max(moves), max(old[m]["void"] - pricers[m].m.hash_cost for m in old)


worst, most, further = 0.0, 0.0, 0
for row in rows:
    if row["id"] not in IDS or row.get("counts", {}).get("mod"):  # the set-up on the engine
        continue
    d = next(d for d in designs if d["id"] == row["id"] and d["model"] == "ROM" and not margins.is_strong(d)
             and all(d["setting"].get(k) == v for k, v in row["cell"].items()))
    old, new, move, void = compare(d, row.get("counts", {}), True)  # the rows also print a next term
    worst, most = max(worst, move), max(most, void)
    print("%s, %d of %d: %s" % (row["name"].replace("$", ""), row["cell"]["T"], row["cell"]["N"], "; ".join(
        "%+.2f, %+.2f, %.1f" % (old[m]["margin"], new[m]["margin"], old[m]["void"] - pricers[m].m.hash_cost) for m in old)))
    for w in row.get("without", []) + [row[k] for k in ("restarts", "fewer") if isinstance(row.get(k), dict)]:
        counts = {**row.get("counts", {}), **w.get("counts", w)}
        if w.get("oracle") != "QROM" and not counts.get("fall") and not counts.get("mod"):
            _, _, move, void = compare(d, counts)
            worst, most, further = max(worst, move), max(most, void), further + 1
print("further lines, at other counts or premises: %d" % further)
print("largest move of a margin or a next term, bits: %.3f; largest log2 Q_h at which a bound reaches 1: %.1f" % (worst, most))
check("none moves by 0.01 bit", worst < 0.01)
check("each bound reaches 1 under 2^192 queries", most < 192)
d = next(d for d in designs if d["id"] == "glaze-lasting-pool" and d["model"] == "ROM" and d["setting"]["T"] == 7)
moved = margins.row(d, pricers, {}, False)["gates"]["margin"] - margins.row(widened(d, ["Qh - 180"]), pricers, {}, False)["gates"]["margin"]
check("control, a term of 2^-180 per query moves the margin in gates by %.1f bits, under 0.01" % moved, moved < 0.01, False)

print("3. The formula for Arora-Ge at any count of samples: unknowns; fewest error values that more samples than unknowns keep; least bits")
for name in ("mlwe-glaze-lasting-late", "mlwe-glaze-lasting-main", "mlwe-glaze-lasting-own"):
    n, _, _, _, error = model.as_lwe(instances[name])
    kept = [d for d, outside in model.tails(error[0][0]) if outside < log(2) / n]
    if kept:  # under this degree only the equations of the secret act, and the series has no root there
        bits = algebraic.OMEGA * algebraic.log2_binom(n + kept[0], kept[0])
        print("%s: %d; %d; %.0f" % (name, n, kept[0], bits))
        check("  over 256 bits", bits > 256)
    else:
        print("%s: %d; over %d values, so the formula has no degree in its range" % (name, n, algebraic.MAX_DEGREE))
