#!/usr/bin/env python3
"""Glaze past 2^180 hash queries: the room behind each constant that holds a term in Q_h, and the margins with these terms written out.

Run: python3 cap_glaze.py
Part 1 tests the table of the section on Glaze in proofs/hash-query-cap.md, in exact fractions (upper bounds for irrational powers).
Part 2 adds the terms to the entries of _data and prints each margin before and after, with the queries at which it is read.
Controls: the constant of Trap alone does not hold at 2^225 queries, and a made-up term of 2^-180 per query moves a margin.
"""
import copy
import json
import os
from fractions import Fraction as F
from math import log2

import _margins as margins

HERE = os.path.dirname(os.path.abspath(__file__))
two = lambda e: F(2) ** e


def power(e, up):
    """A rational bound on 2^e, above it or below it by a relative 2^-40."""
    whole = int(e // 1)
    return two(whole) * F(2.0 ** (e - whole)) * (1 + (1 if up else -1) * two(-40))


def lg(x):
    shift = x.numerator.bit_length() - x.denominator.bit_length()
    return shift + log2(float(x / two(shift)))


def check(name, holds, due=True):
    print("%s: %s" % (name, ("pass" if holds else "WRONG") if due else ("fails as due" if not holds else "HOLDS, so the control failed")))


print("1. Rooms, for one run where the constant is for one run; log2")
run, top = two(64), two(256)
snd, tail = power(-130.74, True), power(-161.8, True)
rooms = [
    ("Lemma C, 2^-130.7", power(-130.7, False) - snd - tail - run * two(-511) - run * two(-512) - two(-93000), 6 * two(-512)),
    ("Trap alone, 2^-293", two(-293) - two(-294), two(-510)),
    ("Lemma C on modules, 2^-130.3", power(-130.3, False) - power(-130.36, True) - run * two(-511) - run * two(-512), 6 * two(-512)),
    ("Trap alone on modules, 2^-291", two(-291) - 4 * two(-294), two(-510)),
]
for name, room, per_query in rooms:
    print("%s: room %.2f; term at 2^180, 2^192, 2^225, 2^256 queries %s; holds up to 2^%.1f queries" % (
        name, lg(room), ", ".join("%.1f" % lg(per_query * two(q)) for q in (180, 192, 225, 256)), lg(room / per_query)))
check("Lemma C at 2^256 queries", rooms[0][2] * top <= rooms[0][1])
check("Lemma C on modules at 2^256 queries", rooms[2][2] * top <= rooms[2][1])
check("control, Trap alone at 2^225 queries", rooms[1][2] * two(225) <= rooms[1][1], False)
q = two(180)  # the rooms below grow with Q_h, so the least count is the worst
for name, printed, strings, n in (("up to 14 of 20", 256, 129 + 6, 20), ("17 of 25", 1024, 513 + 6, 25), ("small groups", 1024, 573 + 6, 25)):
    fixed = two(-2300) + n ** 3 * two(-257) + n ** 2 * two(-256) + n ** 2 * two(-512)
    left = (printed - strings) * q * two(-256) - fixed
    print("eps_run, %s: room per query %.2f" % (name, lg(left / q)))
    check("eps_run holds Q_h 2^-510, " + name, q * two(-510) <= left)
check("Chan holds (Q_h + 1) 2^-900 beside 7 of 16 parts", (q + 1) * two(-900) + two(-93000) <= 9 * q * two(-512))
check("eps_once passes 1 at 2^256 queries", 3 * top ** 2 * two(-513) >= 1)

print("2. Margins in the models core, rough and gates: entry; with the terms; log2 Q_h at the level and where the bound reaches 1")
NAMES = ("yardstick", "short-keys", "rime-gyre", "hidden", "aggregates-seeds", "explored", "further")
files = [os.path.join(HERE, "_data", f + ".json") for f in NAMES]
rows = [r for f in files for r in json.load(open(f)).get("rows", [])]
instances, designs = margins.load(files)
pricers = {name: margins.Pricer(instances, designs, m) for name, m in margins.models().items()}
IDS = ("glaze", "glaze-87", "glaze-more-signers", "glaze-keygen", "glaze-modules")


def entry(row):
    return next(d for d in designs if d["id"] == row["id"] and d["model"] == "ROM" and not margins.is_strong(d)
                and all(d["setting"].get(k) == v for k, v in row["cell"].items()))


def widened(d, extra):
    """The entry with further terms, under the factors of the engine's statistical term."""
    under = next(h.get("under", {}) for h in d["stat"] if "130." in str(h["log2"]))
    d = copy.deepcopy(d)
    d["hash"] += [{"log2": x, "short": "added", "under": under} for x in extra]
    return d


def move(old, new):
    """The largest change of a margin or of a next term."""
    return max([abs(old[m]["margin"] - new[m]["margin"]) for m in old] + [abs(old[m]["added"][0] - new[m]["added"][0]) for m in old if old[m]["added"]])


ADDED = ["Qe + Qh - 508", "Qh - 510", "Qh - 899", "Qa + Qh + 1 - 4900"]
worst, further = 0.0, 0
for row in rows:
    if row["id"] not in IDS:
        continue
    cases = [(row["name"], row.get("counts", {}))]
    if row.get("adaptive", {}).get("id") == row["id"]:
        cases.append((row["name"] + ", adaptive corruption", {**row.get("counts", {}), **row["adaptive"]["counts"]}))
    for name, counts in cases:
        d = entry(row)
        old, new = margins.row(d, pricers, counts), margins.row(widened(d, ADDED), pricers, counts)
        worst = max(worst, move(old, new))
        print("%s, %d of %d: %s" % (name, row["cell"]["T"], row["cell"]["N"], "; ".join(
            "%+.2f, %+.2f, %.0f, %.0f" % (old[m]["margin"], new[m]["margin"], old[m]["at"] - pricers[m].m.hash_cost,
                                          old[m]["void"] - pricers[m].m.hash_cost) for m in old)))
    for w in row.get("without", []) + [row[k] for k in ("restarts", "fewer") if isinstance(row.get(k), dict)]:
        counts = {**row.get("counts", {}), **w.get("counts", w)}
        if w.get("oracle") != "QROM" and not counts.get("last"):  # a lasting engine key has a section of its own
            old, new = margins.row(d, pricers, counts), margins.row(widened(d, ADDED), pricers, counts)
            worst, further = max(worst, move(old, new)), further + 1
print("further lines of these rows, at other counts or premises: %d" % further)
print("largest move of a margin or a next term, bits: %.3f" % worst)
check("none moves by 0.001 bit", worst < 0.001)
row = next(r for r in rows if r["name"] == "Glaze")
d = entry(row)
moved = margins.row(d, pricers, {}, False)["gates"]["margin"] - margins.row(widened(d, ["Qh - 180"]), pricers, {}, False)["gates"]["margin"]
check("control, a term of 2^-180 per query moves the margin in gates by %.1f bits, under 0.05" % moved, moved < 0.05, False)
