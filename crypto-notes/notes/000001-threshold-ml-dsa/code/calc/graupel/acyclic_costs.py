"""The table and the work of a block of Graupel, with one key cycle and with the chain of _acyclic_keys.txt (security/generator-rings.md),
and unit costs of the engine for security/_generator_work.py.

Run: python3 acyclic_costs.py   (numpy; seconds)
Bytes and counts are exact. Measured seconds are those of code/prototypes/graupel-acyclic/runs.txt, where the crate's engine replays both lists
on one thread, and of the benchmarks. Unit costs are a fit to the seconds of the base list by kind of call and level. The counts of transforms,
conversions and key reads grow nearly in step, so the fit fixes their sum better than each unit, and two fits that lack one unit stand beside it.
The counts leave out the certificate that the chain carries key by key.
Controls: the base's table has 268,738,592 bytes, its block makes 905 switches, and the replay made the calls that are counted here. A fit to the
levels up to 18 gives the seconds of the levels above within a tenth, and a planted model with one cost for each switch misses them.
"""
import json
import re
from collections import Counter
from itertools import combinations
from pathlib import Path

import numpy as np

import _acyclic_counts as counts
from _acyclic_base import DERIVED, SHAPES
from _acyclic_clear import read, reads
from _acyclic_program import N, SUB, Program

NOTE = Path(__file__).resolve().parents[3]
TIMES = (NOTE / "code/prototypes/graupel-acyclic/runs.txt").read_text()
timed = lambda what: float(re.search("^%s: ([0-9.]+)" % what, TIMES, re.M)[1])
PROFILE = {name: {(op, int(l)): (int(n), float(s)) for op, l, n, s in re.findall(r"^%s (\w+) (\d+) (\d+) ([\d.]+)$" % word, TIMES, re.M)}
           for name, word in (("one cycle", "base"), ("chain", "chain"))}
STEPS = ("forth", "back"), ("convert",), ("key",), ("limb",), ("embed",), ("divisions",)  # transforms cost the same both ways
rows = [json.loads(line) for line in (NOTE / "benchmarks/rows/graupel-fhe.jsonl").open()]
CRATE = {r["setting"]["threads"]: r["value"] / 1e3 for r in rows if r["what"] == "cpu-block"}

p = Program()
five = lambda s: range(29, 29 + s)
small = 4 * p.row_bytes(6, n=SUB) + 20 * p.row_bytes(6, (29, 30), SUB)
dealt = [k for k in SHAPES if k not in {d[0] for d in DERIVED}]
cycle = 32 + small + sum(len(SHAPES[k][3]) * p.row_bytes(SHAPES[k][1], five(SHAPES[k][2])) for k in dealt) + 3 * p.row_bytes(29) + 5 * p.row_bytes(8) + p.row_bytes(6)
assert cycle == 268738592
print("table with one cycle: %d B (control)" % cycle)
print("table of the chain: %d B, %.2f times; switches %d B, 48 seed rows %d B, other rows, seed and digest %d B" %
      (p.table_bytes(), p.table_bytes() / cycle, p.switch_bytes(), 48 * p.row_bytes(29), p.table_bytes() - p.switch_bytes() - 48 * p.row_bytes(29)))
for what, lo, hi in (("29", 29, 29), ("19 to 28", 19, 28), ("9 to 18", 9, 18), ("6 and 7", 6, 8)):
    s = [x for x in p.shape.values() if lo <= x[0] <= hi]
    print("switches at level %s: %d, with %d rows and %.0f MB" % (what, len(s), sum(len(x[2]) for x in s), sum(len(d) * p.row_bytes(l, sp) for l, sp, d in s) / 1e6))
print("rows in all: %d in the large ring, 24 in the small ring" % (sum(len(d) for _, _, d in p.shape.values()) + 54))
held = lambda shapes: (sum(len(d) * (l + s) for l, s, d in shapes) + 48 * 29) * 8 * N / 1e9
print("switches and seed rows as words of 4 bytes, both halves: %.2f GB against %.2f GB" %
      (held((l, len(sp), d) for l, sp, d in p.shape.values()), held(v[1:] for k, v in SHAPES.items() if k not in ("x5", "z11", "x511"))))

lists = {"one cycle": counts.cycle()[0], "chain": counts.chain(p.text())[0]}
assert counts.total(lists["one cycle"])["switches"] == 905
calls = {"one cycle": read("\n".join(counts.lines()))[1], "chain": read(p.text())[1]}


def cells(name):
    """Counts and seconds by kind and level, for the calls that switch or divide. The replay can run a shift inside the sum that reads it, so the two share a cell."""
    level, out = {c["out"]: int(c["lvl"]) for c in calls[name]}, {}
    reader = {level[x]: int(c["lvl"]) for c in calls[name] if c["op"] == "mixsum" for x in reads(c)}
    for (op, l), n in lists[name].items():
        if op in ("mulsum", "apply", "shift", "mixsum", "rescale"):
            assert n["calls"] == PROFILE[name][op, l][0]
            cell = out.setdefault(("mixsum", reader[l]) if op == "shift" else (op, l), [Counter(), 0])
            cell[0].update(n)
            cell[1] += PROFILE[name][op, l][1]
    assert {k for k in PROFILE[name] if k[0] in ("mulsum", "apply", "shift", "mixsum", "rescale")} <= set(lists[name])
    return out


def fit(some, steps=STEPS):
    """Microseconds for each step, none negative, by least squares. The variance of a cell is taken to grow with its seconds."""
    a, b = np.array([[sum(n[x] for x in step) / s**0.5 for step in steps] for n, s in some]), np.array([1e6 * s**0.5 for _, s in some])
    scale, best = np.linalg.norm(a, axis=0), (np.inf, None)
    for used in (list(u) for k in range(len(steps)) for u in combinations(range(len(steps)), k + 1)):
        x = np.zeros(len(steps))
        x[used] = np.linalg.lstsq(a[:, used] / scale[used], b, rcond=None)[0] / scale[used]
        if x.min() >= 0:
            best = min(best, (np.linalg.norm(a @ x - b), tuple(x)))
    return {name: round(float(x), 1) for step, x in zip(steps, best[1]) for name in step}


share = lambda unit, some: sum(n[x] * unit[x] for n, _ in some for x in unit) / 1e6 / sum(s for _, s in some)  # the model over the measured seconds
base, chain = list(cells("one cycle").values()), list(cells("chain").values())
low, high = ([c for (_, l), c in cells("one cycle").items() if (l > 18) == side] for side in (False, True))
forms = {"all steps": STEPS, "no conversions": STEPS[:1] + STEPS[2:], "no transforms": STEPS[1:]}
FITS = {name: fit(base, steps) for name, steps in forms.items()}
UNIT = FITS["all steps"]
for name, w in lists.items():
    n = counts.total(w)
    print("%s: %d switches, %d cuts into digits, %d divisions, %d transforms, %d pairs of limbs converted, %d limbs of keys read" %
          (name, n["switches"], n["cuts"], n["divisions"], n["forth"] + n["back"], n["convert"], n["key"]))
print("unit costs in microseconds, and the model over the measured seconds: on cells of the base list over 0.1 s; above level 18 after a fit below; on the chain")
for name, unit in FITS.items():
    each, held = [share(unit, [c]) for c in base if c[1] > 0.1], share(fit(low, forms[name]), high)
    assert abs(held - 1) < 0.1
    print("  %s: %s; %.2f to %.2f; %.2f; %.2f" % (name, ", ".join("%s %.0f" % x for x in unit.items()), min(each), max(each), held, share(unit, chain)))
flat = share(fit(low, (("switches",),) + STEPS[3:]), high)
assert abs(flat - 1) > 0.1
print("  control, one cost for each switch in place of transforms, conversions and key reads: %.2f above level 18, which is off as it must be" % flat)
b, crate = timed("chain over base list"), timed("a block of the crate, s")
print("a block of the chain took %.2f times the base list in the replay, and %.2f times the crate, which took %.1f s there and has %.1f in its row" %
      (b, timed("the replay of the chain over the crate"), crate, CRATE[1]))
print("at the first ratio it takes %.0f s on one thread and %.0f core-seconds on eight, from the rows' %.1f and %.1f" % (b * CRATE[1], b * CRATE[8], CRATE[1], CRATE[8]))
cell = re.search(r"graupel.md#t17-n25-f16-block7-threads8\).*", (NOTE / "benchmarks/README.md").read_text())[0].split("|")[7].split()
rate = float(re.search(r"17 of 25: accept ([\d.]+)", Path(__file__).with_name("costs.out").read_text())[1])
assert cell[1] == "s"
print("a later signature at 17 of 25, core-seconds: %.1f from the base's %s in benchmarks/README.md; %.1f from the replay's blocks alone at the rate %.3f" %
      (b * float(cell[0]), cell[0], timed("a block of the chain, s") / 7 / rate, rate))
n = counts.total(counts.chain(p.text())[1])
print("Load derives nothing: %d switches for the strands of Gamma, against %d for the base beside its derivations" % (n["switches"], counts.total(counts.cycle()[1])["switches"]))
for pages in ("freed", "new"):
    grown = timed("load of the chain on %s pages, s" % pages) + p.table_bytes() / cycle * timed("of it rows and hash on %s pages, s" % pages)
    print("a whole load on %s pages, if rows and hash grow with the bytes: %.0f s, or %.2f times the base's" % (pages, grown, grown / timed("the crate's load from bytes on %s pages, s" % pages)))
