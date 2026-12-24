"""Seconds of a list of calls on Graupel's engine, for generator-forms.py, generator-others.py and generator-lock-budget.py.

Counts and fitted unit costs are those of graupel/acyclic_costs.py for the base list, whose output gives their misses on up to 34 limbs. On
longer moduli they are not tested. The variable FIT picks one of its other two fits, and generator-work-spread.py shows what this moves. Sums
with public factors take the rate that the replay of the base list shows. One factor then scales all to the benchmark's row for a block on
one thread. Seconds are for degree 61,440. The caller scales them by the degree, and names the cost of a transform per word.
"""
import contextlib
import io
import json
import os
import re
import runpy
import sys
from math import log2
from pathlib import Path

CODE = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(CODE / "calc/graupel"))
with contextlib.redirect_stdout(io.StringIO()):
    model = runpy.run_path(str(CODE / "calc/graupel/acyclic_costs.py"))
counts, UNIT, BLOCK = model["counts"], model["FITS"][os.environ.get("FIT", "all steps")], model["lists"]["one cycle"]
CALLS = counts.read("\n".join(counts.lines()))[1]                     # the block down to level 6
SHAPE = lambda k: (tuple(counts.SHAPES[k][3]), counts.SHAPES[k][2])
BITS = [log2(p) for p in counts.BASE]
DEGREE, MODULUS, SPECIAL = 61440, sum(BITS), sum(BITS[29:]) / 5
LEVEL, POWER = sum(BITS[18:28]) / 10, log2(769) / 2                   # a level of the look-ups; the size of the prime above 769
sums = sum(s for (op, _), (_, s) in model["PROFILE"]["one cycle"].items() if op == "lin")
SUM = 1e6 * sums / sum(n["limb"] for (op, _), n in BLOCK.items() if op == "lin")
SHARE = model["timed"]("the share of inner products and look-ups in a block of the crate")
rows = map(json.loads, (CODE.parent / "benchmarks/rows/graupel-fhe.jsonl").read_text().splitlines())
ROW = next(x["value"] / 1e3 for x in rows if x["what"] == "cpu-block" and x["setting"]["threads"] == 1)
RATE = float(re.search(r"window 5 to 25: ([\d.]+)", (CODE / "calc/graupel/accept_rate.out").read_text())[1])


def raw(tally, transform=1.0):
    unit = lambda op, x: SUM if (op, x) == ("lin", "limb") else UNIT[x] * (transform if x in ("forth", "back") else 1)
    return sum(n[x] * unit(op, x) for (op, _), n in tally.items() for x in UNIT) / 1e6


seconds = lambda calls, shape, transform=1.0: raw(counts.tally(calls, shape), transform) * ROW / raw(BLOCK)
above = lambda level: [c for c in CALLS if int(c["lvl"]) + int(c.get("drop", 0)) > level]


def digits(bits, cap):
    """First primes of the digits of a key, each as wide as the cap allows."""
    starts, width = [0], 0
    for i, b in enumerate(bits):
        if width + b > cap + 1e-9:
            starts, width = starts + [i], 0
        width += b
    return tuple(starts)


def special(bits, starts, most, level, drop):
    """Special primes that a switch uses, by the rule of the base list: 16 bits of room over the widest digit, or all."""
    cuts = [a for a in starts if a < level] + [level]
    widest = max(sum(bits[a:b]) for a, b in zip(cuts, cuts[1:]))
    return sum(sum(bits[level - drop:level]) + i * SPECIAL < widest + 16 for i in range(most))


def control():
    got = seconds(above(18), SHAPE) / ROW
    assert abs(got / SHARE - 1) < 0.1 and abs(seconds(above(9), SHAPE) / ROW / SHARE - 1) > 0.1
    return ("the model gives the inner products and look-ups %.2f of a block, within a tenth of the measured %.2f; control, with the lifts counted in: %.2f, which is off as it must be"
            % (got, SHARE, seconds(above(9), SHAPE) / ROW))
