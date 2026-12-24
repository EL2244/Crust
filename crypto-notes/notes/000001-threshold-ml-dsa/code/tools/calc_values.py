#!/usr/bin/env python3
"""Prints values of scripts in calc/ that crates hold as literals, one group to a line, for the rows of reference.py.

Run, from code/: python3 tools/calc_values.py NAME   for a name of the table at the end.
Most values come from the stored outputs, which check.sh calc makes again, and those of Nunatak on cores from the scripts'
functions. The scripts read no source of these crates. They are counts and tables by formulas, not second implementations.
"""
import re
import sys
from pathlib import Path

CALC = Path(__file__).resolve().parents[1] / "calc"
sys.path[:0] = [str(CALC / "variants"), str(CALC)]


def out(script):
    return (CALC / script).with_suffix(".out").read_text()


def row_errors():
    return [line.split() for line in re.findall(r"^ +0x.*", out("graupel/row_error_table.py"), re.M)]


def chains():
    """Chains of Frazil's noise, for three pairs of row and honest members."""
    rows = re.findall(r"^ +(\d); (\d+) \| \((\d+); ([\d,]+)\), \d+ \| \((\d+); ([\d,]+)\)", out("variants/moulin_tables_constants.py"), re.M)
    form = {"3": "Three", "2": "Two"}
    return [[form[r], 25, h, *(x.replace(",", "") for x in rest)] for r, h, *rest in rows if (r, h) in (("3", "1"), ("3", "9"), ("2", "5"))]


def carries():
    """Kept carries on 19 and 22 digits, for the first listed matrix with 2f + 1 dealers and the crate's number of lines."""
    from _cores import MATRICES, depth, shows

    ms = [next(m for m in MATRICES if (m["f"], m["k"], m["dealers"]) == (f, k, 2 * f + 1)) for f, k in ((4, 3), (6, 4), (8, 4))]
    rounds = {depth(m, 22) for m in ms}
    return [[x for m in ms for x in (m["f"], *(round(shows(m, n) * m["k"]) for n in (19, 22)))], [22, "last", 1, *rounds]]


def attempts():
    """Attempts for a signature at f + 1 of 2f + 1 in three stages. The script for coarse cores adds 0.3%, which is taken off."""
    import _plain_cores
    from _cores import Engine

    path = CALC / "variants/nunatak_cores_costs.py"
    coarse = {"__file__": str(path)}
    exec(path.read_text().split("\nshow = ")[0], coarse)  # the definitions, without the tables
    engines = [Engine(2 * f + 1, f, f + 1) for f in (2, 4, 6, 8)]
    both = [(e.f, _plain_cores.best(e, 3, 65.6)[4], coarse["best"](e, "binary", 3)[4] / 1.003) for e in engines]
    return [[x for f, a, b in both for x in (f, f"{a:.2f}", f"{b:.2f}")]]


NAMES = {"row-errors": row_errors, "chains": chains, "carries": carries, "attempts": attempts}

for line in NAMES[sys.argv[1]]():
    print(*line)
