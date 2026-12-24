"""The priced widths of masks, for further rows on the counts of _plain_cores.py (proofs/nunatak-plain-cores.md).

Part 2 of nunatak_plain_costs.out prints the widths W, I, W', I' of each row that meets the margin of section 4. Importing this module
makes the search of _plain_cores.py admit a pair of masks if W' I' is the count of a printed row and W I is at least the count of that row.
So a script on this module computes no margin, and its rows keep the widths whose margin that output shows.
"""
import ast
from math import inf
from pathlib import Path

import _plain_cores as PL

TEXT = (Path(__file__).resolve().parent / "nunatak_plain_costs.out").read_text()
sent = lambda cell: int(cell.split("/")[0])


def table(part):
    """The lines of one part of the output, by name, cut at the bars."""
    lines = TEXT.split("\n%d. " % part)[1].split("\n%d. " % (part + 1))[0].splitlines()[1:]
    return {cells[0]: cells[1:] for cells in ([c.strip() for c in line.split("|")] for line in lines if "|" in line)}


# name: kB sent in one stage, in three stages and for a first signature, and (b, b', b2, kept products, outputs, W, I, W', I') of three stages
SHORT = {name: (sent(c[0]), sent(c[1]), int(c[2].split(";")[0]), ast.literal_eval(c[2].split(";")[2].strip())) for name, c in table(2).items()}
# name: kB sent one at a time and four at once, and (b, b', b2, kept products, b_m, b'_m)
BAND = {name: (sent(c[0]), sent(c[1]), ast.literal_eval(c[2].split(";")[2].strip())) for name, c in table(4).items()}
PAIRS = sorted({(p[5] * p[6], p[7] * p[8]) for *_, p in SHORT.values()})
PL.gap = lambda values, values2, model=None: inf if any(values >= a and values2 == b for a, b in PAIRS) else -inf


def best(e, stages=3, **kw):
    return PL.best(e, stages, 0, **kw)
