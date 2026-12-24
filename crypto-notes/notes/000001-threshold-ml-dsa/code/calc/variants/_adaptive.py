"""The changes of proofs/pingo-adaptive.md to the entries and the relation of proofs/pingo.md."""
import json
from fractions import Fraction
from pathlib import Path

import _pingo
from _shared_fixed import HIGH, row

ROWS = json.loads((Path(_pingo.__file__).absolute().parent / "_pingo_rows.json").read_text())
F = {5: 2, 7: 3, 9: 4, 13: 6, 17: 8}
ENDS12 = list(zip([2**15] + [h - 1 for h in HIGH[:-1]], HIGH))  # the least and the largest honest radius of each shell, at 12 bits
CENTRES = [(a + b) // 2 for a, b in ENDS12]
SIZES16 = [14] + [10] * 14 + [13]
OLD = dict(_pingo.ENTRIES)
NEW = dict(direction=OLD["direction"], rank=OLD["rank"], radius_low=(14, 1), radii=(10, 14), radius_top=(13, 1))
NEW |= {k: v for k, v in OLD.items() if k not in NEW}
LEAF = 257 + 1 + 16


def slack(b):
    """The most by which two scores that meet (R8) and (R9) on one leaf, toss and challenge differ, if one of them is honest."""
    return (2 * row(Fraction(str(b)))[2] + 2**30) >> 63
