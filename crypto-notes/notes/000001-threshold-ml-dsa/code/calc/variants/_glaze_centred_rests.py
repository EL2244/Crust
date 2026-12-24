"""Dealt rests at N = T for the rows of specs/glaze-centred.md. A rest is one piece, and its entries follow the tables of
Rime's Sample in the reference, with numpy's generator in place of the dealer's stream."""
import sys
from importlib import import_module
from pathlib import Path

import numpy as np

NOTE = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(NOTE / "specs/reference"))
C = import_module("glaze_centred")


def masses(width):
    """The chances of the values from -255 to 255, for a width in thousandths."""
    keep, alias, steps, _ = C.table(width * width, 10**6)
    assert steps == 0
    size = list(keep)
    for place, other in enumerate(alias):
        size[other] += 2**96 - keep[place]
    half = np.array([v / 2**105 for v in size[1:]])
    return np.concatenate([half[::-1], [size[0] / 2**104], half])


def rests(rng, no, count):
    """An array of count rests of l + k polynomials."""
    k, l = C.FM[C.ROW[no][0]][:2]
    draw = lambda width, n: rng.choice(np.arange(-255, 256, dtype=np.int32), size=(count, n, 256), p=masses(width))
    return np.concatenate([draw(C.TABLES[no][2], l), draw(C.TABLES[no][3], k)], 1)


def divisors(no):
    """The variances less 16^2, one for each polynomial."""
    k, l = C.FM[C.ROW[no][0]][:2]
    v1, v2, v0 = (top / den for top, den in map(C.less, C.variances(C.ROW[no])))
    return np.array([v1] * l + [v0] + [v2] * (k - 1))
