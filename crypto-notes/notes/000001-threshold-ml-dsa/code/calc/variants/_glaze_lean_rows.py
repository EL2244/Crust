"""The rows of proofs/glaze-lean.md and its two scales (section 3).
Widths, B, level, chain and block come from specs/reference/glaze_centred.py, which holds the 50 rows of specs/glaze-centred.md."""
import sys
from collections import namedtuple
from importlib import import_module
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "specs" / "reference"))
ref = import_module("glaze_centred")

# B in ten-thousandths, the level in thousandths of a nat, key widths in thousandths; dev0 = dev2 on a plain row
Row = namedtuple("Row", "no fmt w1 w2 t n signers bits dev1 dev2 dev0 b level chain block")
LISTED = {no: Row(*r[:10], r[10] or r[9], *r[11:15]) for no, r in ref.TABLES.items()}
# The two rows that the reserve of the comb of 64 moves
MOVED = {220: LISTED[20]._replace(no=220, b=1037, level=4057, chain=18, block=60), 216: LISTED[16]._replace(no=216, b=819, level=3919, chain=17, block=52)}
ROWS = {**LISTED, **MOVED}
# Row number and points of the comb
OWN_ROWS = [(101, 128), (102, 128), (103, 128), (104, 128), (105, 128), (106, 128), (107, 64), (109, 64), (112, 128), (113, 128), (114, 64), (115, 64)]
CENTRED_ROWS = [(25, 128), (26, 128), (28, 128), (27, 128), (7, 64), (12, 64), (220, 64), (216, 64)]
RESERVE = {128: 16, 64: 26}  # D_0 in thousandths
# The divisor D, ten times the factor of B in m_0, the cut on kappa_1..127 and the range of kappa_0
Scale = namedtuple("Scale", "d per cut low high")
SCALES = {"Glaze's": Scale(9 ** 6, 702, 364, -29524, 29524), "one cut": Scale(2 ** 21, 3981, 364, -29524, 29524), "two cuts": Scale(32 * 11 ** 5, 7967, 544, 0, 14640)}
label = lambda r: "%s (%d, %d of %d, %d sign)" % ("%d moved" % (r.no - 200) if r.no > 200 else r.no, r.fmt, r.t, r.n, r.signers)


def derived(row, scale):
    """m_0, the scale S times 2^64, b, and B^2/2 times 2^64, in the integers of the specification."""
    m0 = -(-scale.per * row.b // 100000)
    s = scale.d * 6 * 2 ** 128 // (m0 * ref.L2)
    b = ref.fmul(s, row.b * 2 ** 64 // 10000) >> 64
    over = b * 2 ** 128 // s
    return m0, s, b, ref.fmul(over, over) // 2
