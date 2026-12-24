"""The rows of proofs/glaze.md: Table 3 (ML-DSA-65, cells of 10 bits), read from code/glaze/core/src/params.rs, and
Tables 3b and 3e (cells of 11 bits, both formats, T or more signers), listed here and compared with params.rs.
B is in ten-thousandths, the level in thousandths of a nat, and the widths of the key in thousandths."""
import os
import re
from collections import namedtuple
from fractions import Fraction
from math import lcm

HERE = os.path.dirname(os.path.abspath(__file__))
PARAMS = open(os.path.join(HERE, "..", "..", "glaze", "core", "src", "params.rs")).read()
Q = 8380417
Format = namedtuple("Format", "name k l tau spread smooth hints")
F65 = Format("65", 6, 5, 49, 44.76, 1183, 55)
F87 = Format("87", 8, 7, 60, 54.9, 941, 75)
WIDE, NARROW, ONE = (7200, 1475), (1000, 663), (1000, 1000)


class Row(namedtuple("Row", "fmt widths t n signers dev1 dev2 b level chain bits")):
    @property
    def name(self):
        key = "" if self.widths == WIDE else " (%g, %g)" % (self.widths[0] / 1000, self.widths[1] / 1000)
        return "%s%s, %d of %d, %d sign" % (self.fmt.name, key, self.t, self.n, self.signers)

    @property
    def m(self):
        return self.n - self.t + 1

    @property
    def honest(self):
        """The counts h of honest signers in a set, when T - 1 parties are corrupt."""
        return range(self.signers - self.t + 1, min(self.signers, self.m) + 1)

    @property
    def sizes(self):
        """Coefficients in the two parts of a key or nonce."""
        return 256 * self.fmt.l, 256 * self.fmt.k

    @property
    def scale(self):
        return lcm(*range(1, min(self.m, self.signers) + 1))

    @property
    def draw_variances(self):
        """The variances of Sigma_0 on the two parts, as key.rs forms them."""
        cell, s = (Q - 1) >> self.bits, self.signers
        return Fraction(self.dev1 ** 2, s) - 256, Fraction(12 * self.dev2 ** 2 - s * cell ** 2, 12 * s) - 256

    @property
    def omega2(self):
        v1, v2 = self.draw_variances
        return max(1200 ** 2 / v2, 32 * self.fmt.smooth ** 2 / v1)

    @property
    def derived(self):
        """m0, the scale S times 2^64, and b, as params.rs derives them."""
        one, l2 = 2 ** 64, 12786308645202655660
        m0 = (702 * self.b + 99999) // 100000
        s = (9 ** 6 * 6 * one * one) // (m0 * l2)
        return m0, s, ((s * (self.b * one // 10000) + one // 2) // one) >> 64

    @property
    def big_b(self):
        _, s, b = self.derived
        return float(Fraction(b * 2 ** 64, s))


def _numbers(pattern):
    return [[int(x.replace("_", "")) for x in re.findall(r"\d[\d_]*", m)] for m in re.findall(pattern, PARAMS)]


def table_3():
    return [Row(F65, WIDE, t, n, t, d1, d2, 10 * b, 10 * level, chain, 10)
            for t, n, d1, d2, b, level, chain, *_ in _numbers(r"\n    row65\(([^)]*)\)")]


TABLE_3B = [
    Row(F65, WIDE, 13, 19, 13, 130000, 23500, 1515, 5141, 21, 11),
    Row(F87, NARROW, 13, 19, 13, 112500, 21250, 808, 2781, 14, 11),
    Row(F87, NARROW, 17, 25, 17, 120000, 22750, 908, 3565, 16, 11),
    Row(F87, ONE, 13, 19, 13, 115000, 22750, 1115, 3812, 17, 11),
    Row(F87, ONE, 17, 25, 17, 120000, 23750, 1287, 5006, 20, 11),
    Row(F65, WIDE, 13, 19, 19, 120000, 21250, 858, 3569, 16, 11),
    Row(F65, WIDE, 17, 25, 18, 132500, 24000, 1399, 5583, 22, 11),
    Row(F65, WIDE, 17, 25, 25, 122500, 22000, 931, 4435, 19, 11),
    Row(F87, NARROW, 13, 19, 19, 105000, 19500, 466, 1975, 12, 11),
    Row(F87, NARROW, 17, 25, 25, 107500, 20250, 496, 2418, 13, 11),
]
TABLE_3E = [
    Row(F87, NARROW, 5, 5, 5, 105000, 18500, 388, 856, 9, 11),
    Row(F87, NARROW, 8, 8, 8, 105000, 19000, 468, 1280, 10, 11),
    Row(F87, NARROW, 17, 17, 17, 110000, 20750, 619, 2456, 13, 11),
    Row(F87, NARROW, 5, 7, 5, 105000, 19250, 473, 1041, 9, 11),
    Row(F87, NARROW, 5, 7, 6, 105000, 18500, 393, 941, 9, 11),
    Row(F87, NARROW, 5, 7, 7, 105000, 18250, 354, 913, 9, 11),
    Row(F65, WIDE, 5, 7, 5, 120000, 21000, 862, 1890, 12, 11),
    Row(F65, WIDE, 5, 7, 6, 117500, 20500, 690, 1642, 11, 11),
    Row(F65, WIDE, 5, 7, 7, 115000, 20250, 613, 1567, 11, 11),
]


def in_crate():
    """The rows with cells of 11 bits that params.rs holds."""
    name = {"WIDTHS_RIME_87": NARROW, "WIDTHS_ONE_87": ONE}
    out = [Row(F65, WIDE, *r[:8], 11) for r in _numbers(r"\n    row65_cells11\(([^)]*)\)")]
    for w, rest in re.findall(r"\n    row87\((\w+), ([^)]*)\)", PARAMS):
        out.append(Row(F87, name[w], *[int(x.replace("_", "")) for x in rest.split(",")][:8], 11))
    return out


assert len(table_3()) == 12
assert sorted(in_crate()) == sorted(TABLE_3B + TABLE_3E), "Tables 3b and 3e differ from params.rs"
