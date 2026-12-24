"""The rows of parameters, read from Tables 2 to 4 of the specification, and the rows for tests, which the theorem does not cover."""
import re
from functools import cache
from math import isqrt
from pathlib import Path

TEXT = (Path(__file__).resolve().parents[2] / "rime-capped.md").read_text()
TABLES = [[line.split() for line in block.splitlines()] for block in re.findall(r"^(row .*?)\n```", TEXT, re.S | re.M)]


class Row:
    """L1 and L2 stand for L' and L''."""

    def __init__(self, number):
        for names, *lines in TABLES:
            values = [int(x) for x in lines[number - 1]]
            self.__dict__.update(zip([x.replace("''", "2").replace("'", "1") for x in names], values))
        self.number, self.counts, self.dA = number, values[len(names) - 1:], 523776 // self.L
        self.dB = self.dA // self.L1


@cache
def row(number):
    """Rows 1 to 8. 128 + r is row r with a short key check, 255 is row 2 for three parties, and 254 has small counts."""
    if 1 <= number <= 8:
        return Row(number)
    if not (129 <= number <= 136 or number >= 254):
        return None
    P, n = (Row(2), 256) if number >= 254 else (Row(number - 128), 1024)
    shares = [x * n // P.nc for x in P.counts[:-1]]
    P.number, P.nc, P.counts = number, n, [x + 3 * isqrt(x) + 2 for x in shares] + [0]
    if number >= 254:
        P.T = 3
    if number == 254:
        P.Q, P.Qa, P.B1, P.B2 = 6, 60, 18 * 490 * 256, 18 * 490 * P.bB
    return P
