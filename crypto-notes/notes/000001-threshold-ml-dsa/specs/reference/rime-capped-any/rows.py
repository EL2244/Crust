"""The rows of parameters, read from Tables 2 to 5 of the specification, and the rows for tests, read from its section 11."""
import re
from copy import copy
from functools import cache
from math import isqrt, lcm, prod
from pathlib import Path

TEXT = (Path(__file__).resolve().parents[2] / "rime-capped-any.md").read_text()
TEXT = re.sub(r"\$`(.*?)`\$", r"$\1$", TEXT)  # a formula may stand in guards
TABLES = [block.splitlines() for block in re.findall(r"^(row .*?)\n```", TEXT, re.S | re.M)]
ROWS = range(1, len(TABLES[0]))
SHIFT, SAMPLES = (int(x.replace(",", "")) for x in re.search(r"Row \$(\d+) \+ r\$ is row \$r\$ with nc = ([\d,]+)", TEXT).groups())
TESTS = {SHIFT + r: f"row {r} with {SAMPLES} samples" for r in ROWS}
TESTS |= {int(number): words for number, words in re.findall(r"Row (\d+) is (row .*?)\. ", TEXT)}


class Row:
    """L1 and L2 stand for L' and L''. sizes[k] lists vk, w(k, 1), w(k, 2), ..."""

    def __init__(self, number):
        self.names = []
        for head, *lines in TABLES:
            names = head.replace("''", "2").replace("'", "1").split()[1:]
            values = lines[number - 1].split(None, len(names))[1:]
            for name, x in zip(names, values + [""]):
                numbers = [[int(y) for y in re.findall(r"-?\d+", part)] for part in x.split(";") if part]
                setattr(self, name, {k: v for k, *v in numbers} if name == "sizes" else numbers[0] if name == "counts" else int(x))
            self.names += names
        self.number, self.g, self.dA, self.ledger = number, self.N - self.T + 1, 523776 // self.L, (self.f1, self.f2) != (1024, 1024)
        self.dB, whole = self.dA // self.L1, lcm(*range(1, min(self.T, self.g) + 1))
        self.odd = whole // (whole & -whole)
        self.den = 2**12 * self.odd

    def entries(self):
        """The number of the row, and its entries from left to right."""
        out = [self.number]
        for name in self.names:
            x = getattr(self, name)
            out += [y for k, v in x.items() for y in [k, *v]] if name == "sizes" else x if name == "counts" else [x]
        return out


@cache
def row(number):
    if number not in TESTS:
        return Row(number) if number in ROWS else None
    P = copy(row(int(re.match(r"row (\d+)", TESTS[number])[1])))
    P.number = number
    for n in map(int, re.findall(r"(\d+) samples", TESTS[number])):
        shares = [x * n // P.nc for x in P.counts[:-1]]
        P.nc, P.counts = n, [x + 3 * isqrt(x) + 2 for x in shares] + P.counts[-1:]
    for name, value in re.findall(r"(\w+) = (\w+(?: · \w+)*)", TESTS[number]):
        assert name in P.names
        setattr(P, name, prod(int(x) if x.isdigit() else getattr(P, x) for x in value.split(" · ")))
    return P
