"""The rows of parameters, read from the crate, and the mean cost of a session."""
import math
import re
from pathlib import Path

SOURCE = (Path(__file__).resolve().parents[2] / "rime/src/params.rs").read_text()
LEVEL = {65: dict(k=6, l=5, eta=4, tau=49), 87: dict(k=8, l=7, eta=2, tau=60)}

# The measured rate at which an attempt that all signers accept gives a valid signature.
COMBINE = {
    "STOCK_65": {(2, 2): .941, (2, 3): .936, (2, 4): .930, (2, 5): .923, (3, 3): .888, (3, 4): .858, (3, 5): .835, (4, 4): .828, (4, 5): .774, (5, 5): .764},
    "STOCK_87": {(2, 2): .957, (2, 3): .948, (2, 4): .943, (2, 5): .937, (3, 3): .920, (3, 4): .897, (3, 5): .888, (4, 4): .871, (4, 5): .826, (5, 5): .816},
    "ESTIMATES_65": {(3, 5): .936, (4, 5): .884, (4, 7): .867, (5, 7): .800, (5, 9): .774, (6, 9): .700, (7, 10): .619},
    "ESTIMATES_87": {(4, 7): .947, (5, 7): .911, (5, 8): .911, (6, 8): .872, (5, 9): .903, (6, 9): .872, (7, 10): .776},
}


def lines(name):
    body = re.search(r"const %s: .*?= \[\n(.*?)\n\];" % name, SOURCE, re.S).group(1)
    return sorted([int(x) for x in re.findall(r"-?\d+", line)] for line in body.splitlines())


class Row:
    """One line of a table whose first twelve columns are T, N, vp1, vp2, K, V, hidden, Z ln M, nom, tilt, off, nb."""

    def __init__(self, name, x):
        self.name, self.level = name, int(name[-2:])
        self.t, self.n, self.K, self.V, self.hidden, self.nom, self.more = x[0], x[1], x[4], x[5], x[6], x[8], x[12:]
        eta = LEVEL[self.level]["eta"]
        self.var = (x[2] / 256, x[3] / 256) if x[2] else (eta * (eta + 1) / 3,) * 2
        self.L = math.lcm(*range(1, min(self.t, self.n - self.t + 1) + 1))
        self.Z = 64 * self.L**2 * self.V
        self.M = math.exp(x[7] / self.Z)
        self.cell = f"{self.t} of {self.n}"
        # Where no rate is listed, take the one at which K attempts fail with chance 2^-8.
        self.c = COMBINE.get(name, {}).get((self.t, self.n)) or min(1, (1 - 2**(-8 / self.K)) * self.M**self.t)

    def session(self, form):
        """(K, chance of failure, mean bytes sent for a signature, mean rounds after the message)."""
        K = self.more[0] if form == "flags" and self.name.startswith("STOCK") else self.K
        p, k, l = self.M**-self.t, LEVEL[self.level]["k"], LEVEL[self.level]["l"]
        fixed, response = 128 + 320 * k * K + 48 + (K + 7) // 8, 736 * l
        if form == "masked":
            fail = (1 - p * self.c)**K
            return K, fail, (fixed + response * K / self.M) / (1 - fail), (2 + fail) / (1 - fail)
        joint = [math.comb(K, j) * p**j * (1 - p)**(K - j) for j in range(K + 1)]
        fail = sum(x * (1 - self.c)**min(j, 4) for j, x in enumerate(joint))
        sent = fixed + response * sum(x * min(j, 4) for j, x in enumerate(joint))
        return K, fail, sent / (1 - fail), (3 - joint[0] + fail) / (1 - fail)


def rows(name):
    """Rows above five parties on stock pieces have no masked form (K = 0), and rows.py prices them."""
    return [Row(name, x) for x in lines(name) if x[4]]


def row(name, t, n):
    return next(r for r in rows(name) if (r.t, r.n) == (t, n))


def control(what, seen):
    """A planted change must be seen."""
    assert seen, "control not seen: " + what
    print("control seen:", what)
