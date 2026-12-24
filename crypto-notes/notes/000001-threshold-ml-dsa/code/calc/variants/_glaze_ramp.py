"""The rows and keys of Glaze on a ramp.

Variances count in units of a hard key. The key is that of Rime on a ramp with all holder sets, and rime_wider_ramp.py gives the variances of pieces and
noises and the weights of a rest. The widths of a hard key are Glaze's, times 1.0033 as in Glaze's cost model."""
from collections import namedtuple
from functools import lru_cache
from math import comb
from pathlib import Path

import numpy as np

Q, TAU, WINDOW, RHO = 8380417, 49, 3.5, (7.2 * 1.0033, 1.475 * 1.0033)
CELL = ((Q - 1) // 1024) ** 2 / 12  # the variance of rounding to a cell of 10 bits
Row = namedtuple("Row", "t n f dev1 dev2 b level chain block m0")
ROWS = [Row(3, 5, 1, 105000, 20000, .0434, .75, 9, 2, 4), Row(5, 7, 2, 105000, 20000, .0468, 1.01, 9, 3, 4), Row(7, 10, 3, 105000, 20000, .0497, 1.25, 10, 4, 4),
        Row(9, 13, 4, 105000, 20000, .0517, 1.47, 11, 4, 5), Row(11, 16, 5, 107500, 20000, .0530, 1.67, 11, 5, 5), Row(13, 19, 6, 112500, 20000, .0538, 1.84, 12, 6, 5),
        Row(15, 22, 7, 110000, 20000, .0555, 2.04, 12, 8, 6), Row(17, 25, 8, 112500, 20000, .0569, 2.23, 13, 9, 6)]


def head(name, stop):
    """The definitions of a script in this folder, up to its first output."""
    path = Path(__file__).absolute().parent / name
    space = {"__file__": str(path), "__name__": name}
    exec(path.read_text().split(stop)[0], space)
    return space


optimum = head("rime_wider_ramp.py", "def family")["optimum"]


@lru_cache(None)
def key(t, n, f):
    """v, noise, beta and e of the row's key: estimates of triples, or of pairs where a piece has three holders."""
    return optimum(n, t, f, [3] if n - t + 1 > 3 else [2])


def parts(t, n, f, corrupt):
    """The hidden sum is D + R beside this many corrupt signers: R sums the honest rests, and D is the weighted estimates of honest groups.
    Gives the covariance of (D, R). With no corrupt signer D is the key less all rests."""
    k, g, inside, idle = key(t, n, f), n - t + 1, t - corrupt, n - t
    held = [m for m in range(max(1, g - idle), min(g, inside) + 1)]  # honest signers among the holders of a hidden piece
    count = np.array([comb(inside, m) * comb(idle, g - m) for m in held], float)
    d = np.array([sum((a + 1) * x * comb(m, a + 1) * comb(g - m, s - 1 - a) for (s, a), x in k["beta"].items()) for m in held])
    noise = sum(k["noise"][s] * comb(inside, a + 1) * comb(idle, s - 1 - a) * ((a + 1) * x) ** 2 for (s, a), x in k["beta"].items())
    whole, cross, shown = k["v"] * count.sum(), k["v"] * (count * d).sum(), k["v"] * (count * d * d).sum() + noise
    return np.array([[shown, cross - shown], [cross - shown, whole - 2 * cross + shown]])


def variances(t, dev1, dev2):
    """One signer's variances on the two parts, less the cell's rounding and the 16^2 of the last rounding (the covariance that the key check reads)."""
    return dev1 ** 2 / t - 256, dev2 ** 2 / t - CELL - 256
