"""Lemma 3 on lifted wires under a spoil, with digits above a lift (proofs/serac-variants-joined.md, sections 3 and 6).

Run:  python3 moulin_variants_lift_digits.py        (about two minutes on four cores)

A small program over Z_8, in one lane and with no domain. A hidden bit x is kept under the parity of rho, and v is a lifted source. Both are
held modulo 8 and lifted modulo 4 only, so each has one digit above its lift. A kept place reads the lifted bit, a bare place the lifted source,
and the check the row of the square of rho, each times a factor, which the lemma asks to be a multiple of 8/4. The check has this one row. A level
keeps its cross terms under a mask, and the last lists show X = factor rho + x0, Y = rho + 1 + y0 and Z, which reads the wire of the level.
So a level and a list read rho whole. The script counts all 524,288 states under each of 96 patterns of false replies, and compares the real
view, beside x, with that of the simulator.
"""
import sys
from itertools import product
from multiprocessing import get_context

import numpy as np

x, a, v, m, n, p, s = (t.ravel() for t in np.meshgrid(*(np.arange(k, dtype=np.int16) for k in (2, 8, 8, 8, 8, 8, 8)), indexing="ij"))
square = lambda r: (r * r + r) % 4
root = lambda t: t & 2                                    # the even root of r^2 + r = t modulo 4, for t = 0 or 2
lifted = lambda r, t: (r - root(t)) * np.where(root(t), 3, 7) % 8      # times the inverse of -1 - 2 root: held modulo 8, the parity of r modulo 4
assert all(square(r) == r and (-1 - 2 * r) * i % 8 == 1 for r, i in ((0, 7), (2, 3)))
STANDS = 2, 2, 3, 4, 5, 7, 10                             # entries of the view that stand when the first false reply is number i, or none comes
bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def true(d, kept, bare, row, rho, v, mask, mask2, x0, y0):
    """True replies from values, where each place reads the earlier replies as sent, with the errors d. Also gives the two forms under masks."""
    t, e = (square(rho) + d[0]) % 4, (x + rho + d[2]) % 2
    form = kept * (e + (1 - 2 * e) * lifted(rho, t)) % 8
    wire = (form + d[3]) % 8
    D = (wire + bare * lifted(v, (square(v) + d[1]) % 4)) % 8
    level = (row * rho * y0 + x0 * (rho + 1) + x0 * y0) % 8
    return [square(rho), square(v), (x + rho) % 2, (form - mask) % 8, D, (wire * (1 + (D + d[4]) % 2) + 4 * v) % 8,      # squares, the bit, a kept place, two bare places
            (level - mask2) % 8, (row * rho + x0) % 8, (rho + 1 + y0) % 8, (row * t + level + d[5]) % 8], form, level      # the level, X, Y, Z


def simulated(d, kept, bare, row, spoils=True, digits=4):
    """a holds the root of the first square, a digit and a coin, and m, n, p, s are uniform. The functionality takes each lifted wire as its bit."""
    r, digit, coin = a & 2, a & digits, a & 1
    D = (kept * x + bare * (v % 2)) % 8
    shown = [square(r), square(v), coin, m, D, (kept * x * (1 + (D + d[4]) % 2) + 4 * v) % 8, n, p, s, (p * s + row * d[0] + d[5]) % 8]
    stands = STANDS[next((i for i in range(6) if d[i]), 6)] if spoils else 10
    parity = (x + coin) % 2 if stands > 2 else coin       # at the doom: the digit above the lift first, then what the record fixes
    rho = np.where(parity, 3 - r, r) + digit
    _, form, level = true(d, kept, bare, row, rho, v, 0, 0, p, s)
    return shown[:stands] + true(d, kept, bare, row, rho, v, (form - m) % 8 if stands > 3 else m, (level - n) % 8 if stands > 6 else n, p, s)[0][stands:]


def distance(job):
    d, factors, how = job
    keys = [np.ravel_multi_index([x] + view, (2, 4, 4, 2) + (8,) * 7) for view in (true(d, *factors, a, v, m, n, p, s)[0], simulated(d, *factors, **how))]
    _, at = np.unique(np.r_[keys[0], keys[1]], return_inverse=True)
    return abs(np.bincount(at, np.repeat([1, -1], len(x)))).sum() / 2 / len(x)


patterns = list(product((0, 2), (0, 2), (0, 1), (0, 1, 4), (0, 1), (0, 1)))      # squares, the bit, the kept place, the bare place, the level
with get_context("fork").Pool(4) as pool:
    for name, factors, how, exact in (("factors 2, 2 and 2", (2, 2, 2), {}, True), ("factors 6, 6 and 6", (6, 6, 6), {}, True), ("factors 2, 4 and 6", (2, 4, 6), {}, True),
                                      ("factors 2, 2 and 2, and a simulator that sets the digit to 0, which no shown value can tell", (2, 2, 2), dict(digits=0), True),
                                      ("control: the kept place reads its lift times 1", (1, 2, 2), {}, False), ("control: the bare place reads its lift times 1", (2, 1, 2), {}, False),
                                      ("control: the row of the square takes the factor 1", (2, 2, 1), {}, False), ("control: factors 2, 2 and 2, and a simulator that never spoils", (2, 2, 2), dict(spoils=False), False)):
        far = pool.map(distance, [(d, factors, how) for d in patterns])
        check(f"{name}: distance above 0 on {sum(t > 0 for t in far)} of {len(patterns)} patterns, at most {max(far):.3f}, and {far[0]:.3f} with no lie", (max(far) == 0) == exact)
sys.exit(1 if bad else 0)
