"""How far a chosen t0 that passes the test of an import slows signing, for specs/gyre.md, B.9.

Run: python3 import_t0.py      (about four minutes on one core)
The test of step 1 asks that the squares of t0 sum to at most 5 * 2^31. Only the count of hints in step 3 of A.7 reads t0, so
signing slows by the share of attempts within the windows that keep to 55, for a uniform t0 over that for the pattern. As in
circuit.py, v is uniform on its window and c is a uniform challenge. For each of 40,000 challenges the chance is exact, and
all patterns meet the same challenges. Each pattern is scaled to the bound. The list is a choice of ours, not a search over all
t0, so it bounds nothing. The last lines blur the tone and count the keys in range whose t0 lies that near it, in the mean over
ExpandA as a random function. They say whether such keys exist, and nothing on the work to find one.
"""
import re
import sys
from math import log2, pi, sqrt
from pathlib import Path

import numpy as np
from numba import njit

G2, OMEGA, TAU, LO, HI, UP, DOWN, BOUND, DRAWS = 261888, 55, 49, -261683, 261682, 9, 8, 5 * 2**31, 40000
rng = np.random.default_rng(9)
PLACES = np.array([rng.choice(256, TAU, replace=False) for _ in range(DRAWS)])
SIGNS = rng.choice((-1, 1), (DRAWS, TAU))


@njit
def keeps(t0, places, signs):
    """For each challenge, the chance of at most 55 counted coefficients. t0 holds one vector, or one for each challenge in turn."""
    out = np.empty(len(places))
    for i in range(len(places)):
        t, law = t0[i % len(t0)], np.zeros(OMEGA + 1)
        law[0] = 1.0
        for k in range(6):
            e = np.zeros(256, np.int64)
            for p, s in zip(places[i], signs[i]):
                e[p:] += s * t[k, :256 - p]
                e[:p] -= s * t[k, 256 - p:]
            for x in e:
                pr = min(max(HI - (G2 - UP - x), 0) + max(DOWN - G2 - x - LO + 1, 0), HI - LO + 1) / (HI - LO + 1)
                for h in range(OMEGA, 0, -1):
                    law[h] = law[h] * (1 - pr) + law[h - 1] * pr
                law[0] *= 1 - pr
        out[i] = law.sum()
    return out


def fit(shape, noise=0):
    """The largest multiple of the shape, plus noise, that passes the test once it is rounded and cut to the range of t0."""
    lo, hi = 0.0, 1e6
    scaled = lambda a: np.clip(np.rint(a * shape) + noise, -4095, 4096).astype(np.int64)
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if (scaled(mid) ** 2).sum() <= BOUND else (lo, mid)
    return scaled(lo)


def rate(t0):
    x = keeps(t0.reshape(-1, 6, 256), PLACES, SIGNS)
    return x.mean(), x.std() / sqrt(DRAWS)


def check(name, ok, control):
    print("pass" if ok else "FAIL", name, "| control", "PASSED" if control else "failed, as it must")
    if not ok or control:
        sys.exit(1)


uniform = rng.integers(-4095, 4097, (2000, 6, 256))
base, err = rate(uniform)
stored = float(re.search(r'"hints": ([.\d]+)', (Path(__file__).resolve().parent / "circuit.out").read_text()).group(1))
check(f"2,000 uniform t0 keep {base:.4f} +- {err:.4f}, as in circuit.out ({stored})", abs(base - stored) < 0.001, abs(rate(uniform * 21 // 20)[0] - stored) < 0.001)
edge = np.where(rng.random((6, 256)) < 0.5, -4095, 4096)
check("all these t0 pass the test, and one at the ends of the range does not", ((uniform**2).sum((1, 2)) <= BOUND).all(), (edge**2).sum() <= BOUND)
j = np.arange(256)
tone = lambda k, phase=0.3: np.cos((2 * k + 1) * pi / 256 * j + phase)
six = lambda row: np.tile(row, (6, 1))
shapes = [("random signs", rng.choice((-1.0, 1.0), (6, 256))), ("one value", six(np.ones(256))), ("alternating signs", six((-1.0) ** j))]
shapes += [(f"the tone cos((2k + 1) pi j / 256 + 0.3) in all six polynomials, k = {k}", six(tone(k))) for k in (0, 1, 7, 31, 63, 64, 100, 127)]
shapes += [("k = 31, a phase for each polynomial", np.stack([tone(31, a / 2) for a in range(6)])), ("the signs of k = 31", six(np.sign(tone(31)))),
           ("k = 31 and 100 added", six(tone(31) + tone(100))), ("k = 31 in three polynomials and 100 in three", np.stack([tone(31 if a < 3 else 100) for a in range(6)])),
           ("a tone of its own in each polynomial", np.stack([tone(10 + 17 * a) for a in range(6)])), ("k = 31 in five polynomials", np.stack([tone(31) * (a < 5) for a in range(6)]))]
print("pattern: largest entry, squares over the bound; share within 55 hints; factor on attempts")
factors = []
for name, shape in shapes:
    t0 = fit(shape)
    p, e = rate(t0)
    factors.append(base / p)
    print(f"{name}: {abs(t0).max()}, {(t0**2).sum() / BOUND:.4f}; {p:.4f} +- {e:.4f}; {base / p:.3f} +- {base * e / p**2:.3f}")
print(f"the largest factor {max(factors):.2f}; at the ends of the range, which the test refuses, {base / rate(edge)[0]:.0f}")
for d in (64, 256):
    p, e = rate(fit(six(tone(31)), rng.integers(-d, d + 1, (6, 256))))
    print(f"k = 31 with uniform noise up to {d}: factor {base / p:.3f} +- {base * e / p**2:.3f}; seeds and secrets in [-4, 4] with t0 that near"
          f" one tone: 2^{256 + 2816 * log2(9) - 1536 * (13 - log2(2 * d + 1)):.0f}")
