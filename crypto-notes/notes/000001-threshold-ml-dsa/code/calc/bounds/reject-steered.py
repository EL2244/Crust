"""Numbers for proofs/lower-bounds/reject-counts.md: free widths under steering, and the bound at wider widths.

Run:  python3 reject-steered.py              prints the counts and checks them against the file
      python3 reject-steered.py --controls   allows a larger error; each check must then fail
      python3 reject-steered.py --offsets    allows 64 times the offsets, three more hints and twice the picks; parts 1 and 2 must then fail

Every count is a lower bound, rounded down in the file.
"""
import sys
from math import erf, erfc, exp, log, pi, sqrt

import numpy as np

import _refusals as R

CONTROLS, OFFSETS = "--controls" in sys.argv, "--offsets" in sys.argv
EPS, MORE = 2.0 ** (-52 if CONTROLS else -64), 6 if OFFSETS else 0
K = np.arange(5, 9.6, 0.005)
V, L = (K + 1 / K) * sqrt(2 * pi) * np.exp(K * K / 2), K + K / (K * K + 2)
failed, count = [], 0


def check(name, x, printed, room=1.09):
    global count
    count += 1
    holds = printed <= x < room * printed
    print(("ok   " if holds else "FAIL ") + f"{name}: {printed:g} ({x:.5g})")
    if not holds:
        failed.append(name)


def bound(t, first, second, plain=False, eps=EPS):
    """ln(1/p) on free inputs, or for local tests and messages alone in honest play."""
    b = (np.sqrt(R.discount() * t) * R.shift(first, second)).max()
    x = sqrt(eps) * (1 + np.sqrt(V))
    keep = np.log(np.maximum(1 - x, 1e-300))
    return (t * (np.minimum(2, L * b) + keep) + (np.log(np.maximum(1 - t * x, 1e-300)) if plain else t * keep)).max()


def meet(falling, rising, low=5000, high=200000):
    for _ in range(22):
        mid = (low + high) / 2
        low, high = (mid, high) if falling(mid) > rising(mid) else (low, mid)
    return min(falling(low), rising(low)), low


def least(lines, bits, plain, picks=1):
    """The steered bound at T = 17: cells of the first width, 2^bits candidates, and a pick among 'picks' challenges charged to the tests."""
    edges = [0.0, *np.arange(100000, 230001, 500.0)]
    assert R.box(edges[-1]) - bits * log(2) > log(10 ** 4)
    return min(meet(lambda s: bound(17, b, s, plain) - log(picks),
                    lambda s: max(0.0, (R.box(a) if a else 0.0) + R.hints(s, lines) - bits * log(2))) + (a,)
               for a, b in zip(edges, edges[1:]))


R.WIDEST, R.WIDE = 300000, 27.0              # step 1 of Lemma 3 at a wider cut, so that the cap outlasts the offsets
print("1. All eleven deviations free, a choice among J offsets by a rule that reads no challenge, T = 17")
assert R.widest() > 30 > R.WIDE and erf(1 / sqrt(2)) + erfc(6.99 / sqrt(2)) < 0.683 and 0.683 ** 256 < 2.0 ** -140
lines = [R.tangent(m, c) for m, c in ((85, 33000), (94, 38000), (97, 39000), (100, 40000), (103, 42000), (106, 43000))]
for bits, printed in ((3, 3400), (13, 1400), (16, 1200), (21, 890)):
    for name, plain in (("free inputs", False), ("local tests or messages alone", True)):
        v, s, a = least(lines, bits + MORE, plain)
        print(f"   J = 2^{bits}, {name}: near {a:.0f}, {s:.0f}")
        check(f"J = 2^{bits}, {name}", exp(v), printed)

print("2. Rime's rule: 4,096 offsets, three places rounded either way, eight challenges, T = 17")
R.HINTS = 61 if OFFSETS else 58
R.tangent.cache_clear()
assert OFFSETS or R.widest() > R.WIDE
lines = [R.tangent(m, c) for m, c in ((97, 38000), (100, 39000), (103, 40500), (106, 42000), (109, 43000))]
for name, picks, printed in (("tests that pass at one rate on all challenges", 1, 1050), ("any local tests", 8, 160)):
    v, s, a = least(lines, 15, True, picks * (2 if OFFSETS and picks > 1 else 1))
    print(f"   {name}: near {a:.0f}, {s:.0f}")
    check(name, exp(v), printed)

print("3. The theorem on free inputs, read at other widths and errors, T = 17")
for first, second, printed in ((136000, 30000, 11500), (136000, 51000, 830), (136000, 63000, 360), (136000, 70000, 250)):
    check(f"widths {first} and {second}", exp(bound(17, first, second)), printed, 1.03)
for bits, printed in ((59, 33000), (50, 10300), (44, 4300)):
    check(f"reference widths, error 2^-{bits}", exp(bound(17, 124000, 24500, eps=EPS * 2.0 ** (64 - bits))), printed, 1.03)

print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 10 if OFFSETS else 0) else 1)
