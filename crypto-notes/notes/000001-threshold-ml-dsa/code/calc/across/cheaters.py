"""Signer sets that a coordinator runs beside cheaters (ideas/across/cheaters.md, proofs/cheaters.md).

Run: python3 code/calc/across/cheaters.py      (it reads the parameter tables of code/rime/reference)
"""
import sys
from fractions import Fraction
from math import comb, exp
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "rime" / "reference"))
import suites


def random_sets(n, t, j):
    """Mean number of uniformly drawn signer sets until one holds no cheater."""
    return Fraction(comb(n, t), comb(n - j, t))


def graupel_verdicts(n, t, j):
    """Most sessions that end in a verdict when verdicts are names or pairs."""
    a = min(n - t - j, j)
    return a + comb(j - a + 2, 2) - 1


def moulin_majority_failures(n, t, f, j):
    """Most signer sets that fail with a finding under the plan of majority Moulin."""
    e = n - t
    j0 = min(f, e) // 2
    if j <= j0:
        return j
    rest = j if 2 * j <= e else e - j + comb(2 * j - e + 2, 2) - 1
    return j0 + 1 + rest


def arcs_block(rates, steps=1000):
    """Lays arcs end to end on a circle; returns whether they cover it, and each arc's share of a grid."""
    starts = [sum(rates[:i]) for i in range(len(rates))]
    inside = lambda u, i: (u - starts[i]) % 1 < rates[i]
    grid = [Fraction(2 * k + 1, 2 * steps) for k in range(steps)]
    covered = all(any(inside(u, i) for i in range(len(rates))) for u in grid)
    return covered, [Fraction(sum(inside(u, i) for u in grid), steps) for i in range(len(rates))]


n, t, f = 25, 17, 8
print(f"{t} of {n}: failed sets (sets run are one more), and random sets drawn until one is clean")
print("cheaters  ROAST  Graupel  majority Moulin  random sets (mean)")
for j in range(n - t + 1):
    print(f"{j:8}  {j:5}  {graupel_verdicts(n, t, j):7}  {moulin_majority_failures(n, t, f, j):15}  {float(random_sets(n, t, j)):18,.1f}")
print(f"best search with memory at {n - t} cheaters, mean: {(comb(n, t) + 1) // 2:,}")
for rates in ([Fraction(2, 5)] * 3, [Fraction(3, 10)] * 3):
    covered, shares = arcs_block(rates)
    print("arcs", [float(r) for r in rates], "cover the circle:", covered, "shares:", [float(s) for s in shares])

print("Rime, all T signers of a session: the sum T (1 - 1/M) of the refusal rates. Blocking at honest rates needs 1 or more.")
print("Left out: the open and clear suites, where a pass shows the response, and the shaped suites, which run another test.")
for s in suites.SUITES.values():
    if s.form in ("masked", "flags", "stamped", "plain") and not s.shaped:
        rows = [P for T in range(2, 11) for N in range(T, 11) if (P := suites.params(s, T, N))]
        sums = {(P.T, P.N): P.T * (1 - exp(-P.places[0].lnMZ / P.places[0].Z)) for P in rows}
        show = lambda keep: ", ".join(f"{T} of {N} {x:.3f}" for (T, N), x in sums.items() if keep(T, x)) or "none"
        print(f"suite {s.byte}: {len(rows)} rows; below 1: {show(lambda T, x: x < 1)}; two signers at 1 or more: {show(lambda T, x: T == 2 and x >= 1)}")
