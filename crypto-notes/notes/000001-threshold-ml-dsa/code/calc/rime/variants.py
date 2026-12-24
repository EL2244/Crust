"""Two levers on the form with share estimates, in a first-order model: one signer above the threshold, and published estimates.

The model keeps a row's total noise, its rate of combining and its ratio of ln M to the mean length of the shift.
So ln M grows as sqrt(m / V), for the squared length m of the rest, where s signers share the noise budget hidden^2 = s (V + cell^2 / 12), and attempts are M^s / c.
Run: python3 variants.py
"""
import math
from scipy.optimize import minimize
from _sharing import Pieces, with_estimates
from _table import control, row, rows

CELL = (8380417 / 1024)**2 / 12


def attempts(r, e, signers):
    V = r.hidden**2 / signers - CELL
    return math.exp(signers * math.log(r.M) * math.sqrt(e / with_estimates(r) * (r.hidden**2 / r.t - CELL) / V)) / r.c


print("more signers, with the row's pieces and noises and the best weights: T of N | m and attempts at T, T + 1, T + 2 signers")
for r in rows("ESTIMATES_65"):
    cells = [(with_estimates(r, s, printed=False), s) for s in range(r.t, min(r.t + 2, r.n) + 1)]
    print(r.cell, "|", " | ".join(f"{e:.2f}, {attempts(r, e, s):.0f}" for e, s in cells))


def least(t, n, public):
    """The least m over a piece's variance and the two noises."""
    P = Pieces(t, n)
    e = lambda x: P.rest(*map(math.exp, x), public=public) / P.kept(*map(math.exp, x))
    return min(minimize(e, start, method="Nelder-Mead", options=dict(xatol=1e-3, fatol=1e-6)).fun for start in ([1.3, 3, 3], [1.3, 4, 6]))


print("published estimates: T of N | m of the row | least m kept | least m published | attempts saved against the row")
for t, n in [(3, 5), (5, 7), (5, 9), (6, 9), (7, 10)]:
    r, kept, public = row("ESTIMATES_65", t, n), least(t, n, False), least(t, n, True)
    print(f"{r.cell} | {with_estimates(r):.2f} | {kept:.2f} | {public:.2f} | {100 * (1 - attempts(r, public, t) / attempts(r, with_estimates(r), t)):.0f}%")
count = lambda n: n + math.comb(n, 2)
print("published estimates to store, single and pair:", ", ".join(f"{count(n)} at N = {n}" for n in (7, 9, 10)))

# The model, anchored at one row, predicts ln M of the others.
anchor = row("ESTIMATES_65", 6, 9)
length = lambda r: math.sqrt(2 * r.nom / r.Z)
off = [math.log(r.M) / length(r) / (math.log(anchor.M) / length(anchor)) - 1 for r in rows("ESTIMATES_65")]
print(f"the ratio of ln M to the mean length varies by {100 * min(off):.0f}% to {100 * max(off):+.0f}% over the seven rows")
r = row("ESTIMATES_65", 7, 10)
control("with no estimates the attempts explode", attempts(r, 11.75, 7) > 1000 * attempts(r, with_estimates(r), 7))
