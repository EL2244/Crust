"""Matched tables for m = 20, 18, 16, 14 and 12 moments in proofs/moment-matching.md, sections 3 and 4.

Run: python3 moment_matching_rows.py

The script takes the solver of moment_matching.py and the bound (3) of moment_matching_bounds.py from those files,
unchanged. At B = 0.0175 and alpha = 128 it solves the table for m moments at a slope, in steps of 0.125, and prints
the upper value of (3) and its leading term for h honest signers. The text fixes h for four rows: 5, 6 and 17 in section 3,
and f + 1 = 11 for m = 14 in section 4. For m = 16 the script takes the least h at which the lowest table meets the budget. Then it prints how far the largest root x_j of He_j,
j = m/2 + 1, lies under each slope that meets the budget of 2^-59, and both values of (3) as corruptions beyond f lower h
in committees of 13, 16, 31 and 50, at the same B. Controls: the row m = 18, h = 6 returns the figures
of the stored table, and 0.125 below each slope the bound misses the budget or no table exists. For the second case a
linear program finds weights a_0 .. a_m, and 60 digits confirm that even the best choice of W under its caps leaves
the sum of a_j R_hat_j below a_0, the value that matched moments would give it. At a slope with a table no such weights exist.
"""
import ast
from math import ceil, floor, log, log1p, log2

import mpmath  # the two scripts import mpmath, numpy and scipy
import numpy as np
import scipy
from numpy.polynomial.hermite_e import hermeroots
from scipy.optimize import linprog


def parts(name, last):
    """The statements of a script up to its function 'last', less those that print or search for a root."""
    body = ast.parse(open(name).read()).body
    end = next(i for i, n in enumerate(body) if isinstance(n, ast.FunctionDef) and n.name == last)
    return [n for n in body[:end + 1] if "print(" not in ast.unparse(n) and "findroot(" not in ast.unparse(n)]


def run(nodes, names):
    exec(compile(ast.Module(nodes, []), "parts", "exec"), names)
    return names


solver = run(parts("moment_matching.py", "solve"), {})
solve, mom, target, B, K = (solver[x] for x in ("solve", "mom", "target", "B", "K"))
bound = parts("moment_matching_bounds.py", "whole")
at = next(i for i, n in enumerate(bound) if ast.unparse(n).startswith("W = "))   # the solved table goes in here


def room(kappa, m):
    """The largest sum of a_j R_hat_j over all tables under the caps, less a_0, at the weights in [-1, 1] that make it least."""
    p = mpmath.exp(-kappa * B - B * B / 2)
    full = [[min(1, p * target[k] / mom[0][k] * mpmath.mpf("1.02")) * mom[j][k] / p for j in range(m + 1)] for k in range(K)]
    rows = np.array([[float(x) for x in cell] for cell in full])
    size = np.abs(rows).max(axis=1)
    found = linprog(1e6 * np.concatenate([-np.eye(m + 1)[0], size]), A_ub=np.hstack([rows / size[:, None], -np.eye(K)]), b_ub=np.zeros(K),
                    bounds=[(-1, 1)] * (m + 1) + [(0, None)] * K)
    a = [mpmath.mpf(x) for x in found.x[:m + 1]]
    return float(sum(max(0, mpmath.fdot(a, cell)) for cell in full) - a[0])


FEWER = {20: (5, 4), 18: (6, 5), 14: (11, 10, 9, 8), 12: (17, 16, 15, 14, 13, 12)}   # f + 1 and fewer honest signers, in committees of 13, 16, 31 and 50
gaps, fewer = [], {}
for m, h, slopes in ((18, 6, (5.125,)), (20, 5, (5.5, 5.375)), (12, 17, (4.375, 4.25)), (16, 9, (4.75,)), (14, 11, (4.625, 4.5))):
    al, kappa = [mpmath.mpf(0)] * (m + 1), 8.5
    while kappa >= slopes[-1]:
        al, table = solve(mpmath.mpf(kappa), m, al)
        if kappa in slopes:
            names = run(bound[:at], {})
            names["W"] = np.array([float(x) for x in table])
            whole = run(bound[at + 1:], names)["whole"]
            _, up, lead, _ = whole(h)
            print("m = %d, h = %d, slope %.3f: log2 of (3), upper value %.2f, leading term %.1f" % (m, h, kappa, log2(up), log2(lead)))
            assert (log2(up) <= -59) == (kappa == slopes[0])
            if kappa == slopes[0] and m in FEWER:
                fewer[m] = (kappa, [(k, *whole(k)[:2]) for k in FEWER[m]])
            if m == 16:
                low = whole(h - 1)[0]
                print("m = %d, h = %d, slope %.3f: log2 of (3), lower value %.2f" % (m, h - 1, kappa, log2(low)))
                assert log2(low) > -59
        kappa -= 0.25 if kappa > 6.6 else 0.125
    if len(slopes) == 1:
        below, here = room(slopes[0] - 0.125, m), room(slopes[0], m)
        print("m = %d, slope %.3f: no table, since the best W leaves the sum %.1e short; at %.3f the least gap is %.0f" % (m, slopes[0] - 0.125, -below, slopes[0], abs(here)))
        assert below < 0 <= here
    gaps.append((m, slopes[0] - max(hermeroots([0] * (m // 2 + 1) + [1]))))
print("slope less x_j: " + ", ".join("%.4f at m = %d" % (gap, m) for m, gap in sorted(gaps, reverse=True)))
print("fewer honest signers | h: log2 of (3), lower value rounded down to upper value rounded up; bits lost over 2^64 sums at these values")
lost = lambda x: 2.0**64 * log1p(x) / (128 * log(2))   # Lemma 1 at alpha = 128
for m, (kappa, rows) in sorted(fewer.items(), reverse=True):
    print("m = %d, slope %.3f | " % (m, kappa) + " | ".join("%d: %.1f to %.1f; %.1f to %.1f" % (
        k, floor(10 * log2(low)) / 10, ceil(10 * log2(up)) / 10, floor(10 * lost(low)) / 10, ceil(10 * lost(up)) / 10) for k, low, up in rows))
