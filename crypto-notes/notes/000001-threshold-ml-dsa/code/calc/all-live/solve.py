"""The solver that finds the accept tables of code/all-live. The proof uses nothing about how a table was found.

Run: python3 solve.py                 rebuilds the wide table of the crate's tests and the tables of all rows (about two minutes)
     python3 solve.py B CELLS H GAMMA SLOPE KAPPA CAP    prints a table, as 2^63 times each chance

With psi0 the exact tilt at the slope, and psi = psi0 (1 + rho) in each cell, it minimises half the chi-square
distance E rho^2 plus the sum over orders j = 3..30 of Rhat_j^2 / (2 KAPPA (H / GAMMA)^j), subject to the pass rate,
Rhat_1 = Rhat_2 = 0, 0 <= psi <= 1, rho <= CAP and a refused top tail. The method is Newton's on the dual, in integers
scaled by 2^200, down a ladder of slopes. SHIPPED lists the arguments of the shipped tables, and GAMMA is
1 - 2 * 1183^2 / V, rounded up to four places.
"""
import os
import re
import sys
from math import comb, factorial, log2

import numpy as np
from mpmath import erfc, exp, lu_solve, matrix, mp, mpf, pi, sqrt

from _rows import RESERVE, SRC, rows

mp.prec = 300
S = 200
fix = lambda x: int(x * 2**S)
# 32 SLOPE, KAPPA and CAP, in the order of the rows
SHIPPED = [(175, "1e-19", "0.02"), (188, "1e-17", "0.02"), (180, "1e-18", "0.02"), (162, "1e-20", "0.018"), (154, "1e-21", "0.018"),
           (212, "1e-16", "0.02"), (195, "1e-17", "0.02"), (184, "1e-18", "0.02"), (198, "3e-17", "0.02")]


def solve(B, cells, h, gamma, slope, kappa, cap, J):
    B, K = mpf(B), 20 * cells + 2
    e = [mpf(k) / cells - 10 for k in range(K - 1)]
    Phi = lambda x: erfc(-x / sqrt(2)) / 2
    F = [[mpf(0)] + [Phi(x) for x in e] + [mpf(1)]]
    he = [[mpf(1)] * len(e), e]
    for i in range(1, J):
        he.append([x * a - i * b for x, a, b in zip(e, he[i], he[i - 1])])
    F += [[mpf(0)] + [-exp(-x * x / 2) / sqrt(2 * pi) * a for x, a in zip(e, he[i])] + [mpf(0)] for i in range(J)]
    d = [[f[k + 1] - f[k] for k in range(K)] for f in F]
    T = [mpf(0)] + [Phi(x + B) for x in e] + [mpf(1)]
    w, tm = d[0], [T[k + 1] - T[k] for k in range(K)]
    c = [[comb(j, i) * B**(j - i) / sqrt(factorial(j)) for i in range(j + 1)] for j in range(J + 1)]
    mean = [[sum(c[j][i] * d[i][k] for i in range(j + 1)) / w[k] for k in range(K)] for j in range(J + 1)]
    H = np.array([[fix(x) for x in r] for r in mean], dtype=object)                      # the mean of h_j in cell k
    HT = np.array([[fix(x * t) for x, t in zip(r, tm)] for r in mean], dtype=object)     # times the cell's mass
    TM = np.array([fix(t) for t in tm], dtype=object)
    eps = [0 if j <= 2 else fix(mpf(kappa) * (h / mpf(gamma))**j) for j in range(J + 1)]
    al, at, goals = np.array([0] * (J + 1), dtype=object), None, [mpf(slope)] + [mpf(k) / 4 for k in range(4, 33) if k > 4 * slope]
    while goals:
        p = exp(-goals[-1] * B - B * B / 2)
        ps0 = [p * t / x for t, x in zip(tm, w)]
        hi = np.array([fix(min(1 / x - 1, mpf(cap))) for x in ps0[:-1]] + [-2**S], dtype=object)

        def at_point(a):
            raw = a.dot(H) >> S
            rho = np.minimum(hi, np.maximum(raw, -2**S))
            g = HT.dot(rho + 2**S) >> S
            g[0] -= 2**S
            dual = (TM.dot(rho * rho >> S) >> 1) - a.dot(g) - (np.array(eps, dtype=object).dot(a * a >> S) >> 1)
            return raw, rho, g + (eps * a >> S), dual
        a, state, done = al, at_point(al), False
        for _ in range(60):
            raw, rho, g, dual = state
            if max(abs(x) for x in g) < 2**(S - 90):
                done = True
                break
            free = [k for k in range(K) if -2**S < raw[k] < hi[k]]
            M = matrix((H[:, free].dot(HT[:, free].T) >> S).tolist()) + matrix(np.diag(eps).tolist())
            step = np.array([fix(x) for x in lu_solve(M, matrix([-x for x in g]))], dtype=object)
            shift = 0
            while (trial := at_point(a + (step >> shift)))[3] < dual and shift < 40:
                shift += 1
            a, state = a + (step >> shift), trial
        if done:
            al, at = a, goals.pop()
        else:
            assert at is not None and at - goals[-1] > 0.01, "no table"
            goals.append((at + goals[-1]) / 2)
    full = [k < K - 1 and raw[k] >= hi[k] and hi[k] < fix(mpf(cap)) for k in range(K)]
    return [2**63 if full[k] else int(ps0[k] * (rho[k] + 2**S) / 2**(S - 63)) for k in range(K)]


def near(name, want, got):
    print("%s: the chances differ from the shipped ones by less than 2^-40:" % name, max(abs(a - b) for a, b in zip(want, got)) < 2**23)


def rebuilt(row, s32, kappa, cap):
    gamma = "0.%04d" % -(-10**4 * (row["V"] - RESERVE) // row["V"])
    return solve("0.%04d" % row["b"], row["cells"], row["h"], gamma, mpf(s32) / 32, kappa, cap, 30)


if len(sys.argv) == 8:
    B, cells, h, gamma, slope, kappa, cap = sys.argv[1:]
    print(*("0x%016x," % v for v in solve(B, int(cells), int(h), gamma, mpf(slope), kappa, cap, 30)))
else:
    text = open(os.path.join(SRC, "..", "tests", "unit", "moments.rs")).read()
    wide = [int(x, 16) for x in re.findall(r"0x([0-9a-f]{16})", text)]
    near("wide table", wide, solve("0.5", 4, 5, 1, mpf("1.25"), 1, 2, 2))
    for row, shipped in zip(rows(), SHIPPED):
        near("%(kind)s %(t)d of %(n)d" % row, row["table"], rebuilt(row, *shipped))
    near("control, stock 7 of 10 at a slope higher by 1/32", row["table"], rebuilt(row, shipped[0] + 1, *shipped[1:]))
