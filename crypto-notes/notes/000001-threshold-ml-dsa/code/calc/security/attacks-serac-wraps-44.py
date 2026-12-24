"""Serac on ML-DSA-44 (proofs/other-sets-serac.md, section 2): wraps that cheaters read, and the openings after which they give s2.

Run:  python3 attacks-serac-wraps-44.py   (under a minute)

The rounding runs gate by gate on values, as in variants/sets_serac_top.py, among 17 dealers with f = 8. Shares and pads are left out.
On the matrix with no rank modulo 11 seven cheaters read the wraps. With two places of a group of four on one line the coordinator alone does.
Each opening has a new challenge. Only places whose opened value lies near the cut tell anything, so the script draws their number and
gives one dealer the string that puts the place there.
"""
import importlib
import sys
from pathlib import Path

import numpy as np
import scipy  # noqa: F401 (the modules of ../variants need it)

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "variants"))
CO, gates = map(importlib.import_module, ("_cores", "_sets_serac_round"))
Q, Rounding = gates.Q, gates.Rounding

rng, good, BAND, f = np.random.default_rng(44), [], 900, 8
s2, gap = rng.integers(-2, 3, 256), (Q - 1) // (44 << 7)
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(bool(ok))
def matrix(lines): return Rounding(next(m for m in CO.MATRICES if (m["f"], m["k"], m["dealers"]) == (f, lines, 17)), 18, 7, 5, 6, (3, 2))
def rows(n):
    """Rows of the product with n challenges of 39 signs."""
    c = np.zeros((n, 256)); np.put_along_axis(c, np.argpartition(rng.random((n, 256)), 39)[:, :39], 1. - 2 * rng.integers(0, 2, (n, 39)), 1); return c
def strings(R, l, want, J):
    B = rng.integers(0, 2**23, (17, len(J))); p = int(np.flatnonzero(abs(R.E[l]) == 1)[0]); B[p] = 0
    xi = R.E[l, p] * (want - R.E[l] @ (B - (B >> 10)) - 44 * gap * J) % Q; B[p] = np.minimum(xi + xi // 1023, 2**23 - 1); return B, B - (B >> 10)
cells = lambda n: rng.integers(0, 44 << 5, n) << 2
top = lambda R, line, J, picks: R.attempt(line, J, list(rng.integers(0, 4, (f + 1, len(J)))), picks)[1]
opened = lambda R, l, xi, J: (R.E[l] @ xi + 44 * gap * J - 44 * (rows(len(J)) @ s2).astype(np.int64)) % Q


def through_matrix(R, l, psi, want):
    """The first dither rides on the core. The cheaters are the dealers under the sum of lines with the fewest entries modulo 11."""
    k = len(R.E); x = np.indices((11,) * k).reshape(k, -1).T[1:]; x = x[x[:, l] > 0]; v = x[(x @ R.E % 11 != 0).sum(1).argmin()]; bad = np.flatnonzero(v @ R.E % 11)[:f]
    J = [cells(len(psi)) for _ in range(k)]; B, xi = strings(R, l, want, J[l]); pick = rng.integers(0, 11, xi.shape); seen = (v @ R.E)[bad] @ (pick + xi)[bad]
    for i, line in enumerate(R.core(list(B), list(-xi % 4), list(pick))): seen = seen - v[i] * (top(R, line, J[i], []) + (psi if i == l else opened(R, i, xi, J[i])))
    return seen * pow(int(v[l]), -1, 11) % 11
def two_places(R, l, psi, want, other):
    """Two places read the picks of one group, on the lines l and other."""
    n = len(psi); J, K = cells(n), cells(n); (B, xi), (C, eta) = strings(R, l, want, J), strings(R, other, rng.integers(0, Q, n), K); via = R.through(list(rng.integers(0, 11, (17, n))), 2)
    a, b = (R.core(list(x), list(-y % 4), list(-y % 11))[i] for x, y, i in ((B, xi, l), (C, eta, other)))
    return (top(R, b, K, via[other]) + opened(R, other, eta, K) - top(R, a, J, via[l]) - psi) % 11


def recover(R, read, openings, share=1):
    """Logistic regression of the side of the cut on the row of the challenge, the opened value and the line. It gives the right coefficients."""
    n, k = round(openings * share * 256 * 2 * BAND / Q), len(R.E); A, psi, line, wrap = rows(n), rng.integers(-BAND, BAND, n), rng.integers(0, k, n), np.zeros(n, int)
    for l in range(k): at = line == l; wrap[at] = read(R, l, psi[at] % Q, (psi[at] + 44 * (A[at] @ s2).astype(np.int64)) % Q)
    y, X, w = 1. * (wrap == np.where(psi < 0, 10, 0)), np.c_[A * 44 / 150, psi / 150, np.eye(k)[line]], np.zeros(257 + k)
    for _ in range(12): p = 1 / (1 + np.exp(-X @ w)); w += np.linalg.solve((X * (p * (1 - p))[:, None]).T @ X + 1e-3 * np.eye(len(w)), X.T @ (y - p))
    return int((np.clip(np.rint(w[:256] / w[256]), -2, 2) == s2).sum())


weak, safe = matrix(5), matrix(4)
for text, R, read, share in (("five lines on 17 dealers, with no rank modulo 11", weak, through_matrix, 1), ("two places of each group on one line, so half of all places", safe, lambda R, l, *x: two_places(R, l, *x, l), .5)):
    got = [recover(R, read, 2**e, share) for e in (16, 17, 18, 19)]
    check("%s: %d, %d, %d and %d of 256 coefficients from 2^16, 2^17, 2^18 and 2^19 openings" % (text, *got), got[0] < got[2] and got[2] > 245 and got[3] == 256)
got = [recover(safe, read, 2**19) for read in (through_matrix, lambda R, l, *x: two_places(R, l, *x, (l + 1) % 4))]
check("controls from 2^19 openings: four lines with rank modulo 11 give %d of 256, and two places on two lines %d" % tuple(got), max(got) < 90)
print("all checks hold:", all(good))
sys.exit(0 if all(good) else 1)
