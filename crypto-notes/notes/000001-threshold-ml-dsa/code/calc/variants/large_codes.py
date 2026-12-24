"""Tests and counts of the codes for large f (proofs/large-lines.md).

Run:  python3 large_codes.py              (five to fifteen minutes on two cores)
"""
import random
import subprocess
import sys
import tempfile
from itertools import combinations
from pathlib import Path

import numpy as np

from _large_codes import CODES, Q, best_core, core, shape

HERE, P, bad = Path(__file__).resolve().parent, 1021, []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def matrix(M, R, E, again=None):
    g = np.eye(1, M, dtype=np.int64)[0]
    for e in E: g = g + np.roll(g, e)
    col = lambda r: np.array([[g[(i - j - r) % M] for j in range(M)] for i in range(M)])
    return [np.eye(M, dtype=np.int64) + (0 if again is None else col(again))] + [col(r) for r in R]


def rank(A, m):
    A, r = A.copy() % m, 0
    for c in range(A.shape[1]):
        at = next((i for i in range(r, len(A)) if A[i, c]), None)
        if at is None: continue
        A[[r, at]] = A[[at, r]]; A[r] = A[r] * pow(int(A[r, c]), -1, m) % m
        A[r + 1:] = (A[r + 1:] - np.outer(A[r + 1:, c], A[r])) % m; r += 1
        if r == len(A): break
    return r


def full(blocks, f, m):      # blocks[j]: the columns of dealer j
    k = len(blocks[0])
    return all(rank(np.hstack([b for j, b in enumerate(blocks) if j not in C]), m) == k for C in combinations(range(len(blocks)), f))


def lifts(code, places, n, rng):
    """Least and largest lift of one line on a core. We let it read a tree of free numbers, the widest case, and cheaters pick at each node the pairs with the extreme gap."""
    M, R, E = code
    out = []
    for sign in (-1, 1):
        def enter(b, k=n):
            B = rng.integers(0, 2**23, k); xi = (B - (B >> 10)) % Q; a = -xi % 16
            return Q * a + xi, (a << b) + (B >> 23 - b)
        def best(X, I, b):      # keep the twentieth with the extreme gap, and shuffle
            keep = rng.choice(np.argsort(sign * (I * (Q / 2**b) - X))[:n // 20], n); return X[keep], I[keep]
        ins = [best(*enter(places[0]), places[0]) for _ in R]
        X, I, at = sum(x for x, _ in ins), sum(i for _, i in ins), places[0]
        for b in places[len(R) > 1:]: X, I = best(X, I >> at - b, b); t = rng.permutation(n); X, I, at = X + X[t], I + I[t], b
        X, I = best(X, I, at); x1, i1 = best(*enter(at), at)
        X, I = X + x1, I + i1; frac = (2**at - 1) * (sign > 0); move = (frac - I) % 2**at      # x1 moves the index to the end of its arc
        lift = X + move * (Q / 2**at) - Q * (I + move >> at)
        out.append(int(lift.max() - Q if sign > 0 else lift.min()))
    return out


ORDER = {64: (27, 40), 97: (88, 46), 48: (1, 42)}      # the unit u and the number L of dealers whose columns are kept
with tempfile.TemporaryDirectory() as d:
    subprocess.run(["cc", "-O3", "-march=native", "-ffp-contract=off", "-fno-math-errno", "-fno-trapping-math", "-o", d + "/ld", str(HERE / "_lines_distance.c"), "-lm"], check=True)
    def run(M, f, ms, R, E, more=(), u=None):
        jobs = [subprocess.Popen([d + "/ld"] + [str(x) for x in (M, f, m, *(u or ORDER.get(M, (1, M))), len(R), *R, len(E), *E, *more)], stdout=subprocess.PIPE, text=True) for m in ms]
        return [j.communicate()[0].strip().split("\n")[-1] for j in jobs]
    none = lambda out: all(x.startswith("none") for x in out)
    print("1. The search against ranks on all sets")
    rng, agree, good = random.Random(1), 0, 0
    for i in range(60):
        M, f = ((11, 4), (10, 3), (12, 4))[i % 3]
        R, E, m = rng.sample(range(M), rng.choice([1, 2])), rng.sample(range(1, M), 2), rng.choice([Q, P, 47, 7])
        parts = matrix(M, R, E); truth = full([np.stack([x[:, j] for x in parts], 1) for j in range(M)], f, m)
        agree += truth == none(run(M, f, [m], R, E)) == none(run(M, f, [m], R, E, u=(7, 6))); good += truth
    check(f"on 60 codes among 10 to 12 dealers, {good} of them good, it agrees with the ranks in two orders", agree == 60 and 0 < good < 60)
    print("2. All sets, modulo q and p")
    for (N, f), (M, R, E) in CODES.items():
        out = run(M, f, (Q, P), R, E); check(f"({N}, {f}) on {M} dealers: {out[0]}; {out[1]}", none(out))
    check("11 corrupt among 25 with x1 also in the inner sum: X^22 x1 + X^7 x2, exponents 1, 8, 3", none(run(25, 11, (Q, P), (7,), (1, 8, 3), (22,))))
    print("3. Controls")
    check("the code for 12 among 25 fails at 13, and that for 16 among 48 at 17", not any(none(run(CODES[k][0], k[1] + 1, [Q], *CODES[k][1:])) for k in ((25, 12), (50, 16))))
    check("with one exponent less the code among 48 fails", not none(run(48, 16, [Q], CODES[50, 16][1], CODES[50, 16][2][:4])))
print("4. Products")
four, nine = [np.array([[1], [0]]), np.array([[0], [1]]), np.array([[1], [1]]), np.array([[1], [-1]])], matrix(5, (1,), (1,))
five = [np.stack([x[:, j] for x in nine], 1) for j in range(5)]
both = [np.kron(a, b) for a in four for b in five]
check("four dealers bear 2, five bear 2, and their product bears 8 on 2,000 sets and on all blocks of 3 x 3 less one",
      full(four, 2, Q) and full(five, 2, Q) and all(rank(np.hstack([b for j, b in enumerate(both) if j not in C]), Q) == 10 for C in [rng.sample(range(20), 8) for _ in range(2000)]
      + [set(5 * i + j for i in I for j in J) - {5 * I[0] + J[0]} for I in combinations(range(4), 3) for J in combinations(range(5), 3)]))
check("control: some block of 3 x 3 breaks it", any(rank(np.hstack([b for j, b in enumerate(both) if j // 5 not in I or j % 5 not in J]), Q) < 10 for I in combinations(range(4), 3) for J in combinations(range(5), 3)))
print("5. Cores: kept bits and points lost (with the 16 of J), with one width and with digits dropped between adders")
for key, c in CODES.items():
    flat, gr, s = best_core(c, extra=40, graded=False), best_core(c, extra=40), shape(c)
    lo, hi = lifts(c, gr["places"], 60000, np.random.default_rng(3)); up = gr["cut"] - s["weight"]
    check("%s: %d numbers, %d additions, weight %d | b = %d: %.0f, %.0f | %s: %.0f, %.0f | lifts from %d to q + %d" % (key, s["numbers"], s["additions"], s["weight"], flat["last"], flat["kept"], flat["cut"] + 16, gr["places"], gr["kept"], gr["cut"] + 16, lo, hi), -s["weight"] <= lo and hi < up)
c = CODES[100, 33]; gr = best_core(c, extra=40)
check("control: lifts pass the range of the first width alone", lifts(c, gr["places"], 60000, np.random.default_rng(3))[1] >= core(c, gr["places"][0])["cut"] - shape(c)["weight"])
sys.exit(1 if bad else 0)
