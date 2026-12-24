"""Epochs on narrower parts, one more absent party on old copies, and new seeds for the groups of a leaver (proofs/lower-bounds/epochs.md, section 4 and lines 1 and 3 of Table 3).

Run: python3 renewal_roads.py   (about three minutes on four cores)
The model, the units and the keys are those of renewal_bound.py: real Gaussian copies, and variances in units of the part that must stay hidden. A precision over 1 passes the budget.
Seeds, roots and windows are those of proofs/glaze-group-keys.md, section 2. Small keys that _group_keys.py does not list take the plain weights there, at the variances that make a rest least.
In part 3 stores hold seeds, and the name of the run and the salt stay, so a copy changes exactly when a seed under its root does.
"""
import sys
from itertools import combinations
from math import gcd, sqrt
from multiprocessing import Pool

import numpy as np
from scipy.linalg import solve_triangular
from scipy.linalg.lapack import dpstrf
from scipy.optimize import brentq

from _glaze_groups import ROWS
from _group_keys import KEYS, Key, windows
from renewal_bound import G, least, leavers, pi, table, wider

INF = float("inf")
key = lambda c: KEYS.get(c) or Key(*c, 1)
cover = lambda k: ((k.m + 1) // gcd(k.m + 1, k.h), k.h // gcd(k.m + 1, k.h))  # the windows of a set of m + 1, and those that hold a given member


def longer(k, w):
    """One more absent party, on old copies that were drawn at w times their variance: the variance of a new copy for a set of m + 1 and of an old party's rest, if T - 2 old parties are read."""
    room, (omega, kappa) = 1 - pi(k, k.t - 2) / w, cover(k)
    return omega / room, w * wider(k) + omega / (room * kappa * (k.m + 1) ** 2)
def place(k):
    """A new place: the widening w at which the rest of the new party, one copy of its own for each set of m absent parties, is as long as the others."""
    own = lambda w: 1 / (1 - pi(k, k.t - 1) / w)
    w = brentq(lambda w: longer(k, w)[1] - own(w), 1, 3)
    return w, own(w)
def whole_place(k, own=True):
    """The same on all copies: the largest precision over the coalitions of T - 1 among N + 1, and the longest rest."""
    (w, v), n, m, kappa = place(k), k.n, k.m, cover(k)[1]
    wt, new, top, fix = {p: float(x) for p, x in k.weights(k.t).items()}, [], 0, longer(k, w)[0]
    var = lambda c: v if c[1] == (n,) else fix if len(c[0]) > m else w * float(k.alpha[len(c[0])])
    for S in combinations(range(n), k.t - 1):
        out, row = tuple(sorted(set(range(n)) - set(S))), {}
        for i in S:
            Z = tuple(sorted(out + (i,)))
            rest = {**k.rest(i, S, wt), **{(Z, H): 1 / ((m + 1) * kappa) for H in windows(Z, k.h) if i in H}}
            top = max(top, sum(x * x * var(c) for c, x in rest.items()))
            for c, x in rest.items(): row[c] = row.get(c, 0) + x
        new.append({**row, **({(out + (n,), (n,)): 1} if own else {})})
    return max(least(table(k) + new, var, lambda c: bool(set(c[1]) & set(J))) for J in combinations(range(n + 1), k.t - 1)), top


def precision(K):
    """1^T K^+ 1 for the covariance K of the unknown parts of the views, or infinity if the views fix the key."""
    d = np.sqrt(np.diag(K))
    if d.min() == 0: return INF
    K = K / np.outer(d, d)
    U, p, r, _ = dpstrf(K.copy(), tol=1e-11)
    p, U = p[:r] - 1, np.triu(U[:r, :r])
    y = solve_triangular(U, solve_triangular(U, 1 / d[p], trans="T"))
    return float(y @ (1 / d[p])) if abs((K[:, p] @ y) * d - 1).max() < 1e-5 else INF
class Road:
    """All copies of a key, each with the seeds that its root hashes."""
    def __init__(s, c):
        s.k = k = key(c); rows = table(k); names = sorted({x for row in rows for x in row})
        s.B = np.array([[row.get(x, 0) for x in names] for row in rows]) * np.sqrt([float(k.alpha[len(Z)]) for Z, H in names])
        bits = lambda x: sum(1 << i for i in x)
        H = np.array([bits(H) for Z, H in names]); seeds = np.array([bits(x) for z in (1, k.h) for x in combinations(range(k.n), z)]); groups = np.unique(H)
        one = np.bitwise_count
        s.seeds = {"roots": (seeds, (H[:, None] & seeds == H[:, None]) & ((one(H) == 1)[:, None] == (one(seeds) == 1))), "groups": (groups, H[:, None] == groups)}
    def view(s, stay, leave, mode, forms=True):
        """The parties in stay are read for all time. Each party in leave is read as it leaves, and each seed that it holds is renewed. The epoch after the last leaver counts.
        A root hashes the seeds of all sets of h that hold its group, or in the mode groups a seed of the group itself. With forms off the reader forms a root only in the epoch of a read."""
        if mode == "kept": stay, leave, mode = stay + leave, [], "groups"
        seeds, has = s.seeds[mode]; held = lambda x: seeds & sum(1 << i for i in x) > 0
        age = np.cumsum([0 * seeds] + [held([y]) for y in leave], 0); E = range(len(age))
        read = [held(stay) | np.any([held([y]) & (age[e] == age[x]) for x, y in enumerate(leave) if forms or x == e] + [0 * seeds > 0], 0) for e in E]
        same = [[~(has & (age[e] != age[x])).any(1) for x in E] for e in E]
        open_ = [(has & ~read[e]).any(1) for e in E]
        open_ = [np.all([open_[x] | ~same[e][x] for x in E], 0) for e in E]
        return precision(np.block([[s.B[:, u] @ s.B[:, u].T for x in E for u in [open_[e] & same[e][x]]] for e in E]))
def plain(c, stay, leave):
    """The mode roots again, on sets and by least() of renewal_bound.py. A copy is named with the ages of the seeds under its root."""
    k = key(c); under = lambda H: [H] if len(H) == 1 else [K for K in combinations(range(k.n), k.h) if set(H) <= set(K)]
    age = lambda K, e: len(set(K) & set(leave[:e]))
    read = lambda K, a: bool(set(K) & set(stay)) or a < age(K, len(leave))
    views = [{(Z, H, tuple(age(K, e) for K in under(H))): x for (Z, H), x in row.items()} for e in range(len(leave) + 1) for row in table(k)]
    return least(views, lambda y: float(k.alpha[len(y[0])]), lambda y: all(read(K, a) for K, a in zip(under(y[1]), y[2])))
def roads(job):
    """For each number f of lasting readers and L of leavers: the precision on kept seeds and on the roots."""
    c, seed = job; r, order = Road(c), [int(x) for x in (np.random.default_rng(seed).permutation(c[1]) if seed else range(c[1]))]
    return {(f, L): [r.view(order[:f], order[f:f + L], mode) for mode in ("kept", "roots")] for f in range(c[0]) for L in range(1, c[0] - f + 1)}


if __name__ == "__main__":
    checks = []
    def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
    row = next(r for r in ROWS if r.no == 143)
    b = lambda r1, r2: sqrt(row.fmt.tau * 256 * (row.fmt.l * (r1 / row.dev1) ** 2 + (row.fmt.k - 1) * (r2 / row.dev2) ** 2 + (r2 / row.dev0) ** 2))
    unit = lambda x: [2 / (row.t ** 2 * G(row.t, row.n, r) * x * x) for r in (16, 8)]
    print("1. epochs for each unit of ln(1/p) at 16 and 8 reads, on the deviations of row 143:", "; ".join("parts of widths %s, b = %.5f: %.1f, %.0f" % (x, b(*x), *unit(b(*x))) for x in ((row.rho[0] / 1000, row.rho[1] / 1000), (.6, .42))))
    check("control: the widths of the row return the 85.9 and 2016.5 of renewal_bound.py", np.allclose(unit(b(.7, .45)), (85.9, 2016.5), atol=.05))

    k = KEYS[17, 25, 5]; w = place(k)[0]
    v5, f26 = k.variance(17), Key(17, 26, 5).variance(17); even = pi(k, 16) + f26 / v5
    print("2. one more absent party at 17 of 25 on fives, rests of %.3f before. A lower T, on the printed variances: %.2f, against %.2f for a renewal" % (v5, longer(k, 1)[1], Key(16, 25, 5).variance(16) / (1 - pi(k, 15))))
    print("   a new place, by the factor on the variances of the old copies: rests before; the longest rest after on old copies, with 16 reads over the life of the seeds; after a renewal, with 16 in each committee")
    for x in (1, w, even): print("   %.3f: %.2f; %.2f; %.2f" % (x, x * v5, max(longer(k, x)[1], 1 / (1 - pi(k, 16) / x)), f26 / (1 - pi(k, 16) / x)))
    good = True
    for c in ((4, 7, 2), (5, 8, 3)):
        k = key(c); (x, top), y = whole_place(k), whole_place(k, False)[0]
        good &= x < 1 + 1e-9 and abs(top / place(k)[1] - 1) < 1e-9 and y > 20
        print("   a new place beside %d of %d, h = %d, on all copies: precision %.3f, longest rest %.3f, by the formula %.3f | with no copy for the new party: %s" % (*c, x, top, place(k)[1], "over 20" if y > 20 else "%.1f" % y))
    check("a new place keeps the budget at the variance of the formula, and the control passes it", good)

    CASES = [(T, N, h) for T in (5, 6, 7) for N in (8, 9, 10, 11) for h in range(3, min(5, N - T + 1) + 1)]
    with Pool(4) as pool: got = dict(zip(jobs := [(c, s) for c in CASES[::-1] for s in (0, 1)], pool.map(roads, jobs, 1)))
    print("3. leavers on the roots of the key. T of N, h: precision on kept seeds; on the roots, at T - 1 reads in all with 1, 2, .. leavers | the least ratio under T reads, on two placements of the parties")
    for c in CASES:
        x, low = got[c, 0], min(v[1] / v[0] for s in (0, 1) for (f, L), v in got[c, s].items() if f + L < c[0])
        print("   %d of %d, h = %d: %.3f; %s | %.3f" % (*c, x[c[0] - 2, 1][0], ", ".join("%.2f" % x[c[0] - 1 - L, L][1] for L in range(1, c[0])), low))
    check("under T reads the roots give more than kept seeds after each number of leavers", all(INF > v[1] > 1.01 * v[0] for (c, s), x in got.items() for (f, L), v in x.items() if f + L < c[0]))
    check("T reads in all show the key on both", all(v == [INF, INF] for (c, s), x in got.items() for (f, L), v in x.items() if f + L == c[0]))
    r, k = Road((7, 10, 3)), KEYS[7, 10, 3]
    check("control: kept seeds return leavers() of renewal_bound.py at 7 of 10 on triples, and seeds for each group give no more in the epoch after the last leaver",
          all(abs(r.view([*range(f)], [*range(f, f + L)], mode) - leavers(k, f, L, "kept")) < 1e-6 for f, L in ((5, 1), (3, 2), (3, 3), (1, 4)) for mode in ("kept", "groups")))
    check("control: a second build of the roots, by least squares on the views, returns the same precisions", all(abs(plain(c, [*range(f)], [*range(f, f + L)]) / got[c, 0][f, L][1] - 1) < 1e-6 for c in ((5, 8, 3), (5, 8, 4), (5, 9, 5), (6, 9, 4)) for f, L in ((3, 1), (1, 3), (0, 4))))
    r = Road((7, 10, 2)); check("control: on pairs no root hashes a further seed, and nothing is gained", all(abs(r.view([*range(f)], [*range(f, 6)], "roots") - r.view([*range(f)], [*range(f, 6)], "kept")) < 1e-6 for f in (1, 3, 5)))
    r = Road((5, 9, 5)); x = r.view([0], [1, 2, 3, 4], "roots", False)
    check("control: a reader that forms no old root does not see the key after T reads at 5 of 9 on fives (precision %.2f)" % x, x < INF)
    print("%d of %d checks hold" % (sum(checks), len(checks)))
    sys.exit(0 if all(checks) else 1)
