"""Attempts under the bound with smaller losses for joint tests under masks, as lean/LowerBounds/Reject/Masked/Sharp/Statement.lean states it.

Run: python3 masked_sharing_sharp.py   (about a minute)
It serves the remark on 17 of 25 at the head of that file. Chains, pads, widths, hard pairs and the step to all sharings (Corollary 2 of
proofs/lower-bounds/masked-sharing.md) are those of masked_sharing.py and _masked_sharing.py. Only three terms change: the loss omega, the
factor on the error of the later levels, and the plain sum over coalitions. The figures are lower bounds in floating point, at the best point of a grid of
parameters and on 16 intervals of the first level, so finer grids give a little more. The pairs are hard by a heuristic, as there.
"""
import sys
from math import comb, exp, log, sqrt
from pathlib import Path

import numpy as np
from scipy.special import log_ndtr

import _masked_sharing as M

HARD = dict(np=np, exp=exp, log=log)  # the cells along the line of hard pairs
exec("HARD = " + Path(__file__).with_name("masked_sharing.py").read_text().split("\nHARD = ")[1].split("\nlow_any = ")[0], HARD)
theorem_1, tau, n, checks = M.attempts, M.tau, M.n, []
MU1, MU = .005, .02  # the pads of Corollary 2
ALPHA, EXPONENT = (4, 8, 12, 16, 24), (4, 6, 8, 11, 15, 21, 31)  # alpha' and s


def check(name, ok):
    checks.append(bool(ok))
    print("ok  " if ok else "FAIL", name, flush=True)


def plain(T, N, B):
    """The sum over the later levels of the sum of 1 + 1/mu_J over the coalitions up to that level."""
    many = np.array([comb(N - T, m - 1) for m in B[5]])  # coalitions that miss one set of signers
    each = many * np.where(B[5] == 1, 1 + 1 / MU1, 1 + 1 / (MU * many))
    return sum(each[:c].sum() for c in B[3][1:])


def sharp(T, F, b0, W, eps, inv, late, smax, S, cuts=np.arange(6.5, 8.4, 0.05)):
    """Sharp.LowerBound, with the arguments of attempts() in masked_sharing.py. With one level alone it is FirstLevel, as there."""
    if not late:
        return theorem_1(T, F, b0, W, eps, inv, late, smax, S, cuts)
    best, b2 = 0, T * T * F * b0 * b0
    l = b2 * tau * max(W) / n
    for K in cuts:
        x1 = exp(-log_ndtr(-K) / 2) * sqrt(2 * T * eps * inv)
        if x1 >= 0.9:
            continue
        both = {s: M.both(K, (s + 1) / (s - 1) * late) for s in EXPONENT if (s + 1) / (s - 1) * late < 1}
        for ap in ALPHA:
            def room(k):
                j = max(1, k / (1 - 1 / ap) / 2)
                if 2 * j * tau * max(W) >= n:
                    return 0
                g1, g2 = (sum(w * log(1 - 2 * j * tau * w * x / n) for w in W if w) for x in (smax, 1))
                return M.depth(K, k) * sqrt(b2) * exp(((1 - late) * g1 + late * g2) / 2)
            kappa = 1.0
            for _ in range(8):
                kappa = max(room(kappa), 1e-3)
            kappa *= 1 - 1e-6
            if kappa > room(kappa) or 2 * ap * l >= 1:
                continue
            omega = log(1 / sqrt(1 - ap * l) + 1 / sqrt(1 - 2 * ap * l) - 1) / ap
            for s, e in both.items():
                x2 = 2 * sqrt(eps * exp(kappa)) * exp((s - 1) * b2 / 4) * sqrt(e * S["plain"])
                if x1 + x2 < 1:
                    best = max(best, exp(kappa - omega) * (1 - x1) * (1 - x1 - x2))
    return best


def counts(form, T, row, b0, W, eps=2.0**-64, **kw):
    """Attempts for all sharings and for the best sharing."""
    lo, v0, ev, S = row
    M.attempts = form
    return (M.universal(T, lo, b0, W, eps, MU1, S, **kw), form(T, v0, b0, W, eps, (1 + MU1) * ev.max(), 1 - ev.sum() / T / v0, ev.max() / ev.sum(), S, **kw))


b0, W = M.shift(6.3, 1.41, 124000, 24500)
print("T of N | Theorem 1: any sharing, best sharing | smaller losses: the same | both at 0.86 b0. Error 2^-64, the pair (1.41, 6.3)")
got = {}
for T, N in ((3, 5), (7, 10), (13, 19), (17, 25)):
    B = M.build(T, N, 2 if T > 7 else 9)
    S = {sp: M.spread(T, N, B, MU1, MU, sp) for sp in (1.05, 1.1, 1.2)}
    S["plain"] = plain(T, N, B)
    v0, _, ev = M.value(M.best_sharing(T, N)[1], T, B, MU1, MU)
    row = M.least(T, N, B, MU1, MU)[0], v0, ev, S
    got[T] = [counts(form, T, row, x * b0, W) for x in (1, .86) for form in (theorem_1, sharp)]
    print(f"{T} of {N} |", " | ".join("%.2f %.2f" % x for x in got[T]), flush=True)
parts = []
counts(lambda *a: parts.append(sharp(*a)) or parts[-1], T, row, b0, W)
print(f"17 of 25, any sharing, smaller losses: the worst of 16 intervals of the first level {min(parts[:16]):.2f}, the first level alone past them {parts[16]:.2f}")
low = np.array([1e9, 1e9])
for r2, r1 in HARD["cells"]:
    b, w = M.shift(r1, r2, 124000, 24500)
    low = np.minimum(low, np.max([counts(sharp, T, row, b * x, w, cuts=HARD["few"]) for x in ((1,) if b < 1.1 * b0 else (1, .9, .8, .7))], axis=0))
print(f"17 of 25 over all hard pairs, {len(HARD['cells'])} cells, each at its lower corner, smaller losses: any sharing {low[0]:.2f}, best sharing {low[1]:.2f}")
thirty = lambda x: x >= 30
check("30 attempts or more for all sharings, at the pair and over all hard pairs", thirty(got[17][1][0]) and thirty(low[0]))
check("no count is under that of Theorem 1", all(min(np.subtract(g[i + 1], g[i])) >= 0 for g in got.values() for i in (0, 2)))
stored = Path(__file__).with_name("masked_sharing.out").read_text()
check("Theorem 1 returns the stored counts at 17 of 25", all(f"17 of 25: {x} sharing: {y:.3g}\n" in stored for x, y in zip(("any", "best"), got[17][0])))
weak, crowd = counts(sharp, T, row, b0, W, 2.0**-52)[0], counts(sharp, T, (*row[:3], {"plain": 100 * S["plain"]}), b0, W)[0]
print(f"controls: Theorem 1 {got[17][0][0]:.2f}; error 2^-52 {weak:.2f}; a hundred times the sum over coalitions {crowd:.2f}")
check("control: none of these reaches 30", not any(map(thirty, (got[17][0][0], weak, crowd))))
print(f"{sum(checks)} of {len(checks)} checks hold")
sys.exit(0 if all(checks) else 1)
