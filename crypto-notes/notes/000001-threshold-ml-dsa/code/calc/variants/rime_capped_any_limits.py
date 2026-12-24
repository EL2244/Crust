"""What two breaches outside the model of proofs/rime-capped-any.md show of the hidden piece, beside T - 1 corrupt parties.

Run: python3 rime_capped_any_limits.py
For one coefficient the unknowns are the hidden piece and the noises of its holders' groups, and no estimate is handed over. A release is a noisy look at a linear form in
them, with precision 49 over the variance of its nonces. The corrupt parties spread each holder's counts over sets of up to three holders so that the piece is left narrowest.
Rows are read from rime_capped_any.out. On stock pieces the widths are those of the best linear estimate.
"""
import sys
from itertools import combinations
from pathlib import Path

import numpy as np
from scipy.optimize import minimize

from rime_capped_any import sharing
from rime_capped_any_toy import weights

USE = .8      # a low value for the share of attempts that are live and admitted


def rows():
    for line in (Path(__file__).resolve().parent/"rime_capped_any.out").read_text().splitlines():
        f = line.split(" | ")
        if len(f) == 21 and f[1][0].isdigit():
            n = lambda k: [float(x) for x in f[k].split(", ")]
            T, N = map(int, f[0].replace("stock, ", "").split(",")[0].split(" of "))
            yield f[0], T, N, n(1), n(2)[3], n(3), n(4), n(5), n(6)[0], n(8)


def widths(row, breach):
    name, T, N, (s1, sa, sb), m, sigma, ups, _, M, (lq, lqa) = row; g = N - T + 1
    gam, v, a = (1, {}, {}) if "stock" in name else (*sharing(T, N)[1:], {k: x/2**16 for k, x in weights(T, N).items()})
    G = [c for k in v for c in combinations(range(g), k)]; e = np.eye(1 + len(G))[0]; sets = [S for h in range(1, min(T, g, 3) + 1) for S in combinations(range(g), h)]
    def rest(i, S):
        r = e/len(S)
        for n, c in enumerate(G):
            if i in c: w = a[len(c), len(set(c) & set(S)) - 1]; r = r - w*e; r[1 + n] -= w
        return r
    out = []
    for s, u, iv in zip(sigma, ups, (1/s1**2, ((256 - m)/sa**2 + m/sb**2)/256)):
        tau = 49*iv*2**lq*s*s; sq = lambda x: np.outer(x, x)
        if breach == "store":      # holder 0 alone, on noises that are new at each load and so average out
            out.append(s*(1/gam + tau*min(1, USE*2**(lqa - lq)/M)*(1 - (1 - u)*rest(0, (0,))[0])**2)**-.5); continue
        look = [sq(e - (1 - u)*rest(0, S)) + sq((1 - u)*rest(1, S)) if breach == "pair" and S == (0, 1) else sq(e - (1 - u)*sum(rest(i, S) for i in S))/len(S) for S in sets]
        look, prior = tau*np.array(look), np.diag([1/gam] + [1/v[len(c)] for c in G]); inn = np.array([[i in S for S in sets] for i in range(g)], float); tries = inn*[M**len(S)/USE for S in sets]
        def var(x): y = np.linalg.solve(prior + np.tensordot(x, look, 1), e); return y[0], -look @ y @ y
        start = np.array([1/g if len(S) == 1 else 0 for S in sets]) + .1/len(sets)
        r = minimize(var, start, jac=True, bounds=[(0, 1)]*len(sets), method="SLSQP", options=dict(maxiter=1000, ftol=1e-15),
                     constraints=[dict(type="ineq", fun=lambda x: 1 - inn @ x, jac=lambda x: -inn), dict(type="ineq", fun=lambda x: 2**(lqa - lq) - tries @ x, jac=lambda x: -tries)])
        out.append(s*r.fun**.5)
    return out


if __name__ == "__main__":
    ok, got = [], []
    def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
    print("T of N, cap | widths in the theorem | no breach | a store whose known seeds change before each load | one pair key of two holders is known")
    for row in rows():
        if row[2] > 10: continue
        x = [widths(row, b) if b != "store" or "stock" not in row[0] else None for b in ("none", "store", "pair")]; got.append((row, x))
        print(row[0], "| %.2f, %.3f |" % tuple(row[7]), " | ".join("%.2f, %.2f" % tuple(y) if y else "no noises" for y in x), flush=True)
    check("with no breach the piece keeps the widths of the theorem, within 0.5% for the rounding of the rows", all(y > .995*h for row, x in got for y, h in zip(x[0], row[7])))
    check("control seen to fail: from a cap of 2^24 on, each breach leaves under 0.8 of these widths", all(y < .8*h for row, x in got if "2^20" not in row[0] for b in x[1:] if b for y, h in zip(b, row[7])))
    print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
