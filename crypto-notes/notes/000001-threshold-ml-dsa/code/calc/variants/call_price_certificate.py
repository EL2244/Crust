"""The certificate of Proposition 6 on small groups (proofs/glaze-group-keys.md) at 17 of 25 and 276 seeds, for Table 1 and the end of section 3 of
proofs/lower-bounds/few-vectors.md. All values are in the linear Gaussian model.

Run:  python3 call_price_certificate.py              (about two minutes)
      python3 call_price_certificate.py --controls   halves the seeds; each check must then fail

Let theta_s be the share of honest sets that hold a seed of s or more holders. The certificate is the largest value over weights lam of (sum lam)^2 over the
mean of beta. Shares on the eigenspaces give an upper value, and the weights give a lower one.
1. The bound, which takes the worst shares that the count of seeds allows.
2. Seeds drawn at random, with the shares counted over all 2,042,975 honest sets. No finer count of shares can lift the bound above the certificate of one
   family. The mix of sizes is the best under Poisson shares, in whole sets, and a search over mixes confirms it. The count of seeds is the mean over parties.
"""
import sys

import numpy as np
from scipy.optimize import linprog, minimize

from group_keys_bound import C, blocks, solve

CONTROLS = "--controls" in sys.argv
T, N, SEEDS = 17, 25, 138 if CONTROLS else 276
m = N - T + 1
failed, count = [], 0


def check(name, holds, shown):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name + ": " + shown, flush=True)
    if not holds:
        failed.append(name)


ts, _, Q, scale = blocks(T, N, m)
M, size = np.array(list(Q.values())), np.array([g for g, _ in Q])
price = np.array([C(N - 1, s - 1) / C(m, s) for s in range(3, m + 1)])  # seeds at a party for one set of holders of size s in the mean honest set
above = lambda u: np.cumsum(u[::-1])[::-1]


def certificate(theta, tol=1e-7):
    """Lower value, upper value and weights, for the shares theta_3 to theta_m."""
    w = -np.diff(np.r_[1, theta, 0])
    mask = np.array([size <= s for s in range(2, m + 1)], float)
    eta = mask / mask.sum(1)[:, None]
    for _ in range(50000):
        A = np.tensordot(w @ eta, M, 1)
        d = np.sqrt(np.diag(A))
        lam = np.linalg.solve(A / np.outer(d, d), 1 / d) / d
        q = np.einsum("i,kij,j->k", lam, M, lam)
        up, low = lam.sum(), lam.sum() ** 2 / (w @ (mask * q).max(1))
        if up - low < tol * up:
            break
        eta = eta * np.sqrt(q)
        eta /= eta.sum(1)[:, None]
    return low / scale, up / scale, lam


def bound(lam):
    """The value of Proposition 6 at these weights: the mean of beta at the worst shares, by a linear program in theta and u."""
    q, r = np.einsum("i,kij,j->k", lam, M, lam), len(price)
    beta = np.maximum.accumulate([q[size == s].max() for s in range(2, m + 1)])
    beta = np.maximum(beta, q[size == 1].max())
    rows = np.vstack([np.hstack([np.eye(r), -np.triu(np.ones((r, r)))]), np.r_[np.zeros(r), price]])
    most = -linprog(np.r_[-np.diff(beta), np.zeros(r)], A_ub=rows, b_ub=np.r_[np.zeros(r), SEEDS], bounds=[(0, 1)] * r + [(0, None)] * r).fun
    return lam.sum() ** 2 / (beta[0] + most) / scale


def priced(mu):
    """While all theta_s stay under 1, the share of honest sets whose largest seed has s holders is u_s. So put a price mu on each seed, and divide the form of
    each eigenspace by one plus the price of its size. Gives the best weights at this price and the u that they meet."""
    cost = 1 + mu * np.r_[0, 0, price][size - 1]
    eta = np.ones(len(M)) / len(M)
    for _ in range(5000):
        A = np.tensordot(eta / cost, M, 1)
        d = np.sqrt(np.diag(A))
        lam = np.linalg.solve(A / np.outer(d, d), 1 / d) / d
        eta = eta * np.sqrt(np.einsum("i,kij,j->k", lam, M, lam) / cost)
        eta /= eta.sum()
    return lam, np.bincount(size, eta / cost)[3:] / (eta / cost).sum()


print("1. The bound at %d seeds" % SEEDS)
ends = [certificate(np.r_[np.ones(h - 2), np.zeros(m - h)])[1] for h in (2, 3, m)]
print("   with all groups up to 2, 3 and 9 the certificate is %.3f, %.3f and %.3f" % tuple(ends))
assert all(abs(x - solve(T, N, h)[1]) < 1e-5 for x, h in zip(ends, (2, 3, m)))
cheap, dear = 1e-5, 1e-2
for _ in range(20):  # the price at which u takes all seeds
    mu = np.sqrt(cheap * dear)
    cheap, dear = (mu, dear) if priced(mu)[1] @ price > SEEDS else (cheap, mu)
(lam, over), (_, under) = priced(cheap), priced(dear)
u = under + (over - under) * (SEEDS - under @ price) / ((over - under) @ price)
low, up = bound(lam), certificate(above(u))[1]
check("the best value of the bound lies between 2.532 and 2.533", 2.532 < low <= up < 2.533, "%.3f, %.3f" % (np.floor(low * 1000) / 1000, np.ceil(up * 1000) / 1000))

print("2. Seeds drawn at random")
honest = np.arange(1 << N, dtype=np.uint32)
honest = honest[np.bitwise_count(honest) == m]
rng = np.random.default_rng(1)


def drawn(sets):
    """The shares theta_3 to theta_m for a family with so many distinct uniform sets of each size from 3 on."""
    largest = np.zeros(len(honest), np.uint8)
    for s, k in enumerate(sets, start=3):
        taken = set()
        while len(taken) < k:
            taken.add(int((1 << rng.choice(N, s, replace=False)).sum()))
        for seed in taken:
            largest[honest & np.uint32(seed) == seed] = s
    return np.array([(largest >= s).mean() for s in range(3, m + 1)])


poisson = lambda held: certificate(1 - np.exp(-above(held / price)), 1e-6)[1]
mix = lambda x: np.r_[SEEDS * np.exp(x) / np.exp(x).sum(), 0, 0]
least = minimize(lambda x: poisson(mix(x)), np.log([5, 20, 60, 150, 40]), method="Nelder-Mead", options=dict(maxfev=500, xatol=1e-3, fatol=1e-7)).fun
for name, sets, draws, printed in (("the best mix", (7, 27, 49, 918, 144), 8, 2.54), ("control, sixes alone", (0, 0, 0, 1150, 0), 1, 2.78)):
    sets = [k * SEEDS // 276 for k in sets]
    held = np.array([k * s / N for s, k in enumerate(sets, start=3)] + [0, 0])
    values = [certificate(drawn(sets))[1] for _ in range(draws)]
    print("   %s: %s sets of 3 to 7 holders, %s seeds at a party, %.1f in all; Poisson shares give %.3f"
          % (name, ", ".join(map(str, sets)), ", ".join("%.1f" % x for x in held[:5]), held.sum(), poisson(held)))
    check("%s: %d drawn, each reads %.2f" % (name, draws, printed), held.sum() <= SEEDS and all(round(x, 2) == printed for x in values), "%.3f to %.3f" % (min(values), max(values)))
check("a search over mixes of 3 to 7 holders under Poisson shares ends at 2.539", abs(least - 2.5393) < 3e-4, "%.3f" % least)
print(f"{count - len(failed)} of {count} checks hold")
sys.exit(0 if (len(failed) == count if CONTROLS else not failed) else 1)
