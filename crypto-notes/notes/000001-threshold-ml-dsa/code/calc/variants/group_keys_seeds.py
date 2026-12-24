"""Lower values of the factor for a given number of seeds at a party, beside pair keys, at 17 of 25.

Run: python3 group_keys_seeds.py
All linear rests: the certificate of group_keys_bound.py with a weight on each honest set that grows with the largest group inside it.
The simple class: the largest group inside each Z. Control: with no further seeds both return the values for pairs, and with all groups those for h = m.
"""
import numpy as np
from scipy.optimize import linprog, minimize
from group_keys_bound import C, blocks, closed, solve

T, N = 17, 25
m = N - T + 1
ts, count, Q, scale = blocks(T, N, m)
sizes = range(3, m + 1)
price = np.array([C(N - 1, s - 1) / C(m, s) for s in sizes])  # seeds at a party for one expected group of size s in an m-set


def worst(step, n):
    """The largest mean weight over all families with n seeds: theta_s <= 1, theta_s <= sum of u over sizes from s on."""
    r = len(step)
    A = np.hstack([np.eye(r), -np.triu(np.ones((r, r)))])
    res = linprog(np.r_[-step, np.zeros(r)], A_ub=np.vstack([A, np.r_[np.zeros(r), price]]), b_ub=np.r_[np.zeros(r), n], bounds=[(0, 1)] * r + [(0, None)] * r)
    return -res.fun, res.x[:r]


def value(lam, n):
    beta = np.maximum.accumulate([max(lam @ q @ lam for (g, _), q in Q.items() if g == s) for s in range(1, m + 1)])
    return lam.sum() ** 2 / (beta[1] + worst(np.diff(beta)[1:], n)[0]) / scale


def general(n):
    starts = [solve(T, N, h)[2] * count for h in range(2, m + 1)]
    best = 0
    for a in range(len(starts) - 1):
        for w in np.linspace(0, 1, 11):
            lam = (1 - w) * starts[a] / starts[a].sum() + w * starts[a + 1] / starts[a + 1].sum()
            if value(lam, n) > best:
                best, at = value(lam, n), lam
    res = minimize(lambda x: -value(x, n), at, method="Nelder-Mead", options=dict(maxfev=1500, xatol=1e-6, fatol=1e-6))
    return max(best, -res.fun)


def simple(n):
    """A key of g members of Z serves Z only if each honest set around Z holds a seed whose holders meet Z in g or more. So the chance p_{z,g} is at most
    the mean number of such seeds in a uniform honest set around Z. Variables: the share theta_s of all groups of size s that have a seed, and p."""
    r = len(sizes)
    idx = [(z, g) for z in range(3, m + 1) for g in range(3, z + 1)]
    rows = [np.r_[[-sum(C(z, j) * C(m - z, s - j) for j in range(g, z + 1)) for s in sizes], np.eye(len(idx))[c]] for c, (z, g) in enumerate(idx)]
    rows.append(np.r_[[C(N - 1, s - 1) for s in sizes], np.zeros(len(idx))])
    gain = np.r_[np.zeros(r), [(g - 1) ** -0.5 - g ** -0.5 for _, g in idx]]
    res = linprog(-gain, A_ub=np.array(rows), b_ub=np.r_[np.zeros(len(idx)), n], bounds=(0, 1))
    return (1 + (m - 1) / 2 ** 0.5 + res.fun) ** 2 / m


print("seeds beside pair keys | all linear rests, at least | the simple class, at least")
out = {}
for n in (0, 24, 276, 2024, 10626, 42504, 735471):
    out[n] = general(n), simple(n)
    print("  %d | %.3f | %.3f" % (n, *out[n]), flush=True)
ok = abs(out[0][0] - solve(T, N, 2)[0]) < 2e-3 and abs(out[0][1] - closed(m, 2)) < 1e-6 and abs(out[735471][0] - solve(T, N, m)[0]) < 2e-3 and abs(out[735471][1] - closed(m, m)) < 1e-6
ok = ok and all(out[C(N - 1, h - 1)][0] <= solve(T, N, h)[0] and out[C(N - 1, h - 1)][1] <= closed(m, h) for h in (3, 4, 5, 6))
print("control, the value for pairs taken as a bound at 276 seeds lies above the key on triples: %.3f > %.3f" % (out[0][0], closed(m, 3)))
ok = ok and out[0][0] > closed(m, 3)
print("all checks and controls hold" if ok else "FAILED")
