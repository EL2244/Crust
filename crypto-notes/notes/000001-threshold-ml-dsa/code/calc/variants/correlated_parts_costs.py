"""Correlated parts for the all-live signer: the split of variance, and the bound for keys from seeds (proofs/correlated-parts.md).

Run: python3 correlated_parts_costs.py              prints the tables and checks (seconds)
     python3 correlated_parts_costs.py --controls   narrows the common vector and raises the bound by a twentieth; each check must then fail
"""
import sys
from math import comb, sqrt
import numpy as np
from scipy.optimize import minimize_scalar
import _wider_check as W

CONTROLS, checks = "--controls" in sys.argv, []
SIZES = ((9, 4), (13, 6), (17, 8), (25, 12), (10, 6), (15, 10), (19, 12), (25, 16))
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)


def split(n, f):
    """Variances of the common vector and of a party's own vector, in units of a hard key, at which f parties miss a variance of 1."""
    x = sqrt((n - 1) * f / (n - f))
    m = (1 + x)**2 / n**2
    common = (1 + x) * (1 - x / (n - 1)) / n**2
    return common, m - common


def hidden(n, f, common, own):
    """The variance of the sum of the n - f honest parts, given the f corrupt parts."""
    return (n - f)**2 / (1 / common + f / own) + (n - f) * own if common else (n - f) * own


print("1. N, f | common, own, part times h, correlation, width of the key; of independent parts | missed by f, f + 1, N - 1; with the common vector known; at f + 1 on independent parts")
worst = 0
for n, f in SIZES + ((5, 2), (50, 24), (100, 49)):
    c, o = split(n, f); h = n - f; S = (0.9 if CONTROLS else 1) * c + o * np.eye(n); one = np.ones(n)
    direct = one @ S @ one - (S @ one)[:f] @ np.linalg.solve(S[:f, :f], (S @ one)[:f])
    worst = max(worst, abs(direct - 1), abs(n * (c + o) - (1 + sqrt((n - 1) * f / h))**2 / n))
    print("   %d, %d | %.5f, %.5f, %.3f, %.3f, %.2f; %.2f | %.3f, %.3f, %.3f; %.3f; %.3f" % (n, f, c, o, (c + o) * h, c / (c + o), sqrt(n * n * c + n * o), sqrt(n / h), direct, hidden(n, f + 1, c, o), hidden(n, n - 1, c, o), h * o, (h - 1) / h))
check("the posterior by matrices is 1, and the parts meet Proposition 2 with equality", worst < 1e-9)

print("2. N, f | least variance of a part from seeds, times h (size of the groups) | the ramp's model with all signing, groups of 2 to 5 | each party deals such parts")
ok = True
for n, f in SIZES + ((25, 8), (25, 4)):
    h = n - f; least = min((h / (n * g * comb(n - g, f) / comb(n, f)), g) for g in range(1, h + 1))
    ramp = min(W.rest(n, n - g + 1, n, f, tuple(range(1, g))) * h for g in range(2, min(h, 5) + 1))
    k = n - 1; each = minimize_scalar(lambda P: (sqrt((1 - P)**2 + P * P / k) + P * sqrt((k - 1) * f / (k * (k - f))))**2, bounds=(0, 1), method="bounded").fun
    ok &= ramp > least[0] * (1.05 if CONTROLS else 1) - 1e-3
    print("   %d, %d | %.3f (%d) | %.3f | %.3f | dealt %.3f" % (n, f, *least, ramp, min(each, 1), sum(split(n, f)) * h))
check("the ramp's keys stay above the bound for seeds", ok)

print("%d of %d checks hold" % (sum(checks), len(checks)))
sys.exit(0 if sum(checks) == (0 if CONTROLS else len(checks)) else 1)
