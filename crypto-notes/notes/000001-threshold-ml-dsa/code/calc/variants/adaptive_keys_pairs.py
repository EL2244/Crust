"""The factor for failed key checks of proofs/pingo-adaptive-keys.md on a ramp, with rests taken as normal.

Run: python3 adaptive_keys_pairs.py              (seconds)
     python3 adaptive_keys_pairs.py --controls   drops the noises from the covariance, or squares the correlation in the exponent; each row must then fail

Two rests of two parties are normal vectors with one correlation rho in each place, so both fail with chance at most p^(2 / (1 + rho))
(Nelson's inequality), for the rate p of one rest. A sum over all pairs of active sets bounds the chance that two given parties fail.
Control: the weights of a rest on pieces and noises are listed one by one, and their inner products must give the same correlations and
the same sum, over all pairs of sets up to 13 parties and over one pair for each way to meet beyond. Two normal numbers with the largest
correlation must both pass the level of tail chance p with a chance under the bound.
"""
import sys
from itertools import combinations, product
from math import ceil, comb, factorial, log2, sqrt

import numpy as np
from scipy.integrate import quad
from scipy.stats import norm

ROWS = {  # (N, T', f): size of groups, variances, weights, variance of a rest, union bound (Tables 2 and 3 of proofs/pingo-keys.md)
    (5, 3, 2): (2, 3.648, 4.134, (356553, 133444), 1.5015, 0.0025), (7, 3, 2): (3, 5.36, 12.3, (133696, 37547, 47482), 1.6611, 0.0019),
    (7, 5, 2): (2, 0.1272, 4.21, (75614, 47349), 0.3654, 0.0022), (9, 3, 2): (4, 6.099, 41.87, (41236, 10624, 12182, 0), 1.7438, 0.0014),
    (10, 4, 3): (4, 6.607, 41.25, (41652, 10773, 12274, 9964), 1.8890, 0.0049), (10, 7, 3): (3, 0.1682, 0.5508, (231703, 112519, 77815), 0.2895, 0.0014),
    (13, 7, 4): (3, 0.1676, 17.49, (36569, 13656, 9643), 0.5371, 0.0011), (13, 9, 4): (3, 0.06398, 1.36, (102366, 48275, 33213), 0.2377, 0.0012),
    (19, 13, 6): (3, 0.006919, 4.678, (33002, 14348, 9865), 0.1746, 0.0008), (25, 17, 8): (3, 0.0005744, 11.18, (14840, 5904, 4183), 0.1394, 0.0006)}
choose = lambda n, k: comb(n, k) if 0 <= k <= n else 0


def listing(n, g, s, v, w, b):
    """For parties 0 and 1: the weights of a rest, times deviations, on each piece and each noise that both hold."""
    both_hold = lambda size: np.array(list(combinations(range(2, n), size - 2)), dtype=np.int8).reshape(comb(n - 2, size - 2), size - 2)
    pieces, groups, b = both_hold(g), both_hold(s), np.array(b)

    def weights(owner, active):
        inside = np.isin(np.arange(n), list(active)).astype(np.int8)
        here = np.vstack([np.full(len(pieces), inside[1 - owner]), inside[pieces].T])  # is each other holder of the piece active
        taken = sum(b[here[list(h)].sum(axis=0)] for h in combinations(range(g - 1), s - 1))  # by the groups of the owner inside the holder set
        return np.concatenate([sqrt(v) * (1 / (1 + here.sum(axis=0)) - taken), -sqrt(w) * b[inside[1 - owner] + inside[groups].sum(axis=1)]])
    return weights


def row(n, t, f, noise=1, power=1):
    s, v, w, beta, printed, union = ROWS[n, t, f]
    g, b, sets = n - t + 1, [x / 2**20 for x in beta], comb(n - 1, t - 1)
    weight = lambda a: 1 / a - sum(choose(a - 1, x) * choose(g - a, s - 1 - x) * b[x] for x in range(s))  # a holders are active, the owner among them
    var = v * sum(choose(t - 1, a - 1) * choose(n - t, g - a) * weight(a)**2 for a in range(1, g + 1))
    var += w * sum(choose(t - 1, x) * choose(n - t, s - 1 - x) * b[x]**2 for x in range(s))
    rate, two, top, least, count, weights, listed = union / n / sets, 0, 0, 1, 0, listing(n, g, s, v, w, b), []
    bound = lambda r: rate**(2 / (1 + abs(r)**power))
    for i_in, j_in, both in product((0, 1), (0, 1), range(n - 1)):  # is each party in the other's set, and how many others lie in both
        cells = (both, t - 1 - j_in - both, t - 1 - i_in - both, n - 2 - (2 * t - 2 - i_in - j_in - both))
        if min(cells) < 0:
            continue
        ways = lambda size: [(x, y, z, choose(cells[0], x) * choose(cells[1], y) * choose(cells[2], z) * choose(cells[3], size - x - y - z))
                             for x, y, z in product(range(size + 1), repeat=3)]
        cov = v * sum(m * weight(1 + j_in + x + y) * weight(1 + i_in + x + z) for x, y, z, m in ways(g - 2) if m)
        cov += noise * w * sum(m * b[j_in + x + y] * b[i_in + x + z] for x, y, z, m in ways(s - 2) if m)
        pairs = factorial(n - 2) // (factorial(cells[0]) * factorial(cells[1]) * factorial(cells[2]) * factorial(cells[3]))
        two, top, least, count = two + pairs * bound(cov / var), max(top, abs(cov) / var), min(least, cov / var), count + pairs
        if n > 13:
            mine, its = [0] + [1] * j_in + list(range(2, t + 1 - j_in)), [1] + [0] * i_in + list(range(2, 2 + both)) + list(range(n - cells[2], n))
            assert len(set(mine)) == len(set(its)) == t and len(set(mine) & set(its) - {0, 1}) == both
            listed.append((weights(0, mine) @ weights(1, its) / var, pairs))
    if n <= 13:
        first, second = (np.array([weights(i, a) for a in combinations(range(n), t) if i in a]) for i in (0, 1))
        listed = [(r, 1) for r in (first @ second.T / var).ravel()]
    r, times = np.array(listed).T
    level = norm.isf(rate)
    joint = quad(lambda x: norm.pdf(x) * norm.sf((level - top * x) / sqrt(1 - top**2)), level, level + 10, epsabs=0, epsrel=1e-8)[0]
    same = abs(r.max() / top - 1) < 1e-9 and abs(r.min() / least - 1) < 1e-9 and abs((times * bound(r)).sum() / two - 1) < 1e-9
    every, one = sum(comb(n, k) for k in range(f + 1)), union / n
    first, second = 1 + one * (every - 1), 1 + union + min(two, one) * (every - n - 1)
    line = (f"{t} of {n} | {var:.4f} | {ceil(100 * top) / 100:.2f} or less | {one:.1e}; {min(two, one):.1e} | {first:.3f} ({log2(first):.2f} bits); {second:.3f} ({log2(second):.2f} bits)"
            f" | {r.min():.4f} to {r.max():.4f}; {(times * bound(r)).sum():.1e} | {joint / bound(top):.2f}")
    return line, abs(var - printed) < 2e-4 and count == sets**2 and least > 0 and same and rate**2 < joint < bound(top)


if "--controls" in sys.argv:
    held = [row(*k, **change)[1] for change in (dict(noise=0), dict(power=2)) for k in ROWS]
    print(held.count(False), "of", len(held), "checks fail")
    sys.exit(any(held))
print("Row | variance of a rest (control) | correlation | one party fails; two fail | factor from one party; from pairs"
      " | control: listed correlations; two fail | control: two normal numbers over the bound")
for k in ROWS:
    line, holds = row(*k)
    print(line)
    assert holds
