"""Cover keys for Rime in turns: families of blocks, shares, loads and rows."""
from itertools import combinations
from math import ceil, exp, isqrt, lcm, sqrt

import numpy as np
from scipy.optimize import linprog

from _few import PS, ROUNDING, _fit, _keycheck, _renyi, z_rate

GAUSS = (16377 / 256, 599 / 256)  # the widest variances of a piece in Rime's suite 5
lines = lambda text: [frozenset(map(int, w)) for w in text.split()]
singles = lambda n: [frozenset([i]) for i in range(n)]
# name: (points, corrupt, blocks, the longest squared share allowed, in pieces)
FAMILIES = {
    "four blocks": (5, 2, lines("012 013 014 234"), 1.25),
    "six blocks": (10, 2, lines("01346 02358 04789 12457 15689 23679"), 1.5),
    "Fano plane": (7, 2, lines("013 026 045 124 156 235 346"), 29 / 18),
    "affine plane": (9, 2, lines("013 027 048 056 124 158 167 235 268 346 378 457"), 7 / 3),
    "affine space": (8, 3, [frozenset(x for x in range(8) if bin(x & a).count("1") % 2 == b) for a in range(1, 8) for b in (0, 1)], 25 / 12),
    "2 of 10": (10, 1, singles(10), 3), "2 of 13": (13, 1, singles(13), 3.75), "2 of 25": (25, 1, singles(25), 6.75),
}
# Rows for accept bits first, in the columns K V lnMZ nom tilt -off nb: stock pieces, and Gaussian pieces of variances GAUSS
ROWS = {"Rime 2 of 5": (8, 230900000, 36810000000, 138400000, 32, 32667521254, 7),
        "four blocks": (18, 156700000, 25420000000, 98850000, 32, 31893353399, 6),
        "six blocks": (21, 161800000, 28830000000, 118700000, 30, 30658550301, 7),
        "Fano plane": (23, 161800000, 270500000000, 1147000000, 28, 28336046736, 8),
        "affine plane": (36, 170700000, 338400000000, 1661000000, 28, 28669980443, 9),
        "2 of 10": (13, 230900000, 48390000000, 247200000, 32, 31579820786, 8),
        "2 of 13": (17, 236400000, 55350000000, 296600000, 30, 31175020119, 8),
        "2 of 25": (30, 236400000, 74470000000, 533800000, 30, 30640296690, 9),
        "affine space": (125, 133900000, 288600000000, 1545000000, 30, 29759828394, 9)}
GAUSS_ROWS = {"four blocks": (11, 150200000, 18530000000, 50660000, 36, 40585293464, 8),
              "six blocks": (13, 151400000, 20530000000, 60790000, 36, 41000831550, 8),
              "Fano plane": (13, 151400000, 192400000000, 587600000, 34, 38949984666, 10),
              "affine plane": (19, 161200000, 240300000000, 851000000, 36, 41547366138, 10),
              "2 of 10": (9, 218400000, 34590000000, 121600000, 36, 40804336796, 8),
              "2 of 13": (10, 225500000, 39410000000, 152000000, 36, 40947144459, 9),
              "2 of 25": (15, 236400000, 54410000000, 273600000, 38, 43177306227, 9),
              "affine space": (45, 128000000, 205700000000, 759800000, 32, 36839008240, 10)}
all_sets = lambda n, f: (n, f, [frozenset(u) for u in combinations(range(n), f)], 99)


def covers(family):
    n, f, blocks, _ = family
    return all(any(set(c) <= u for u in blocks) for c in combinations(range(n), f))


def shares(family):
    """The active sets, the common denominator L, and one line of integer weights for each share."""
    n, f, blocks, cap = family
    active, held = [], []
    for a in combinations(range(n), f + 1):
        h = [len(set(a) - u) for u in blocks]
        if min(h) and max(sum((i not in u) / x**2 for u, x in zip(blocks, h)) for i in a) <= cap + 1e-9:
            active.append(a)
            held.append(h)
    d = lcm(*{x for h in held for x in h})
    return active, d, np.array([[(i not in u) * d // x for u, x in zip(blocks, h)] for a, h in zip(active, held) for i in a])


def turn_weights(active, present, value=False):
    """Worker sets and their shares of the messages, so that the busiest party works least, when present[i] parties of
    team i are in the signer set. With value: the share of messages at which the busiest party works."""
    use = [a for a in active if all(present[i] for i in a)]
    if not use:
        return np.inf
    rows = [[float(i in a) for a in use] + [-float(k)] for i, k in enumerate(present) if k]
    r = linprog([0] * len(use) + [1], A_ub=rows, b_ub=[0] * len(rows), A_eq=[[1] * len(use) + [0]], b_eq=[1], method="highs")
    return r.fun if value else (use, r.x[:-1])


def loads(family, teams, signers):
    """(largest, least) load over all signer sets of this size, for teams of these sizes on the points."""
    active, found = shares(family)[0], set()

    def walk(at, left, present):
        if at == len(teams):
            if left == 0:
                found.add(round(turn_weights(active, present, True), 6))
        elif 0 <= left <= sum(teams[at:]):
            for k in range(teams[at] + 1):
                walk(at + 1, left - k, present + [k])
    walk(0, signers, [])
    return max(found), min(found)


def combining(t, v):
    hidden = isqrt(t * (v + ROUNDING))
    return hidden, _fit.hint_curve(65)[0](hidden) * z_rate(PS, sqrt(32 * v * t)) - _fit.MARGIN


def statistics(w, dist, nom, tilts, keys, seed):
    rng, out = np.random.default_rng(seed), {nu: [] for nu in tilts}
    for _ in range(keys):
        xi = _keycheck.spectra(PS, _keycheck.draw(PS, dist, w.shape[1], rng), w) / nom
        for nu in tilts:
            out[nu].append(_keycheck.statistic(PS, xi, nu).max())
    return {nu: np.array(x) for nu, x in out.items()}


def fit(name, dist, widths, keys):
    """A row in the columns K V lnMZ nom tilt -off nb, fitted as Rime's rows for accept bits first are."""
    active, d, w = shares(FAMILIES[name])
    t, (v1, v2) = len(active[0]), _keycheck.variances(PS, dist)
    base = PS.tau * int((w**2).sum(axis=1).max()) * (PS.n1 * v1 + 32 * PS.n2 * v2)
    scale = next(s for s in np.arange(1, 1.8, 0.05) if np.isinf(statistics(w, dist, base * s, [16], 150, 1)[16]).mean() <= 0.007)
    nom, best = _fit.up4(base * (scale + 0.05)), None
    found = statistics(w, dist, nom, range(26, 42, 2), keys, 2)
    nb = (4 * PS.eta * int(w.sum(axis=1).max())).bit_length() if dist is None else ceil(np.log2(9 * sqrt((w**2).sum(axis=1).max() * max(v1, 16 * v2))))
    for v in widths:
        hidden, c = combining(t, v)
        for nu, s in found.items():
            o = np.quantile(s, 0.987, method="higher")
            if np.isfinite(o):
                row = _renyi.Row(PS, t, t + {1: 0, 2: 1, 6: 2}[d], dist, 1, v, hidden, 1, nom, nu, -ceil(o * 1000) * 2**30 // 1000, nb)
                if _fit.least_m("flags", row, c, 64):
                    price = (2.4 * exp(t * row.ln_m) + 4) / c
                    if best is None or price < best[0]:
                        best = price, f"{row.k} {v} {row.ell} {nom} {nu} {-row.off} {nb}"
    return best[1]
