"""Sealed attempts with one number: the four choices of parameters and the coordinator's search Lifts.

Parameters are those of ideas/test-hidden/sealed-scalar.md. Lifts is the search for the coefficients of a
response that wrapped modulo m. A coefficient a, read in (-m/2, m/2], moves by m toward the other sign at the cost m - 2|a|. The search tries subsets of
the 64 cheapest coefficients in order of their summed cost, takes the first on which under 128 high bits of the first row differ, and stops after 4,096.
"""
import heapq
from math import sqrt

import numpy as np
from scipy import integrate, stats

from _moulin import CAPS, SETS, VAR, dither_width, parameter_set

SETS["dealer's narrow"] = parameter_set("standard", (16, 20), None, 6074401, (1558256190231, 10301429189452), ((19, 2215 << 41), (19, 1552 << 41)))
# The caps of the key test on Gamma itself. The small and the large set scale Moulin's caps.
GAMMA_CAPS = {name: (SETS[name]["g"][0] ** 2 * CAPS[0], SETS[name]["g"][0] ** 4 * CAPS[1]) for name in ("small", "large")} | {"dealer's narrow": (6567000, 2600 * 10**9)}
# Label, dealers, parameter set and the modulus of the response.
PROFILES = [("one dealer, small set", 1, "small", 2**19), ("one dealer, narrow set", 1, "dealer's narrow", 165000),
            ("two dealers", 2, "large", 620000), ("three dealers", 3, "large", 760000)]
CHEAPEST, MOST = 64, 4096


def deviations(dealers, name):
    """Deviations of both parts of a released response. Each dealer adds one nonce, one dither and one rounding."""
    return tuple(sqrt(dealers * (VAR / (4 * g * g) + e * e + 1 / 12)) for g, e in zip(SETS[name]["g"], dither_width(name)))


def read(a, m):
    """Residues modulo m, read in (-m/2, m/2]."""
    a = a % m
    return np.where(2 * a > m, a - m, a)


def lifts(a, m, fits):
    """The search on residues so read. fits tests a tuple of places. Gives the places to lift and the count of trials, or None and the count."""
    cost = m - 2 * np.abs(a)
    places = np.argsort(cost, kind="stable")[:CHEAPEST].tolist()
    cost, waiting = cost[places].tolist(), [(0, ())]
    for trial in range(1, MOST + 1):
        total, chosen = heapq.heappop(waiting)
        if fits(tuple(places[i] for i in chosen)):
            return tuple(places[i] for i in chosen), trial
        n = chosen[-1] + 1 if chosen else 0
        if n < CHEAPEST:
            heapq.heappush(waiting, (total + cost[n], chosen + (n,)))
            if chosen:
                heapq.heappush(waiting, (total + cost[n] - cost[n - 1], chosen[:-1] + (n,)))
    return None, MOST


def past_cheapest(deviation, m, cheapest=CHEAPEST):
    """The chance that a coefficient wraps and is not among the cheapest, for 1,280 independent normal coefficients.

    Take the wrapped coefficient that lies farthest past m/2, by t deviations. No other one lies farther out, and the search misses it if enough others lie within t of m/2."""
    h, tail = m / 2 / deviation, stats.norm.sf
    def at(t):
        out, near = 2 * tail(h + t), 2 * (tail(h - t) - tail(h + t))
        return 1280 * 2 * stats.norm.pdf(h + t) * (1 - out) ** 1279 * stats.binom.sf(cheapest - 1, 1279, near / (1 - out))
    return integrate.quad(at, 0, h, points=[h - 2.6, h - 2.0, h - 1.5], epsabs=1e-12)[0]
