#!/usr/bin/env python3
"""The figures of the page: Theorems M and K at given sizes, and in the flat design's quantum bounds.

Triples are for a random function (Y), an ideal sponge (M), and the sponge with its query count
doubled (Mx2). ../README.md explains the row labels.
"""

import os
import sys
from math import ceil, log2, sqrt

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../shared/ledger-readings"))
os.environ["RD"] = "YMW"  # the three readings, in the letters of six_round.py
import six_round as ledger

LOAD = ledger.LOADS["caps"]


def capacity_gap(t1, t2, digest_too=False):
    """log2 of 2^c times the first bound of Theorem M(b), without nu, at p = 0 or at p = p_c."""
    scale = 2.0**-100  # keeps the cubes in range
    t1, t2 = t1 * scale, t2 * scale
    a = sqrt(1.34 * (1 + digest_too)) * t1**1.5
    u = 1.74 * 2 / 3 * ((t1 + t2) ** 1.5 - t1**1.5)
    return log2(a * a + 6 * a * u + 3 * u * u) + 300


def digest_gap(log_t, s, c=512):
    """log2 of the first bound of Theorem M(b), without nu, for one digest of s bits and t1 = t2."""
    t, p, pc = 2.0**log_t, 2.0**-s, 2.0**-c
    a = sqrt(1.34 * (p + pc)) * t**1.5
    u = 1.74 * 2 / 3 * ((p + 2 * t * pc) ** 1.5 - (p + t * pc) ** 1.5) / pc
    return log2(a * a + 6 * a * u + 3 * u * u)


def layers(s, log_d):
    """Theorem M(d) at p_c = 0, for d layers: log2 t at which the condition on w = 4t/d ends, at which
    a = 2.47 sqrt(t^2 d p) reaches 1, and at which a reaches 1 with the largest w that the condition allows."""

    def log_a(x):
        w = 2.0 ** (-8 + (s - x) / 2)
        sigma = 2.0**x / sqrt(w) + 2.0**log_d * sqrt(w) / 4
        return log2(2.47 * sigma * sqrt(2.0**x + w)) - s / 2

    ends = (s - 20 + 2 * log_d) / 3
    narrow = max(x / 100 for x in range(ceil(100 * ends), 100 * s // 2) if log_a(x / 100) <= 0)
    return ends, (s - log_d) / 2 - log2(2.47), narrow


def log_nu(log_t, b):
    return log2(7) + 1.5 * log_t - b / 2


def log_lambda(log_t, c, r):
    """The largest lambda of Theorem K(c) over the ways to split t = Q + sigma."""
    best = max(10.1 * (1 - x) * sqrt(x) + 7.7 * x for x in (i / 1000 for i in range(1001)))
    return 1.5 * log_t - c / 2 + log2(best + 14 * 2 ** (-r / 2))


def keyed(mu, target):
    """The largest whole log2 T at which Theorem K(a), summed over six games with mu keys in all,
    is below the target. Here kappa = 256, c = 512, d = Q = T and both classical counts are T^2/4."""
    bound = lambda x: 4.375 * 2.0 ** (2 * x) * (mu * 2.0**-256 + 6 * 2 * 2.0 ** (2 * x - 2 - 512))
    return max(x for x in range(128) if bound(x) <= target)


def least_capacity(name, log_q, engine):
    """The capacity at which Fill's term of the ledger's bound falls to 2^-8."""
    o = ledger.use(ledger.SETS[name], log_q, LOAD, "Y", engine, list(ledger.FIX[engine]), "E", w={"gw": 600})
    t1, t2, weight = o["te"][0], o["t2"][0], log2(o["wn"]) + 8
    print(
        "least capacity for Fill at 2^-8",
        name,
        engine,
        "M, Mx2",
        [ceil(capacity_gap(k * t1, k * t2) + weight) for k in (1, 2)],
        "output of c bits",
        ceil(capacity_gap(t1, t2, True) + weight),
        "lg q, t1, t2, weight",
        [log_q, ledger.r1(t1), ledger.r1(t2), ledger.r1(o["wn"])],
        flush=True,
    )


def ledger_row(case):
    name, route, engine, hits = case
    levels = [
        " ".join(str(ledger.level(name, LOAD, rd, engine, target, rt=route, hit=hits)) for rd in ledger.RD)
        for target in (0.5, 2**-10, 2**-20)
    ]
    floor = [
        ledger.r1(min(ledger.total(name, x, LOAD, rd, engine, route, hit=hits) for x in (20, 28, 34, 40, 46, 52)))
        for rd in ledger.RD
    ]
    return " ".join(map(str, [*case, " | ".join(levels), "| floor", *floor]))


if __name__ == "__main__":
    sizes = (130, 150, 160)
    print("lg gap at t1 = t2, c = 512", [(t, ceil(capacity_gap(2.0**t, 2.0**t) - 512)) for t in sizes])
    print("the same through indifferentiability", [(t, ceil(log2(180) + 1.5 * (t + 1) - 256)) for t in sizes])
    print(
        "lg gap at t1 = t2 = 2^150, c = 512, by digest bits",
        [(s, round(digest_gap(150, s), 1)) for s in (512, 451, 450)],
    )
    print("s = 256: a_1 reaches 1 at lg t1 = %.1f" % ((256 - log2(1.34)) / 3))
    print(
        "layers, s = 256: the condition at w = 4t/d ends first for lg d up to %.1f" % ((256 + 40 - 6 * log2(2.47)) / 7)
    )
    print(
        "layers, s = 256, d = 2^20: condition ends, t^2 d form 1, smaller w 1 at lg t = %.1f %.1f %.1f"
        % layers(256, 20)
    )
    print("lg 7 nu at t = 2^170, b = 1600: %.1f" % (log2(7) + log_nu(170, 1600)))
    print("lg lambda at t = 2^110, c = 512, r = 2: %.1f" % log_lambda(110, 512, 2))
    for label, keys in (("all keys", 2**16.1), ("C_k in each game", 6)):
        print(
            "keyed, lg C_k = 20, 35, 40:",
            label,
            *[[keyed(keys * 2.0**c, target) for c in (20, 35, 40)] for target in (0.5, 2.0**-20)],
        )
    for case in (
        ("base", 54, "nc"),
        ("middle", 62, "nc"),
        ("base", 54, "f"),
        ("middle", 62, "f"),
        ("strict", 128, "nc"),
    ):
        least_capacity(*case)
    ledger.show(
        [
            (ledger_row, case)
            for case in (
                ("middle", "K", "n", 0),
                ("middle", "K", "f", 0),
                ("middle", "N", "f", 1),
                ("middle", "N", "n", 0),
                ("base", "N", "nc", 0),
                ("middle", "N", "nc", 0),
            )
        ]
    )
