"""Nilas on the parameter sets ML-DSA-87 and ML-DSA-44, whose secrets are uniform on five values.

Run: python3 other_sets.py
"""
import math
from multiprocessing import Pool

import numpy as np

from _plays import PLAYS, cheated, honest, spikes
from _ring import challenges, charge, steered
from _rows import P44, P87, log2_w1, log_k, nilas, width

# name, set, T, posterior, gap, (b, b_z, draws), weights of s1
CASES = [("87", P87, t, (6.5, 4.2), 10400, bits, (1, 3)) for t, bits in (
    (3, (9, 16, 4)), (5, (10, 16, 4)), (9, (10, 16, 4)), (17, (11, 16, 4)), (33, (11, 16, 4)), (67, (12, 15, 4)), (128, (12, 15, 4)))]
CASES += [("44", P44, t, (4.2, 4.2), 7300, bits, (1, 2)) for t, bits in ((5, (11, 17, 4)), (17, (12, 16, 4)), (67, (13, 15, 4)))]
CASES += [("44", P44, t, (20, 4.2), 7300, bits, (1, 7)) for t, bits in ((5, (11, 17, 5)), (17, (12, 16, 4)), (67, (13, 15, 4)))]


def job(case):
    name, p, t, post, gap, bits, ws1 = case
    rng, r = np.random.default_rng(t), nilas(t, post, gap, bits, p, ws1)
    runs = [np.cumsum(charge(challenges(rng, r["cap"], p.tau), p.tau // 2 + 1), 0).max(1) for _ in range(30)]
    life = np.mean([(x <= r["B"]).sum() for x in runs])
    low = steered(rng, 3000, r["R"], 16, p)
    worst = max(cheated(rng, low[:2000], r, play) for play in PLAYS[:5])
    row = " ".join(str(r[k]) for k in "s1 s2 y1 y2 b bz B cap R z_sup z_poly e_sup e_norm e_root v0 vs".split())
    more = ("%.2f %.2f" % r["post"] + f" {math.exp(log_k(*r['post'], p)):.4f} {r['gap']:.0f} {log2_w1(r['b'], p):.0f} {r['sent']} "
            f"{float(f'{life:.3g}'):.0f} {honest(rng, low, r, t, t):.1f} {worst:.1f} {spikes(r):.0e}")
    return f"{name} {t} {row}", f"{name} {t} {width(r['y1']):.0f} {width(r['y2']):.0f} {more}"


if __name__ == "__main__":
    out = Pool().map(job, CASES)
    print("set, T, weights of s1, s2, y, y', b, b_z, B, cap, R, z_sup, z_poly, e_sup, e_norm, e_root, v0, vs")
    print(*(x[0] for x in out), sep="\n")
    print("\nset, T, deviations of y, y', posterior, K, gap, log2 mass of w1, bytes sent, signatures a key,")
    print("failures in percent: honest, best cheating play, spikes in z (a union bound)")
    print(*(x[1] for x in out), sep="\n")
