"""Hints that one attempt needs: a stock ML-DSA-65 signer, and Rime at 3 of 5 without and with steering.

Run: python3 hints.py [FILE]    (FILE takes the histograms as JSON, for figures/src/data/rime-hints.json)
"""
import json
import math
import sys
from multiprocessing import Pool
import numpy as np
from _lattice import *
from _table import control

KEYS, ATTEMPTS = 16, 400


def run(seed):
    g = np.random.default_rng(seed)
    stock, key, out = Key(g, 1), Key(g, math.comb(N, T - 1)), {"stock": [], "plain": [], "steered": [], "wrong": []}
    while len(out["stock"]) < ATTEMPTS:
        mu, y = g.bytes(64), g.integers(-gamma1 + 1, gamma1 + 1, l * n)
        w = stock.M @ y % q
        w1 = decompose(w)[0]
        c = challenge(mu, w1)
        z = y + times(c, stock.s1)
        if np.abs(z).max() < gamma1 - beta and np.abs(decompose(w - times(c, stock.s2))[1]).max() < gamma2 - beta:
            out["stock"].append(stock.hints(w1, c, z))
    for a in range(ATTEMPTS):
        mu, ys = g.bytes(64), [(gauss(g, 32 * V, l * n), gauss(g, V, k * n)) for _ in range(T)]
        W = ((2 * (sum(cell((key.M @ y + e) % q) for y, e in ys) % 1024) + T) * q >> 11) % q
        y, w1 = sum(y for y, e in ys), decompose(W)[0]
        c = challenge(mu, w1)
        out["plain"].append(key.hints(w1, c, y + times(c, key.s1)))
        best, u = key.steer(mu, W)
        if best:
            out["steered"].append(key.hints(best[1], best[2], y + u + times(best[2], key.s1)))
            if a < 5:
                out["wrong"].append(key.hints(best[1], best[2], y + times(best[2], key.s1)))
    return out


if __name__ == "__main__":
    with Pool() as pool:
        parts = pool.map(run, range(KEYS))
    data = {}
    for name in ("stock", "plain", "steered"):
        found = [x for p in parts for x in p[name]]
        counts = np.array([x[0] for x in found])
        data[name] = {"attempts": len(found), "mean": round(float(counts.mean()), 1), "within": round(float((counts <= omega).mean()), 3),
                      "valid": round(float(np.mean([x[1] for x in found])), 3), "histogram": np.bincount(counts, minlength=100)[:100].tolist()}
        print(name, {x: v for x, v in data[name].items() if x != "histogram"})
    control("a response without the offset gives no signature", not any(x[1] for p in parts for x in p["wrong"]))
    if len(sys.argv) > 1:
        json.dump(data, open(sys.argv[1], "w"))
