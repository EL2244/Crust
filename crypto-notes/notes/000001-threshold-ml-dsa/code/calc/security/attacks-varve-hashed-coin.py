"""Varve with a coin that is hashed from the transcript: a corrupt dealer finds two keys that fit one entry.

Run: python3 attacks-varve-hashed-coin.py
Models: one view among four parties, with the base 1, 2, 3. A key hashes to a pad and a mask of w values modulo p, and
the entry is mask + Hankel(coin) pad. The sharing and the opening of entries are ideal. Party 3 is corrupt. It varies a
free part of its post, which changes the hashed coin, and it hashes other keys. Varve has p = 3329 and w = 21, so the
play runs on small sizes and tests that the calls a side grow as the root of p^w. The search tries all pairs, so only
calls of the hash are counted.
Control: the coin is drawn once after the posts are fixed, and the cheater spends all its calls on other keys.
"""
from hashlib import shake_256
from math import log2, pi, sqrt

import numpy as np


def values(p, count, *what):
    return np.frombuffer(shake_256(repr(what).encode()).digest(4 * count), dtype="<u4").astype(np.int64) % p


def tag(p, coin, pair):
    w = len(pair) // 2
    return tuple((pair[w + i] + coin[i:i + w] @ pair[:w]) % p for i in range(w))


def two_seeds(p, w, run, coin, other):
    """The judge. It builds the entries from the dealt keys, and opens the view with each key of party 3."""
    pair = lambda j, key: values(p, 2 * w, "pad", run, j, key)
    entry = {j: tag(p, coin, pair(j, "dealt")) for j in (1, 2, 3)}
    def opened(keys):
        if any(tag(p, coin, pair(j, key)) != entry[j] for j, key in keys.items()):
            return None
        return tuple(sum(weight * pair(j, keys[j])[:w] for j, weight in ((1, 3), (2, -3), (3, 1))) % p)
    one, two = (opened({1: "dealt", 2: "dealt", 3: key}) for key in ("dealt", other))
    return two is not None and one != two


def first_pair(p, w, run, coins, most):
    """The pair of a coin and another key that fits with the fewest calls a side, among the given coins."""
    gap = np.array([values(p, 2 * w, "pad", run, 3, k) for k in range(most)]) - values(p, 2 * w, "pad", run, 3, "dealt")
    best = None
    for start in range(0, len(coins), 512):
        if best and best[0] <= start:
            break
        block = coins[start:start + 512]
        i, k = np.nonzero((block[:, :w] @ gap[:, :w].T + gap[:, w]) % p == 0)
        for row in range(1, w):
            keep = ((block[i, row:row + w] * gap[k, :w]).sum(axis=1) + gap[k, w + row]) % p == 0
            i, k = i[keep], k[keep]
        for a, b in zip(i + start, k):
            if gap[b, :w].any() and (best is None or max(a, b) + 1 < best[0]):
                best = (max(a, b) + 1, a, b)
    return best


for p, w, trials in ((3329, 1, 400), (31, 4, 200), (101, 3, 200), (3329, 2, 40)):
    root = sqrt(p**w)
    calls, won, control = [], 0, 0
    for run in range(trials):
        most = int(3 * root)
        coins = np.array([values(p, 2 * w - 1, "coin", run, "posts of 1, 2 and 4", free) for free in range(most)])
        found = first_pair(p, w, run, coins, most)
        assert found and two_seeds(p, w, run, coins[found[1]], int(found[2]))
        calls.append(found[0])
        won += found[0] <= root
        drawn = values(p, 2 * w - 1, "shared coin", run)
        late = first_pair(p, w, run, drawn[None, :], int(2 * root))
        control += bool(late) and two_seeds(p, w, run, drawn, int(late[2]))
    print(f"p = {p}, w = {w}: mean calls a side until two seeds: {np.mean(calls) / root:.2f} times the root {root:.0f};",
          f"won within {root:.0f} calls a side: {won} of {trials}, in the control {control}")
    assert 0.7 < np.mean(calls) / root < 1.1 and control <= trials * max(4 / root, 0.02)
print(f"expected factor {sqrt(pi) / 2:.2f}; at p = 3329, w = 21 the root is 2^{21 * log2(3329) / 2:.1f}")
