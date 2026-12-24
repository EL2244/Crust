#!/usr/bin/env python3
"""Readers that move and readers that stay, against refreshes of a key in short pieces and in Shamir shares (proofs/refresh-short-shares.md).

Run: python3 adaptive-rime-refresh-readers.py   (about two minutes on four cores)

Five parties hold the ten pieces of Rime at 3 of 5: one piece for each pair of parties, uniform in [-4, 4] and held by the other three. In each epoch the reader gets the stores
of one or two parties, and then an ideal dealer refreshes all stores. One reader keeps the exact chance of each value of each coordinate, and the other averages the sums that it sees.
Once a reader expects under 0.7 errors among the 1,280 surest of the 2,816, it solves A s1 + s2 = t for the rest and tests the result on t. It tries at steps of 2.5% in the count of epochs
(25% if it averages), so the epochs lie a little above those of Table 1. Real: the sizes of ML-DSA-65, the stores and OpenSSL's verifier. Ideal: the dealer and the erasure of old stores.
"""
from itertools import combinations
from multiprocessing import get_context

import numpy as np

import _mldsa65 as stock
from _adaptive_plays import Q, read, the_key

PARTIES, D1, D = range(1, 6), 1280, 2816
SETS = list(combinations(PARTIES, 2))
FLAT = np.ones(9) / 9
BELL = np.exp(-np.arange(-34, 35) ** 2 / (40 / 3))      # the variance of a flat piece, 20/3
BELL /= BELL.sum()
VALUES = np.arange(-40, 41)


def power(p, m): return np.array([1.0]) if m == 0 else np.convolve(p, power(p, m - 1))


def mass(p, x):
    """The mass of the centred distribution p at x, and 0 outside its range."""
    i = x + len(p) // 2
    return np.where((i >= 0) & (i < len(p)), p[np.clip(i, 0, len(p) - 1)], 0)


def split(total, p, rng):
    """Ten independent values of distribution p for each coordinate, given their sum."""
    out, rest, x = {}, total.copy(), np.arange(len(p)) - len(p) // 2
    for k, U in enumerate(SETS[:-1]):
        w = np.cumsum(p * mass(power(p, 9 - k), rest[:, None] - x), 1)
        out[U] = x[(w < rng.random(D)[:, None] * w[:, -1:]).sum(1)]
        rest -= out[U]
    return out | {SETS[-1]: rest}


class Group:
    def __init__(g, refresh, seed):
        g.rng, g.refresh = np.random.default_rng(seed), refresh
        g.pieces = {U: g.rng.integers(-4, 5, D) for U in SETS}
        g.s = sum(g.pieces.values())
        g.key = stock.Key(g.rng, g.s[:D1].reshape(5, 256), g.s[D1:].reshape(6, 256))
        g.next() if "shamir" in refresh else None

    def store(g, i): return {i: g.shares[i]} if "shamir" in g.refresh else {U: x.copy() for U, x in g.pieces.items() if i not in U}

    def next(g):
        if g.refresh == "fresh":
            g.pieces = split(g.s, FLAT, g.rng)
        elif "shamir" in g.refresh:      # in the short form the weighted share of party 3, in the set of parties 1 to 3, lies in [-4, 4]
            third = g.rng.integers(-4, 5, D) * pow(stock.lagrange([1, 2, 3], 0)[2], -1, Q) if g.refresh == "short shamir" else g.rng.integers(0, Q, D)
            fixed = {0: g.s % Q, 3: third % Q, 4: g.rng.integers(0, Q, D)}
            g.shares = {i: read(fixed, i) for i in PARTIES}
        else:
            for U, x in split(np.zeros(D, dtype=np.int64), FLAT if g.refresh == "flat zero" else BELL, g.rng).items():
                g.pieces[U] = g.pieces[U] + x


class Reader:
    """It knows the public key, t and the kind of refresh."""

    def __init__(r, refresh, averages, A, t):
        polys, gap = stock.intt(A), np.arange(256)[:, None] - np.arange(256)
        r.matrix = np.block([[np.where(gap >= 0, p[gap % 256], -p[gap % 256] % Q) for p in row] for row in polys])
        r.refresh, r.t, r.last, r.prior = refresh, t.reshape(-1), None, np.log(mass(power(FLAT, 10), VALUES))
        r.log, r.averages, r.sum, r.views = np.tile(r.prior, (D, 1)), averages, np.zeros(D), 0

    def add(r, chance):
        with np.errstate(divide="ignore"):
            r.log += np.log(chance)

    def see(r, now):
        if r.averages:      # the sum of the pieces, nine tenths of s in the mean if they are fresh, or the weighted shares for a set of three that holds the parties read
            part, seen = 0.9, sum(now.values())
            if "shamir" in r.refresh:
                places = sorted(now) + [min(set(PARTIES) - set(now))]
                part, seen = 1, stock.centre(sum(w * now[i] % Q for w, i in zip(stock.lagrange(places, 0), places[:-1])))
            r.sum, r.views = r.sum + seen, r.views + 1
            r.log = r.prior - (VALUES - np.clip(r.sum / r.views / part, -45, 45)[:, None]) ** 2 * r.views * part / (40 / 3)
        elif r.refresh == "fresh" or r.last is None:
            r.add(mass(power(FLAT, 10 - len(now)), VALUES - sum(now.values())[:, None]) / np.exp(r.prior))
        elif now.keys() != r.last.keys():      # U was hidden and now shows, and V is hidden now: the old pieces and the new U sum to s + step of U, and the two steps have a known sum
            (U,), (V,) = now.keys() - r.last.keys(), r.last.keys() - now.keys()
            step = (sum(r.last.values()) + now[U])[:, None] - VALUES
            both = -sum(now[W] - r.last[W] for W in now if W != U)[:, None]
            p = FLAT if r.refresh == "flat zero" else BELL
            r.add(mass(p, step) * mass(p, both - step))
        r.last = now

    def solve(r, always=False):
        top = r.log.max(1, keepdims=True)
        wrong = 1 - 1 / np.exp(r.log - top).sum(1)
        sure = np.argsort(wrong, kind="stable")[:D1]
        if wrong[sure].sum() > 0.7 and not always:
            return None
        best, s1 = VALUES[r.log.argmax(1)], np.zeros(D1, dtype=np.int64)
        one, two = sure[sure < D1], sure[sure >= D1] - D1
        s1[one] = best[one]
        rest = np.setdiff1d(np.arange(D1), one)
        x, _ = stock.solve(r.matrix[np.ix_(two, rest)], (r.t[two] - best[D1 + two] - r.matrix[two] @ s1) % Q)
        if x is None:
            return None
        s1[rest] = stock.centre(x)
        return s1 if np.abs(s1).max() <= 40 and np.abs(stock.centre(r.t - r.matrix @ s1)).max() <= 40 else None


def run(refresh, who, averages, most, seed):
    """The epoch in which the reader finds the key, or None."""
    g = Group(refresh, seed)
    r, rng, wait = Reader(refresh, averages, g.key.A, g.key.t), np.random.default_rng(seed + 1000), 0
    for e in range(1, most + 1):
        place = {"two, drawn anew": SETS[rng.integers(10)], "two, in turns": SETS[e % 2], "two, the same": SETS[0], "one, the same": (1,)}[who]
        r.see({k: x for i in place for k, x in g.store(i).items()})
        if e >= wait or e == most:
            s1 = r.solve(e == most)
            if s1 is not None:
                return e if the_key(g.key, s1) else None
            wait = e + 1 + e // (4 if averages else 40)
        g.next()


if __name__ == "__main__":
    rows = (("event", "fresh", "two, drawn anew", False, 40), ("event", "fresh", "two, the same", False, 40), ("event", "fresh", "one, the same", False, 1500),
            ("event", "flat zero", "two, in turns", False, 40), ("event", "flat zero", "two, drawn anew", False, 40), ("event", "bell zero", "two, in turns", False, 300),
            ("event", "fresh", "two, the same", True, 600), ("control", "flat zero", "two, the same", True, 600), ("control", "bell zero", "two, the same", True, 600),
            ("event", "short shamir", "two, the same", True, 600), ("control", "shamir", "two, the same", True, 600), ("control", "shamir", "two, drawn anew", True, 600))
    words = {"fresh": "fresh pieces with the same sum", "flat zero": "a sharing of zero in [-4, 4] is added", "bell zero": "a Gaussian sharing of zero of the same variance is added",
             "shamir": "fresh Shamir shares modulo q", "short shamir": "fresh Shamir shares, with a third weighted share that is short"}
    good = True
    with get_context("fork").Pool(4) as pool:
        for kind, refresh, who, averages, most in rows:
            runs = 4 if averages else 9
            got = sorted(e for e in pool.starmap(run, [(refresh, who, averages, most, s) for s in range(runs)], 1) if e)
            print(f"{kind:7} | {words[refresh]}; parties read: {who}; {'average' if averages else 'exact chances'} | the key in {len(got)} of {runs} runs of up to {most} epochs" + (f", at epochs {got[0]} to {got[-1]}, median {got[len(got) // 2]}" if got else ""), flush=True)
            good &= len(got) == (runs if kind == "event" else 0)
    raise SystemExit(not good)
