#!/usr/bin/env python3
"""The toy of proofs/late-committees.md and its four variants, in the fixed game and in the late game.

Run: python3 adaptive-late-names.py   (about two minutes)

A committee has a label and five parties, which get fresh Shamir shares of s1 over GF(P) at 3 of 5. Two parties are corrupt. In a run each honest party sends each entry x of its
share as x + <a, r>, with r fresh and a of kappa entries. The adversary reads what party 3 sent as its share and joins it to its own two.
In the fixed game it names all labels before its first query and before the first run. In the late game it names each label when it likes.
Real: a key of ML-DSA-65, SHAKE256 as the oracle, and OpenSSL's verifier. Ideal: the dealer that hands the key to each committee.
The line on Grover's search plays no game. It follows the amplitudes on a table of the oracle, and each step takes two queries.
"""
import hashlib
from math import log2
from multiprocessing import get_context

import numpy as np

import _mldsa65 as stock
from _adaptive_plays import Q, at, read, report, the_key


class Game:
    def __init__(g, variant, p, kappa, seed):
        g.variant, g.p, g.kappa, g.rng = variant, p, kappa, np.random.default_rng(seed)
        g.key, g.name, g.v, g.runs = stock.Key(g.rng), g.rng.bytes(16), g.rng.integers(0, p, kappa), 0

    def oracle(g, x):
        b = hashlib.shake_256(g.name + x.to_bytes(8, "little")).digest(12 * g.kappa)
        return [int.from_bytes(b[i:i + 12], "little") % g.p for i in range(0, len(b), 12)]

    def run(g, label):
        """One run of the committee with this label. Returns the shares of the corrupt parties, the messages of the honest ones, and what the variant shows of v."""
        g.runs += 1
        a = np.array(g.oracle(label)) if g.variant == 1 else (np.array(g.oracle(0) if g.variant == 2 else g.v) - label) % g.p
        poly = np.concatenate([[g.key.s1.reshape(-1) % g.p], g.rng.integers(0, g.p, (2, 1280))])
        sent = {i: (at(poly, i, g.p) + g.rng.integers(0, g.p, (1280, g.kappa)) @ a) % g.p for i in (3, 4, 5)}
        return {i: at(poly, i, g.p) for i in (1, 2)}, sent, g.v.copy() if g.variant == 3 else a == 0 if g.variant == 4 else None

    def won(g, view): return the_key(g.key, stock.centre(read(view[0] | {3: view[1][3]}, 0, g.p), g.p))


def search(p, kappa, queries, late, seed):
    """Variant 1. The late adversary names a label whose value is zero, or a new label if it has found none. With no cap it searches until it has one."""
    g, x = Game(1, p, kappa, seed), 0
    while late and x != queries and any(g.oracle(x)):
        x += 1
    return g.won(g.run(x)), x


def name(variant, late, seed):
    """Variants 2 and 3, over GF(q) with twelve entries."""
    g = Game(variant, Q, 12, seed)
    first, second = g.rng.integers(0, Q, (2, 12))
    seen = np.array(g.oracle(0)) if variant == 2 else g.run(first)[2]
    return g.won(g.run(seen if late else second))


def learn(p, kappa, late, seed):
    """Variant 4. The labels (t, ..., t) show each entry of v, and the value P - 1 follows by exclusion. In the fixed game the last label stands before them."""
    g = Game(4, p, kappa, seed)
    last, found, early = g.rng.integers(0, p, kappa), np.full(kappa, p - 1), False
    for t in range(p - 1):
        view = g.run(np.full(kappa, t))
        found[view[2]], early = t, early or g.won(view)
    return early or g.won(g.run(found if late else last)), g.runs


def grover(p, kappa, bits, steps):
    """The chance that so many steps of Grover's search over 2^bits labels end on a label whose value is zero, from the vector of amplitudes."""
    g = Game(1, p, kappa, 0)
    zero, out = np.array([not any(g.oracle(x)) for x in range(1 << bits)]), []
    psi = np.full(1 << bits, 2 ** (-bits / 2))
    for k in range(1, max(steps) + 1):
        psi[zero] *= -1
        psi = 2 * psi.mean() - psi
        out += [(psi[zero] ** 2).sum()] * (k in steps)
    return int(zero.sum()), out


if __name__ == "__main__":
    pool = get_context("fork").Pool(4)
    print("1. a = O(label)")
    eps, good = 257.0 ** -2, True
    for queries, runs in ((1 << 12, 400), (1 << 14, 200), (1 << 16, 100)):
        late, fixed = (sum(w for w, _ in pool.starmap(search, [(257, 2, queries, x, queries + s) for s in range(runs)])) for x in (True, False))
        mean = runs * (1 - (1 - eps) ** (queries + 1))
        print(f"   P = 257, kappa = 2, {queries} queries, {runs} games: the key in {late} late games ({mean:.1f} by the formula) and in {fixed} fixed games ({runs * eps:.3f})")
        good &= abs(late - mean) < 3 * mean ** .5 and fixed == 0
    got = pool.starmap(search, [(Q, 1, None, True, s) for s in range(4)])
    report("event", f"P = q, kappa = 1, late: a search with no cap, 2^{log2(sum(x for _, x in got) / 4):.1f} queries in the mean (q = 2^{log2(Q):.1f})", sum(w for w, _ in got), 4)
    report("control", "P = q, kappa = 1, fixed", sum(w for w, _ in pool.starmap(search, [(Q, 1, None, False, s) for s in range(4)])), 4)
    marked, chance = grover(257, 2, 20, (8, 16, 32))
    print(f"   Grover's search over 2^20 labels, {marked} with the value zero: after 8, 16 and 32 steps the chance is", ", ".join(f"{c:.4f}" for c in chance),
          "against (2k + 1)^2 times their share for k steps,", ", ".join(f"{(2 * k + 1) ** 2 * marked / 2 ** 20:.4f}" for k in (8, 16, 32)))
    good &= all(0.95 < c / ((2 * k + 1) ** 2 * marked / 2 ** 20) <= 1 for k, c in zip((8, 16, 32), chance))
    for variant, text in ((2, "a = O(0) - label"), (3, "a = v - label, with v published in an earlier run")):
        print(f"{variant}. {text}")
        for kind, late in (("event", True), ("control", False)):
            report(kind, f"P = q, kappa = 12 (P^-kappa = 2^{-12 * log2(Q):.0f}), {'late' if late else 'fixed'}", sum(pool.starmap(name, [(variant, late, s) for s in range(20)])), 20)
    print("4. a = v - label, with v secret, where a run shows the places at which v and its label agree")
    for p, kappa in ((257, 32), (3329, 22)):
        for kind, late in (("event", True), ("control", False)):
            got = pool.starmap(learn, [(p, kappa, late, s) for s in range(4)])
            report(kind, f"P = {p}, kappa = {kappa} (2^{-kappa * log2(p):.0f}), {'late' if late else 'fixed'}, {got[0][1] - 1} runs and one more", sum(w for w, _ in got), 4)
    raise SystemExit(not good)
