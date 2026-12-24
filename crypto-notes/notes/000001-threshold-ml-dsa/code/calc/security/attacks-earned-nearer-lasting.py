#!/usr/bin/env python3
"""What the lasting seed of one holder opens beside a recording and sixteen stores, at 17 of 25 (proofs/rime-earned-nearer.md, chained seeds).
Run: python3 attacks-earned-nearer-lasting.py      (about two minutes)

The seed opens the boxes for its party. On a chain these give the seed of each inner group that holds the party and has another
dealer. With no chain they give the seeds of the inner sets of h with another dealer, and a root opens if all its seeds do.
Part 1 counts over all sets of nine holders. Part 2 reads the linear Gaussian model of proofs/glaze-group-keys.md: the cheaters
are handed the key less the rests of some sets of signers, and mix these differences so that the copies that they lack weigh
least. It leaves out the sets whose rests read a hidden copy of a set with a cheater, so its figures bound the hidden variance
from above. Part 3 counts releases on a model in which each one shows the sum of the honest nonces and shifts on the scored rows."""
import importlib
import sys
from fractions import Fraction
from itertools import combinations
from math import comb, erf, gcd, log2, sqrt
from pathlib import Path

import numpy as np
from numba import njit

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "variants"))
_out = importlib.import_module("_earned_larger_groups")._out      # the member that a group sends out

N, T, M = 25, 17, 9
checks = []
def check(name, holds): checks.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)


@njit
def size(x):
    s = 0
    while x: x &= x - 1; s += 1
    return s


@njit
def dealers():
    """The dealer of each group of up to nine on the chain, and of each set of two to five with no chain: the member of rank x mod h of the set at place x."""
    chain, flat = np.full(1 << N, -1, np.int8), np.full(1 << N, -1, np.int8)
    for i in range(N): chain[1 << i] = i
    for g in range(1, 1 << N):
        s = size(g)
        if 2 <= s <= M: chain[g] = chain[g ^ 1 << _out(g, s, N)]
    for h in range(2, 6):
        g, x = np.arange(h), 0
        while True:
            mask = 0
            for a in g: mask |= 1 << a
            flat[mask] = g[x % h]; x += 1; i = h - 1
            while i >= 0 and g[i] == N - h + i: i -= 1
            if i < 0: break
            g[i] += 1
            for j in range(i + 1, h): g[j] = g[j - 1] + 1
    return chain, flat


@njit
def counts(chain, flat):
    """By h and party: the sets of holders in which some link opens and all links open, on the chain and with none, and the inner groups that the party deals."""
    some, every, dealt = np.zeros((2, M + 1, N), np.int64), np.zeros((2, M + 1, N), np.int64), np.zeros((M + 1, N), np.int64)
    reach, own, H = np.zeros((2, M + 1, N), np.int64), np.zeros((M + 1, N), np.int64), (1 << M) - 1
    while H < 1 << N:
        reach[:] = 0; own[:] = 0; g = H
        while g:
            s = size(g)
            if s > 1:
                reach[0, s, chain[g]] |= g; own[s, chain[g]] += 1
                if s <= 5: reach[1, s, flat[g]] |= g
            g = (g - 1) & H
        for i in range(N):
            if H >> i & 1:
                for h in range(2, M + 1):
                    reach[0, h, i] |= reach[0, h - 1, i]; own[h, i] += own[h - 1, i]; dealt[h, i] += own[h, i]
                    for k in range(2):
                        some[k, h, i] += (reach[k, h, i] | 1 << i) != H; every[k, h, i] += reach[k, h, i] == 0
        low = H & -H; up = H + low; H = ((up ^ H) >> 2) // low | up
    return some, every, dealt


class Class:
    """A class of the specification: the size of a group, the variances of copies and the entries gamma by size of set."""
    def __init__(c, h, alpha, gamma):
        c.h, c.alpha, c.w = h, dict(enumerate(alpha, 1)), {}
        kappa = {z: 1 if z <= h else h // gcd(z, h) for z in c.alpha}
        for s, g in gamma.items():
            w = {(2, 2): Fraction(g[0], 2**24), (3, 2): Fraction(g[1], 2**24), (3, 3): Fraction(g[2], 2**24)}
            left = {t: Fraction(1, t) - sum(x * comb(t - 1, j - 1) * comb(M - t, z - j) for (z, j), x in w.items()) for t in range(s - T + 1, M + 1)}
            for z in range(1, N - s + 2):
                w[z, 1] = left[M - z + 1] / kappa[z]
                for t in left: left[t] -= w[z, 1] * kappa[z] * comb(M - t, z - 1)
            assert not any(left.values())
            c.w[s] = w
        # Copies and views on the places 0 to 8 of the holders: windows read only the order of the members.
        c.copies = [(Z, W) for z in c.alpha for Z in combinations(range(M), z) for W in c.windows(Z)]
        c.views = [(s, A) for s in gamma for t in range(s - T + 1, M + 1) if t == s - T + 1 or M - t < h - 1 for A in combinations(range(M), t)]
        weight = lambda s, A, Z, W: len(A & set(W)) * float(c.w[s].get((len(Z), len(A & set(Z))), 0))
        c.m = np.array([[weight(s, set(A), Z, W) * c.alpha[len(Z)] ** .5 for Z, W in c.copies] for s, A in c.views])
        c.few = np.array([len(A) == s - T + 1 for s, A in c.views])

    def windows(c, Z):
        d = gcd(len(Z), c.h)
        return [Z] if len(Z) <= c.h else [tuple(sorted(Z[(w * d + x) % len(Z)] for x in range(c.h))) for w in range(len(Z) // d)]

    def left(c, hidden, views, noise=1e-11):
        """The least variance of a mix of differences whose weights sum to 1, over the squared width."""
        b = c.m[views][:, hidden]
        return 1 / np.linalg.solve(b @ b.T + np.diag(noise * np.ones(len(b))), np.ones(len(b))).sum()


SIX = Class(6, (57.93, 149.6, 543.1, 1238, 1514, 1198, 3823, 564.9, 47.08), {17: (69041, 5481, 5952), 18: (75811, 7332, 5928), 19: (81861, 9287, 6007), 21: (91798, 13504, 6473), 25: (103021, 0, 8637)})
FIVE = Class(5, (79.95, 175.5, 644.2, 1251, 1399, 5594, 2797, 799.1, 99.89), {17: (79095, 6158, 6771), 18: (85437, 7968, 6697), 19: (91080, 9883, 6729), 21: (100270, 14031, 7110), 25: (110259, 0, 9142)})
ROWS = {17: (10596, 38619, 41, 102), 18: (11220, 40891, 41, 26), 19: (13057, 47371, 34, 16), 21: (15990, 52358, 34, 12), 25: (19036, 62331, 34, 10)}      # bA, bB, m and D of a menu for these five sizes

if __name__ == "__main__":
    chain, flat = dealers()
    some, every, dealt = counts(chain, flat)
    pairs = N * comb(N - 1, M - 1)
    print("1. h | on the chain, over all pairs of a holder and its set: some link opens; all links open (sets for a party, least and most); inner groups with another dealer | with no chain: the first two")
    for h in range(2, M + 1):
        inner = sum(comb(M - 1, z - 1) for z in range(2, h + 1))
        line = lambda k: "%.1f%%; %.3f%% (%d to %d)" % (100 * some[k, h].sum() / pairs, 100 * every[k, h].sum() / pairs, every[k, h].min(), every[k, h].max())
        print("   %d | %s; %.3f | %s" % (h, line(0), 1 - dealt[h].sum() / inner / pairs, line(1) if h <= 5 else "no class"))
    check("on the chain each party has 495 such sets at each h, the choices of eight among the twelve parties before it", (every[0, 2:] == comb(12, 8)).all())
    print("2. hidden variance over the squared width, on 200 drawn pairs of a holder and its set: median; largest")
    rng, mask, rows = np.random.default_rng(1), lambda H, G: sum(1 << int(H[a]) for a in G), {}
    drawn = [(np.sort(x[:M]), int(rng.integers(M))) for x in (rng.permutation(N) for _ in range(200))]
    def opens(c, H, i, W, how):
        if how == "own seed": return chain[mask(H, W)] == H[i]
        if i not in W or len(W) == 1: return False
        if how == "chain": return chain[mask(H, W)] != H[i]
        return all(flat[mask(H, W + G)] != H[i] for G in combinations([a for a in range(M) if a not in W], c.h - len(W)))
    for name, c, how in (("groups of six on the chain", SIX, "chain"), ("groups of five on the chain", FIVE, "chain"), ("groups of five with no chain", FIVE, "flat"), ("groups of six, the own seed in place of the lasting one", SIX, "own seed")):
        hidden = [np.array([not opens(c, H, i, W, how) for _, W in c.copies]) for H, i in drawn]
        rows[name] = [np.array([c.left(x, v) for x in hidden]) for v in (c.few, c.few | True)]
        print("   %s | the %d sets with all cheaters: %.3f; %.3f | %d sets: %.3f; %.3f" % (name, c.few.sum(), *(f(rows[name][0]) for f in (np.median, max)), len(c.views), *(f(rows[name][1]) for f in (np.median, max))))
    whole = [c.left(np.ones(len(c.copies), bool), c.few | True) for c in (SIX, FIVE)]
    budget = [sum(1 / c.alpha[len(Z)] for Z, _ in c.copies) for c in (SIX, FIVE)]
    check("control: with no seed the hidden variance is %.4f and %.4f, one over the budget" % tuple(whole), all(abs(x * y - 1) < 1e-6 for x, y in zip(whole, budget)))
    check("on the chain a lasting seed leaves under a fiftieth of it in the median on groups of six, on the larger list of sets, and less than with no chain on groups of five", np.median(rows["groups of six on the chain"][1]) < .02 and np.median(rows["groups of five on the chain"][1]) < np.median(rows["groups of five with no chain"][1]))
    print("3. a regression on releases of a menu for 17 to 25 signers, weighted by place and spread evenly over the 256 sets: drawn pairs in which all 1,792 values of the scored rows round right with chance over 1/2")
    per = np.array([len(A) / 59 / ((1 - ROWS[s][2] / 256) * ROWS[s][0] + ROWS[s][2] / 256 * ROWS[s][1]) * 2.**40 / .45**2 for s, A in SIX.views])[SIX.few]
    most = 44 - log2(sum(comb(8, s - 17) * ROWS[s][3] for s in ROWS) / 256)
    hidden = [np.array([not opens(SIX, H, i, W, "chain") for _, W in SIX.copies]) for H, i in drawn]
    right = lambda x, e: erf(.5 / sqrt(2 * SIX.left(x, SIX.few, per * 256 / 2**e) * .45**2)) ** 1792 > .5
    print("   " + "; ".join("2^%.1f releases: %d of 200" % (e, sum(right(x, e) for x in hidden)) for e in (35, 37, 39, most)) + ", where 2^44 attempts of each holder buy the last count; with no seed: %d" % right(hidden[0] | True, most))
    print("%d of %d checks hold" % (sum(checks), len(checks)))
    sys.exit(0 if all(checks) else 1)
