#!/usr/bin/env python3
# python3 attacks-pingo-split-views.py            (about two minutes)
# Two rules of step 9 of proofs/pingo.md (section 8): the view in the labels of Answer, and the scores in the view.
# Step 9 is played in a prime field of 24 to 40 bits in place of 255, on a relation cut to two equations: a product of
# a value fixed in a leaf with a shared one, and a sent score equal to this product less a shared mask. Weights, two levels of
# folding, the last call, keys, blinds and pads are those of sections 3 and 4. All f cheaters are active, and the
# true total lies outside the window. They show each honest signer other proofs or scores, and search by a tree of
# lists (Wagner, 2002) for a choice under which the hidden piece of each blind cancels. The judge compares what they
# then compute with the key of the honest keeper. The search is measured at several sizes, and its rule is carried to
# 255 bits.
import hashlib
from itertools import combinations
from math import log2

import numpy as np
from sympy import prevprime


def H(p, n, *parts):
    raw = hashlib.shake_256(repr(parts).encode()).digest(32 + 8 * n)
    return raw[:32], [int.from_bytes(raw[32 + 8 * i:40 + 8 * i], "little") % p for i in range(n)]


class Group:
    """T = 2f + 1 signers at the points 1 to T. The places 1 to f are corrupt, and f + 1 is the honest keeper."""

    def __init__(self, f, p, width, seed):
        self.f, self.p, self.S, self.M = f, p, range(1, 2 * f + 2), 2**width
        self.C, self.honest, self.active = tuple(self.S[:f]), self.S[f:], self.S[:f + 1]
        self.sets = {U: (seed, U) for U in combinations(self.S, f)}
        self.pairs = {x: (seed, "pair", x) for x in combinations(self.S, 2)}
        self.phi = {U: [None] + [self.through([(0, 1)] + [(u, 0) for u in U], j) for j in self.S] for U in self.sets}
        self.L = {j: self.through([(i, int(i == j)) for i in self.S], 0) for j in self.S}
        self.window = range(self.M // 4, self.M // 4 + round(0.27 * self.M))

    def through(self, points, at):
        out = 0
        for x, y in points:
            for z, _ in points:
                y = y if z == x else y * (at - z) * pow(x - z, -1, self.p) % self.p
            out += y
        return out % self.p

    def share(self, held, j, n, label, owner=None):
        """The point j (0: the value) of n values drawn over the sets without the owner, from the seeds in 'held'."""
        out = [0] * n
        for U, seed in held.items():
            if j not in U and owner not in U:
                w = self.phi[U][j] if j else 1
                out = [(x + w * y) % self.p for x, y in zip(out, H(self.p, n, seed, label, owner)[1])]
        return out

    def pad(self, held, j, label):
        return sum((1 if sum(x) - j > j else -1) * H(self.p, 1, k, "pad", label)[1][0] for x, k in held.items() if j in x)


def claim(g, o, weights, x):
    """X, Y and Z from the entries (a, psi), kappa, the mask rho and the last mask, as values or as points."""
    (a, psi, kappa, rho, last), (g1, g2) = x, weights
    return [a, 0, 0, last], [g1 * kappa, 0, 0, 0], g1 * psi + g2 * (psi - o - rho)


def prove(g, name, o, x, masks):
    p, v = g.p, [(x[i] + masks[i]) % g.p for i in range(2)]
    h, weights = H(p, 2, "fold", name, o, v)
    X, Y, _ = claim(g, o, weights, x)
    sent = []
    for level in range(2):
        m = len(X) // 2
        at = lambda t: sum((X[i] + t * (X[m + i] - X[i])) * (Y[i] + t * (Y[m + i] - Y[i])) for i in range(m))
        sent += [(at(0) - masks[2 + 2 * level]) % p, (at(2) - masks[3 + 2 * level]) % p]
        h, (t,) = H(p, 1, "fold", level, h, sent[-2:])
        X, Y = ([(u[i] + t * (u[m + i] - u[i])) % p for i in range(m)] for u in (X, Y))
    return tuple(v + sent + [X[0]])


def point(g, name, o, proof, shared):
    """A checker's point of the check value. 'shared' holds its points of six masks, kappa, rho and the last mask."""
    p, half = g.p, (g.p + 1) // 2
    h, weights = H(p, 2, "fold", name, o, list(proof[:2]))
    X, Y, Z = claim(g, o, weights, [proof[i] - shared[i] for i in range(2)] + shared[6:])
    for level in range(2):
        m, (low, high) = len(X) // 2, proof[2 + 2 * level:4 + 2 * level]
        h, (t,) = H(p, 1, "fold", level, h, [low, high])
        at0, at2 = low + shared[2 + 2 * level], high + shared[3 + 2 * level]
        Z = ((t - 1) * (t - 2) * half * at0 - t * (t - 2) * (Z - at0) + t * (t - 1) * half * at2) % p
        X, Y = ([(u[i] + t * (u[m + i] - u[i])) % p for i in range(m)] for u in (X, Y))
    gamma = H(p, 1, "fold", 2, h, proof[6])[1][0]
    return (gamma * (X[0] - proof[6]) + proof[6] * Y[0] - Z) % p


def view(g, scores, proofs, drop):
    vw, weights = H(g.p, len(proofs), "view", None if drop == "scores" else scores, proofs)
    return ("block" if drop == "labels" else vw), weights


def answer(g, j, d, leaves, scores, proofs, own, drop):
    """Step 9 at an honest signer: its message toward the keeper, and the label that it read, or None."""
    keeper = g.f + 1
    if [x[0] for x in proofs] != leaves or (d + sum(scores)) % g.M not in g.window or (j == keeper and (scores[-1], proofs[-1]) != own):
        return None
    held, pairs = {U: s for U, s in g.sets.items() if j not in U}, {x: k for x, k in g.pairs.items() if j in x}
    label, weights = view(g, scores, proofs, drop)
    delta = sum(w * point(g, i, o, x, g.share(held, j, 9, "mask", i)) for w, i, o, x in zip(weights, g.active, scores, proofs))
    key, blind = g.share(held, j, 1, ("key", label), keeper)[0], g.share(held, j, 1, ("blind", label))[0]
    return (g.L[j] * (key + blind * delta) + g.pad(pairs, j, label)) % g.p, label


def join(p, a, b, bound):
    """The pairs whose sum modulo p lies within the bound of zero."""
    order = np.argsort(b)
    wide = np.concatenate([b[order] - p, b[order], b[order] + p])
    lo, hi = np.searchsorted(wide, -a - bound), np.searchsorted(wide, -a + bound, "right")
    left = np.repeat(np.arange(len(a)), hi - lo)
    at = np.arange(len(left)) - np.repeat(np.cumsum(hi - lo) - (hi - lo), hi - lo) + lo[left]
    return a[left] + wide[at], left, order[at % len(b)]


def tree(p, lists, bound, size, keep=None, share=1):
    """Indices such that the values sum to zero modulo p, or None. A list holds values within the bound and their indices.
    Each level but the last cuts the bound so that about 'size' sums stay. At the first level only the sums stay that
    'keep' passes, about this share of them."""
    while len(lists) > 1:
        cut, out = 0 if len(lists) == 2 else int(bound / size / share), []
        for n, ((a, ia), (b, ib)) in enumerate(zip(lists[::2], lists[1::2])):
            s, x, y = join(p, a, b, cut)
            index = [i[x] for i in ia] + [i[y] for i in ib]
            good = keep(index) if keep else slice(None)
            out.append((s[good], [i[good] for i in index]))
        lists, bound, keep, share = out, cut, None, 1
    return [int(i[0]) for i in lists[0][1]] if len(lists[0][0]) else None


def play(f, bits, width, seed, move, size):
    """Gives whether the search found a choice, and whether the cheaters then hold the key of the honest keeper, with the
    rule dropped and under it."""
    g = Group(f, prevprime(2**bits), width, seed)
    p, keeper, rng = g.p, f + 1, np.random.default_rng(seed)
    mine = {U: s for U, s in g.sets.items() if U != g.C}
    pairs = {x: k for x, k in g.pairs.items() if set(x) & set(g.C)}
    values = {i: g.share(g.sets if i == keeper else mine, 0, 9, "mask", i) for i in g.active}
    scores, proofs, true = [], [], 0
    for i in g.active:
        o, (kappa, rho, last) = int(rng.integers(g.M)), values[i][6:]  # the leaf holds the value that forces this score
        x = [(o + rho) * pow(kappa, -1, p) % p, (o + rho) % p, kappa, rho, last]
        scores, proofs, true = scores + [o], proofs + [prove(g, i, o, x, values[i])], true + o
    d, own = (g.window.start - 2 - true) % g.M, (scores[-1], proofs[-1])  # the true total lies two steps below the window
    if move is None:  # no search: all send what step 9 says, on the true scores in the window or on one false list
        def opens(shift, drop):
            listed = [(scores[0] + shift) % g.M] + scores[1:]
            sent = [answer(g, j, d + 4 - shift, [x[0] for x in proofs], listed, proofs, own, drop) for j in g.S]
            return sum(x[0] for x in sent) % p == g.share(g.sets, 0, 1, ("key", sent[0][1]), keeper)[0]
        return [opens(shift, drop) for shift in (0, 4) for drop in (None, "labels", "scores")]
    at = {(i, j): g.share(mine, j, 9, "mask", i) for i in g.C for j in g.S} | {(keeper, c): g.share(mine, c, 9, "mask", keeper) for c in g.C}
    seen = [(0, 0)] + [(c, point(g, keeper, *own, at[keeper, c])) for c in g.C]
    last = {j: g.through(seen, j) for j in g.honest}  # the points of the honest proof follow from f points and zero
    a = {j: g.L[j] * g.phi[g.C][j] % p for j in g.honest}
    delta = lambda j, s, x, w: (sum(u * point(g, i, o, y, at[i, j]) for u, i, o, y in zip(w, g.C, s, x)) + w[-1] * last[j]) % p
    used = g.honest[:2**int(log2(f + 1))]  # a signer past these gets one fixed request, whose term moves the first list
    centred = lambda v, more=0: ((v + more + p // 2) % p - p // 2, [np.arange(len(v))])
    if move == "labels":  # the first cheater's score is false, and each signer gets one of many last values in its proof
        false = [(scores[0] + 4) % g.M] + scores[1:]
        shown = lambda n: (false, [proofs[0][:6] + ((proofs[0][6] + n) % p,)] + proofs[1:])
        term = lambda j, n: a[j] * delta(j, *shown(n), view(g, *shown(n), "labels")[1]) % p
        spare = sum(term(j, 0) for j in g.honest if j not in used) % p
        found = tree(p, [centred(np.array([term(j, n) for n in range(size)]), spare * (j == keeper)) for j in used], p / 2, size)
        asked = {j: shown(n) for j, n in zip(g.honest, (found or []) + [0] * f)}
    else:  # the proofs stay, and each signer gets its own scores of the cheaters, from two lists of two short ones each
        w, false = view(g, scores, proofs, "scores")[1], [(scores[0] + 4) % g.M] + scores[1:f]
        term = lambda j, n, o: a[j] * w[n] * point(g, g.C[n], o, proofs[n], at[g.C[n], j]) % p
        spare = sum(a[j] * w[-1] * last[j] + (j not in used) * sum(term(j, n, o) for n, o in enumerate(false)) for j in g.honest) % p
        short = [centred(np.array([term(j, n, o) for o in range(g.M)]), spare * (j == keeper and n == 0)) for j in used for n in range(f)]
        bound, lists = int(p / 2 * size / g.M**2), []
        for (x, _), (y, _) in zip(short[::2], short[1::2]):
            s, left, right = join(p, x, y, bound)
            lists.append((s, [left, right]))
        inside = lambda index: np.isin((d + own[0] + sum(index)) % g.M, g.window)
        found = tree(p, lists, bound, size, inside, len(g.window) / g.M)
        asked = {j: ((found or [])[f * n:f * n + f] + [own[0]] if j in used else false + [own[0]], proofs) for n, j in enumerate(g.honest)}
    if found is None:
        return False, False, False

    def end(drop):
        sent = {j: answer(g, j, d, [x[0] for x in proofs], *asked[j], own, drop) for j in g.honest}
        label, known = sent[keeper][1], 0  # all that the cheaters can take off the sum of the honest messages
        for j in g.honest:
            lab, w = view(g, *asked[j], drop)
            part = g.share(mine, j, 1, ("key", lab), keeper)[0] + g.share(mine, j, 1, ("blind", lab))[0] * delta(j, *asked[j], w)
            known += g.L[j] * part + g.pad(pairs, j, lab)
        guess = (sum(x[0] for x in sent.values()) - known + g.share(mine, 0, 1, ("key", label), keeper)[0]) % p
        return guess == g.share(g.sets, 0, 1, ("key", label), keeper)[0]
    return True, end(move), end(None)


def table(move, cases, runs):
    for f, bits, width, size in cases:
        out = [play(f, bits, width, s, move, size) for s in range(runs)]
        under = [x[2] for x in out]
        print(f"   f = {f}, {bits} bits, lists of 2^{log2(size):.1f}: found in {sum(x[0] for x in out)} of {runs} runs, key in"
              f" {sum(x[1] for x in out)}; the same choices under the rule give the key in {sum(under)}")
        assert all(x[0] == x[1] for x in out) and not any(under) and runs // 4 <= sum(x[0] for x in out)


seen = np.array([play(3, 30, 6, s, None, 0) for s in range(8)]).sum(0)
print(f"0. With no search, in 8 runs under the rules, without the first and without the second: true scores open the key in {seen[:3]}, false ones in {seen[3:]}")
assert list(seen) == [8, 8, 8, 0, 0, 0]
print("1. The labels of Answer name the block only. With 2^a lists the rule is a size of 2^(bits / (a + 1)) for each list")
table("labels", [(1, n, 6, round(2**(n / 2))) for n in (20, 24)] + [(3, n, 6, round(1.3 * 2**(n / 3))) for n in (24, 30, 36)], 12)
table("labels", [(2, 20, 6, 2**10), (4, 24, 6, round(1.3 * 2**8))], 12)
table("labels", [(7, n, 6, round(1.3 * 2**(n / 4))) for n in (32, 40)], 3)
print("   control, lists of a quarter of the size at f = 3, 30 bits: found in",
      sum(play(3, 30, 6, s, "labels", round(1.3 * 2**8))[0] for s in range(12)), "of 12 runs")
for f, a in ((2, 1), (3, 2), (4, 2), (6, 2), (8, 3)):
    s = 255 / (a + 1)
    print(f"   at 255 bits and f = {f}: one set of 2^{s:.1f} views (two calls each) serves {2**a} lists, with 2^{a + s:.1f} entries in these"
          f" and 2^{log2(2**(a + 1) - 2) + s:.1f} in all lists (scaled)")

print("2. The view lacks the scores. A list that is cut from 2^r choices to 2^s has r - s bits cleared, and the window costs v bits")
print("   where the two lists of a signer meet, so r - v + a s = bits. Here f = 4, and four signers give 8 lists")
size = lambda n, w: 1.3 * 2**((n - 2 * w - log2(round(0.27 * 2**w) / 2**w)) / 3)
table("scores", [(4, n, w, round(size(n, w))) for n, w in ((24, 5), (31, 6), (38, 7))], 12)
print("   control, lists of a quarter of the size at 31 bits: found in", sum(play(4, 31, 6, s, "scores", round(size(31, 6) / 4))[0] for s in range(12)), "of 12 runs")
s = (255 - 52 - log2(2216 / 8192)) / 4
print(f"   at 255 bits and f = 8: eight signers give 16 lists of four short ones, of 2^{s:.1f} entries each, so 2^{4 + s:.1f} in these and"
      f" 2^{log2(30) + s:.1f} in all lists, from 2^{log2(22 + 8 * 8192 / 2216) + s:.1f} sums formed (scaled)")
