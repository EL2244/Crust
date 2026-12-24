"""Tarn on a forked chain: one set of nonce pieces answers two challenges.

Run: python3 attacks-tarn-fork.py   (about four minutes)

_tarn.py tells the steps and what is ideal. The fork is granted: it comes after the pieces are dealt, each branch makes
its own checkpoint final, and the adversary chooses which branches an honest party sees. f parties are corrupt, as dealers and as holders.
The move: let both branches answer, take off the pieces of corrupt dealers, and divide z' - r z by c' - r c, where r is
the ratio of the two weights of the honest pieces.
 1. With fixed weights r is 1. It takes 2f - x + 1 shares that answer on both branches, where a branch with that many answers fixes
    all of its shares. So either honest parties see both branches, or one newcomer's key was late (x = 1).
 2. With hashed weights a corrupt leader tries checkpoints for the later branch, after the first has opened the pads, until the m honest
    pieces have one ratio. With one piece for each dealer m is f + 1, and the search runs. A try is one checkpoint, two calls of the hash.
 3. If the ratios agree up to sign, z' - r z = (c' - r c) s modulo 2, which gives nearly all parities of s1 and s2.
 4. With three branches the two later ones meet in a birthday search.
The means at small m check the rules 2^(9 (m - 1)), 2^(8 (m - 1)) and their roots.
The lattice problem that is left after step 3 is not run.
"""
import hashlib
from math import log2, pi, sqrt

import numpy as np

from _moving_key import H, Q, centred, first, at, report, times, turn
from _tarn import Adversary, Party, View, World, faults, open_pads


class Fork:
    def __init__(self, seed, n, drop=(), missing=()):
        f = faults(n)
        self.world = World(seed, drop)
        self.parties, self.sharing = self.world.start(n, missing, range(1, f + 1))
        self.adversary, self.n = Adversary(self.world, self.sharing, self.parties), n
        self.keys = {i: Party(self.world).key() for i in range(1, n + 1)}
        self.honest = [j for j in self.sharing.keys if j > f]

    def branch(self, checkpoint, seen_by):
        """The honest parties that see this branch open the pads and post. The corrupt ones help to open."""
        helpers = [j for j in self.sharing.keys if j in seen_by or self.parties[j].corrupt]
        opened = open_pads(self.sharing, {j: self.parties[j].opening(j, self.sharing) for j in helpers})
        if opened is None:
            return None, []
        posted = [self.parties[j].post(j, self.sharing, checkpoint, opened, self.n, self.keys) for j in seen_by]
        return View(self.world, self.sharing, checkpoint, opened, "A"), posted

    def tries(self, view, tag):
        """Checkpoints with the exponents of the honest pieces' weights, from the commitments that a first branch opened."""
        pieces = self.sharing.pieces()
        digest, places = H(pieces, np.concatenate(view.opened)), [pieces.index(g) for g in self.adversary.honest]
        for k in range(1 << 40):
            checkpoint = b"checkpoint %s block %d" % (tag, k)
            u = self.world.weights(hashlib.shake_256(self.world.pub.tr + b"\0\0" + checkpoint).digest(64), digest, len(pieces))
            yield checkpoint, [u[p] for p in places]

    def grind(self, view, tag, modulus, budget=1 << 40, against=None):
        """The first checkpoint whose ratios agree modulo the modulus, or the best one within the budget."""
        u, best = against or [view.u[g] for g in self.adversary.honest], (0, None)
        for k, (checkpoint, v) in enumerate(self.tries(view, tag), 1):
            r, agree = v[0] - u[0], 1
            while agree < len(u) and (v[agree] - u[agree] - r) % modulus == 0:
                agree += 1
            best = max(best, (agree, checkpoint))
            if agree == len(u) or k == budget:
                return best[1], k, best[0]

    def birthday(self, view, tag):
        seen = {}
        for k, (checkpoint, v) in enumerate(self.tries(view, tag), 1):
            shape = tuple((x - v[0]) % 512 for x in v[1:])
            if shape in seen:
                return seen[shape], checkpoint, k
            seen[shape] = checkpoint

    def key(self, a, b, ratios=range(512)):
        """The judge: the guess equals s1 and signs a message for the stock verifier."""
        guess, shares = self.adversary.two_answers(*a, *b, ratios)
        got = guess is not None and bool((guess == self.world.s1).all()) and self.world.pub.forges(guess, self.world.rng)
        return got, shares


def parities(fork, a, b):
    """The equations modulo 2 on all 15 polynomials. Gives whether the true key meets them, and their rank for each polynomial."""
    adv, pub, both = fork.adversary, fork.world.pub, []
    for view, posted in (a, b):
        z = centred(at(first(adv.points(view, posted), fork.sharing.degree + 1), 0))
        whole = z + sum(turn(y[0], view.u[g]) for g, y in adv.known.items())
        second = view.w - pub.image(whole) + times(view.c, pub.t) - sum(turn(y["second"], view.u[g]) for g, y in adv.known.items())
        both.append(np.concatenate([z, centred(second)]))
    r = b[0].u[adv.honest[0]] - a[0].u[adv.honest[0]]
    seen, factor = (both[1] - turn(both[0], r % 512)) % 2, (b[0].c - turn(a[0].c, r % 512)) % 2
    holds = (times(factor, np.concatenate([fork.world.s1, fork.world.s2])) % 2 == seen).all()
    rows, rank = [int("".join(map(str, np.roll(factor, i))), 2) for i in range(256)], 0
    while rows := [x for x in rows if x]:
        top = rows.pop()
        rows, rank = [x ^ top if x ^ top < x else x for x in rows], rank + 1
    return bool(holds), rank


def mean(name, counts, rule, text):
    m, error = np.mean(counts), np.std(counts) / sqrt(len(counts))
    print(f"{name}: mean {m:,.0f} tries in {len(counts)} searches, 2^{log2(m):.1f}; {text} gives {rule:,.0f}; ratio {m / rule:.2f}, error {error / rule:.2f}, within three errors: {abs(m - rule) < 3 * error}", flush=True)


print("1. Fixed weights")
for n in (4, 7, 25):
    for kind, drop in (("event", ["hashed weights"]), ("control", [])):
        fork = Fork(n, n, drop)
        got, shares = fork.key(fork.branch(b"checkpoint one", fork.honest), fork.branch(b"checkpoint two", fork.honest))
        report(kind, f"N = {n}, {'fixed' if drop else 'hashed'} weights, honest parties see both branches, all 512 ratios tried", got)
for n in (4, 7):
    f = faults(n)
    for kind, drop, missing in (("event", ["hashed weights"], [n]), ("control", [], [n]), ("control", ["hashed weights"], [])):
        fork = Fork(10 + n, n, drop, missing)
        cut = fork.sharing.degree + 1 - f
        a = fork.branch(b"checkpoint one", fork.honest[:cut])
        view = View(fork.world, fork.sharing, b"checkpoint two", a[0].opened, "A")  # The first branch has opened the pads for all.
        b = view, [fork.parties[j].post(j, fork.sharing, view.checkpoint, view.opened, n, fork.keys) for j in fork.honest[cut:]]
        got, shares = fork.key(a, b)
        report(kind, f"N = {n}, {'fixed' if drop else 'hashed'} weights, each honest party on one branch, {len(missing)} key late: "
                     f"{shares} of {fork.sharing.degree + 1} shares answer twice", got)

print("2. Hashed weights, the later branch ground for one ratio")
for n in (4, 7):
    fork = Fork(20 + n, n, ["25 honest pieces"])
    a = fork.branch(b"checkpoint one", fork.honest)
    checkpoint, k, _ = fork.grind(a[0], b"two", 512)
    report("event", f"N = {n}, {len(fork.adversary.honest)} honest pieces, {k:,} tries", fork.key(a, fork.branch(checkpoint, fork.honest))[0])
    fork = Fork(20 + n, n)
    a = fork.branch(b"checkpoint one", fork.honest)
    checkpoint, k, agree = fork.grind(a[0], b"two", 512, 1 << 20)
    report("control", f"N = {n}, {len(fork.adversary.honest)} honest pieces, {k:,} tries make the first {agree} agree", fork.key(a, fork.branch(checkpoint, fork.honest))[0])

print("3. Ratios that agree up to sign")
for n in (4, 7):
    fork = Fork(30 + n, n, ["25 honest pieces"])
    a = fork.branch(b"checkpoint one", fork.honest)
    checkpoint, k, _ = fork.grind(a[0], b"two", 256)
    holds, rank = parities(fork, a, fork.branch(checkpoint, fork.honest))
    report("event", f"N = {n}, {len(fork.adversary.honest)} honest pieces, {k:,} tries: {rank} of 256 parities for each of 15 polynomials", holds, ("true of the key", "false"))
    report("control", f"N = {n}, a checkpoint that was not ground", parities(fork, a, fork.branch(b"checkpoint three", fork.honest))[0], ("true of the key", "false"))

print("4. Three branches")
for n in (7, 10, 13):
    fork = Fork(40 + n, n, ["25 honest pieces"])
    a = fork.branch(b"checkpoint one", fork.honest)
    one, two, k = fork.birthday(a[0], b"later")
    report("event", f"N = {n}, {len(fork.adversary.honest)} honest pieces, {k:,} tries", fork.key(fork.branch(one, fork.honest), fork.branch(two, fork.honest))[0])

print("5. How the searches scale with the number m of honest pieces")
for n, two, parity, three in ((4, 8000, 8000, 0), (7, 40, 100, 1000), (10, 0, 0, 100), (13, 0, 0, 20)):
    fork = Fork(50 + n, n, ["25 honest pieces"])
    view, m = fork.branch(b"checkpoint one", fork.honest)[0], faults(n) + 1
    if two:
        mean(f"m = {m}, one ratio, two branches", [fork.grind(view, b"a%d" % i, 512)[1] for i in range(two)], 2 ** (9 * (m - 1)), "2^(9 (m - 1))")
        mean(f"m = {m}, up to sign, two branches", [fork.grind(view, b"b%d" % i, 256)[1] for i in range(parity)], 2 ** (8 * (m - 1)), "2^(8 (m - 1))")
    if three:
        mean(f"m = {m}, one ratio, three branches", [fork.birthday(view, b"c%d" % i)[2] for i in range(three)], sqrt(pi / 2 * 2 ** (9 * (m - 1))), "1.25 2^(4.5 (m - 1))")
