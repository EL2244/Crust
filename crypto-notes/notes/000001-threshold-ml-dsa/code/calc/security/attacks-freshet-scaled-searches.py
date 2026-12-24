"""Freshet: two searches over blocks, played on cut spaces. Run: python3 attacks-freshet-scaled-searches.py

1. A salt known ahead. The form without the first lock fixes the salt beside w1 in the table. The leader hashes two
families of blocks until two give one challenge, has the first finalized, and reuses the response for the second.
Key, nonce and signature have the sizes of ML-DSA-65, but signer and verifier draw the challenge from b bits of the
commitment hash in place of about 225. A block costs two hash calls. Controls: under the lock the leader searches on a
guess of the salt, and once the salt is open it tries four times as many blocks on the one challenge that was answered.
2. Three blocks on a line. With two multipliers in a field of p elements, the leader hashes blocks until three pairs
of multipliers lie on a line. For even f, party 2f + 1 votes on the first, and two sets of f parties that are
closed under i -> 2f + 1 - i vote on the others. The salt of the first opens.
The field has 2^207 elements in the design. Controls: three blocks off a line, and all splits of votes at N = 7.
Ideal parts: a dealer of key, nonces and locks, and identity signatures. Part 1 runs at N = 7 with no second lock,
pads, packing or shift, and leaves out views whose hints do not fit.
"""
import hashlib
import itertools
import math
import random

import numpy as np

import _mldsa65 as ml
from _mldsa65 import Q, centre, interpolate, lagrange, report

N, F, T = 7, 2, 5
stock_ball = ml.sample_in_ball


def H(*parts, n=32):
    return hashlib.shake_256(repr(parts).encode()).digest(n)


class Lock:
    """Three polynomials of degree 2f in X and f in Y over F_p. Party i holds rows and columns, and votes once."""

    def __init__(self, p, rng, f=F):
        self.p, self.f, self.t, self.voted = p, f, 2 * f + 1, {}
        self.c = [[[rng.randrange(p) for _ in range(f + 1)] for _ in range(self.t)] for _ in range(3)]

    def alpha(self, block):
        h = H("multipliers", block)
        return 1, int.from_bytes(h[:16], "big") % self.p, int.from_bytes(h[16:], "big") % self.p

    def row(self, k, x):
        return [sum(self.c[k][a][e] * pow(x, a, self.p) for a in range(self.t)) % self.p for e in range(self.f + 1)]

    def mixed(self, block, x):
        return [sum(w * self.row(k, x)[e] for k, w in enumerate(self.alpha(block))) % self.p for e in range(self.f + 1)]

    def vote(self, i, block):
        return self.mixed(block, i) if self.voted.setdefault(i, block) == block else None


# Part 1.
def cut_to(bits):
    ml.sample_in_ball = lambda ct: stock_ball(cut(ct, bits).to_bytes(8, "big"))


def cut(ct, bits):
    return int.from_bytes(ct[:8], "big") >> (64 - bits)


class View:
    """One view. Shares of s1 and y have degree f. A party answers the one block that T votes have notarized."""

    def __init__(self, seed, locked):
        rng = np.random.default_rng(seed)
        gauss = lambda dev, rows: np.rint(rng.normal(0, dev * math.sqrt(F + 1), (rows, 256))).astype(np.int64)
        self.key = ml.Key(rng, gauss(90.5, 5), gauss(40.5, 6))
        y = gauss(8009, 5)
        self.w1 = ml.high(ml.apply(self.key.A, y) + gauss(2144, 6))
        spread = lambda x: [x % Q] + [rng.integers(0, Q, x.shape) for _ in range(F)]
        at = lambda c, i: sum(v * pow(i, d, Q) % Q for d, v in enumerate(c)) % Q
        s, y = spread(self.key.s1), spread(y)
        self.shares = {i: (at(y, i), at(s, i)) for i in range(1, N + 1)}
        self.lock, self.locked, self.fixed = Lock(2 ** 127 - 1, random.Random(seed)), locked, H("salt", seed, n=48)
        self.tail = ml.pack(self.w1, 4)
        self.head = hashlib.shake_256(ml.shake256(self.key.pk, 64) + b"\0\0")

    def hashed(self, salt, block):
        mu = self.head.copy()
        mu.update(salt + block)
        return hashlib.shake_256(mu.digest(64) + self.tail).digest(48)

    def finalize(self, block):
        rows = {i: self.lock.vote(i, block) for i in range(1, T + 1)}
        w = lagrange(list(rows), 0, self.lock.p)
        phi = [sum(a * row[e] for a, row in zip(w, rows.values())) % self.lock.p for e in range(F + 1)]
        salt = H("salt", block, phi, n=48) if self.locked else self.fixed
        ct = self.hashed(salt, block)
        c = ml.sample_in_ball(ct)
        z = interpolate([1, 2, 3], [(y + ml.mul(c, s)) % Q for y, s in map(self.shares.get, (1, 2, 3))], 0)
        return salt, ml.finish(self.key.A, self.key.t1, self.w1, ct, c, centre(z))


def birthday(view, salt, bits):
    """Two blocks, one of each family, with one cut challenge under this salt, and the number of blocks hashed."""
    seen = ({}, {})
    for n in itertools.count():
        side, block = n & 1, b"%d pays %d" % (n & 1, n)
        c = cut(view.hashed(salt, block), bits)
        if c in seen[1 - side]:
            return (seen[0][c], block, n + 1) if side else (block, seen[1][c], n + 1)
        seen[side][c] = block


def reuse(view, sig, salt, block):
    return ml.verify(view.key.pk, salt + block, view.hashed(salt, block) + sig[48:])


def known_salt(bits, runs):
    cut_to(bits)
    counts, forged, guessed, late, seed = [], 0, 0, 0, 0
    while len(counts) < runs:
        seed += 1
        view = View(seed, False)
        voted, other, n = birthday(view, view.fixed, bits)
        salt, sig = view.finalize(voted)
        locked = View(seed, True)
        voted2, other2, _ = birthday(locked, bytes(48), bits)
        salt2, sig2 = locked.finalize(voted2)
        if sig is None or sig2 is None:
            continue  # too many hints, since this dealer picks no shift
        assert ml.verify(view.key.pk, salt + voted, sig) and ml.verify(locked.key.pk, salt2 + voted2, sig2)
        counts.append(n)
        forged += reuse(view, sig, salt, other)
        guessed += reuse(locked, sig2, salt2, other2) or reuse(locked, sig2, bytes(48), other2)
        hits = (b for b in (b"1 pays %d" % k for k in range(4 * n)) if cut(locked.hashed(salt2, b), bits) == cut(sig2, bits))
        late += any(reuse(locked, sig2, salt2, b) for b in hits)
    mean = sum(counts) / runs
    text = f"b = {bits}: mean 2^{math.log2(mean):.1f} blocks, {mean / 2 ** (bits / 2):.2f} times 2^(b/2), due 1.77; {forged} of {runs}"
    report("event", "salt known ahead, " + text, forged == runs, ("forged", "not forged"))
    report("control", f"salt under the lock, b = {bits}: search on a guess, {guessed} of {runs}", guessed, ("forged", "not forged"))
    report("control", f"salt under the lock, b = {bits}: search after it opens, {late} of {runs}", late, ("forged", "not forged"))


def count_alone(bits, runs):
    """The search with no signature, on many salts. The mean is due at sqrt(pi) 2^(b/2)."""
    view = View(0, False)
    ratio = sum(birthday(view, H("other", k, n=48), bits)[2] for k in range(runs)) / runs / 2 ** (bits / 2)
    report("event", f"the count alone, b = {bits}: {ratio:.2f} times 2^(b/2) in {runs} runs", abs(ratio - 1.77) < 0.1, ("as due", "off"))


# Part 2.
def on_a_line(lock):
    """The first three hashed blocks whose multipliers lie on a line, and the number of blocks hashed."""
    points = []
    for n in itertools.count():
        _, x, y = lock.alpha(n)
        slopes = {}
        for m, (a, b) in enumerate(points):
            slope = (y - b) * pow(x - a, -1, lock.p) % lock.p if x != a else None
            if slope in slopes:
                return (slopes[slope], m, n), n + 1
            slopes[slope] = m
        points.append((x, y))


def reads(lock, votes, block):
    """The best linear attack: phi of the block, if the corrupt rows and columns and the votes fix it."""
    p, F, T, known = lock.p, lock.f, lock.t, []
    form = lambda alpha, x, ys: [w * pow(x, a, p) * y % p for w in alpha for a in range(T) for y in ys]
    unit = lambda k, n: [int(j == k) for j in range(n)]

    def reduce(row):
        for pivot, other in known:
            row = [(a - row[pivot] * b) % p for a, b in zip(row, other)]
        return row

    def learn(row):
        row = reduce(row)
        pivot = next((j for j, a in enumerate(row[:-1]) if a), None)
        if pivot is not None:
            known.append((pivot, [a * pow(row[pivot], -1, p) % p for a in row]))

    for i, k in itertools.product(range(T + 1, T + F + 1), range(3)):
        for e in range(F + 1):
            learn(form(unit(k, 3), i, unit(e, F + 1)) + [lock.row(k, i)[e]])
        for x in range(1, T + 1):
            powers = [pow(i, e, p) for e in range(F + 1)]
            learn(form(unit(k, 3), x, powers) + [sum(a * b for a, b in zip(lock.row(k, x), powers)) % p])
    for i, (voted, row) in votes.items():
        for e in range(F + 1):
            learn(form(lock.alpha(voted), i, unit(e, F + 1)) + [row[e]])
    rows = [reduce(form(lock.alpha(block), 0, unit(e, F + 1)) + [0]) for e in range(F + 1)]
    return None if any(any(row[:-1]) for row in rows) else [-row[-1] % p for row in rows]


def opens(lock, choice, block):
    """Each honest party votes on the block that choice names. True if the attack gives the true phi of the block."""
    lock.voted = {}
    return reads(lock, {i: (m, lock.vote(i, m)) for i, m in choice.items()}, block) == lock.mixed(block, 0)


def lock_for(p, seed, f):
    lock = Lock(p, random.Random(seed), f)
    alpha = lock.alpha
    lock.alpha = lambda block: alpha((seed, block))
    return lock


def three_blocks(p, f, runs):
    counts, opened, control = [], 0, 0
    for seed in range(runs):
        lock = lock_for(p, seed, f)
        blocks, n = on_a_line(lock)
        counts.append(n)
        split = lambda a, b, c: {i: a if i == 2 * f + 1 else b if min(i, 2 * f + 1 - i) <= f // 2 else c for i in range(1, 2 * f + 2)}
        opened += opens(lock, split(*blocks), blocks[0])
        control += opens(lock, split(n, n + 1, n + 2), n)
    mean, due = sum(counts) / runs, (6 * p) ** (1 / 3)
    text = f"p near 2^{math.log2(p):.0f}: mean {mean:.0f} blocks, {mean / due:.2f} times (6p)^(1/3); {opened} of {runs}"
    report("event", f"N = {3 * f + 1}, three blocks on a line, {text}", opened == runs, ("opens at one honest vote", "closed"))
    report("control", f"N = {3 * f + 1}, three blocks off a line: {control} of {runs}", control, ("opens", "closed"))
    return mean / due


def all_splits(p, runs):
    """All ways of five honest parties to vote on three blocks on a line or to wait, with at most f on the first."""
    early, live, total = 0, 0, 0
    for seed in range(runs):
        lock = lock_for(p, seed, F)
        blocks, _ = on_a_line(lock)
        for pick in itertools.product((None, *blocks), repeat=T):
            if pick.count(blocks[0]) <= F:
                got = opens(lock, {i: m for i, m in enumerate(pick, 1) if m is not None}, blocks[0])
                signers = F + sum(lock.vote(i, blocks[0]) is not None for i in range(1, T + 1))
                total, early, live = total + 1, early + got, live + (got and signers >= T)
    text = f"N = 7, all {total} splits on a line: {early} open early, of which {live} can still get {T} signatures"
    report("control", text, live or not early, ("notarized", "never notarized"))


for bits, runs in ((24, 40), (28, 20), (32, 10)):
    known_salt(bits, runs)
count_alone(12, 3000)
count_alone(18, 1000)
full = math.log2(math.comb(256, 49)) + 49
print(f"at the full {full:.1f} bits: about 2^{full / 2 + math.log2(math.pi) / 2:.1f} blocks")
ratio = [three_blocks(p, 2, 40) for p in (262139, 16777213, 1073741789)]
three_blocks(16777213, 4, 10)
all_splits(16777213, 2)
print(f"at p = q^9: about 2^{math.log2(6 * Q ** 9) / 3 + math.log2(sum(ratio) / 3):.0f} blocks")
