"""Unaided Gyre on long-term MAC keys with no dealer: two keys of one party give s1.

Run: python3 attacks-gyre-unlinked-mac-keys.py
Models: this design at ML-DSA-65's sizes, for 3 of 5. Setup and preprocessing are ideal boxes. A MAC key has
2,816 elements of a field of degree six over Z_q. It meets only factors in Z_q, so it is held as six lines of 2,816 residues.
Setup. For each pair i, j the box splits the product of i's key with the conjugate of j's scaled key share (8 s1, -16 s2) into a
part for j and a part for i. Preprocessing. The box draws xi, the masks and x, gives out w1 and additive shares, and splits the
inner product of i's key with j's shares in the same way. Online, j sends its shares of psi and psi' and, to i, its part of the
tag plus its part of the product read at c. Party i adds its own parts and compares with its key times the shares.
The rule: a party uses one key in both boxes. A dealer enforces it, and without one each party hands its key to each box.
The move: party 1 hands in two keys. It adds its parts to each tag and subtracts the second key times the shares. What is left,
summed over the signers, is the inner product of the difference of its keys with (8 c s1, -16 c s2). It puts s2 = t - A s1 and has
six linear equations in s1 for each attempt, passed or not. It solves them modulo q, and makes no use
of the small size of s1. The count is for one corrupt party, and each further one adds six equations. Judge: s1 equals the key and signs a fresh message, and no honest check fails.
Controls: one attempt fewer, where the equations do not fix s1, and the same move with one key.
"""
import numpy as np

from _mldsa65 import *

SIGNERS, LINES, Y0, V0 = (1, 2, 3), 6, Q // 16, 261880
SCALE = np.repeat([8, -16], [L, K])[:, None]


def inner(key, vector):
    return (key * vector % Q).sum((1, 2)) % Q


def split(value, rng):
    part = rng.integers(0, Q, value.shape)
    return part, (value - part) % Q


class Party:
    def __init__(self, i, share, rng, two):
        self.i, self.share, self.failed = i, share, 0
        self.first = rng.integers(0, Q, (LINES, L + K, N))
        self.second = rng.integers(0, Q, (LINES, L + K, N)) if two else self.first
        self.product_for, self.product_on, self.tag_for, self.tag_on = {}, {}, {}, {}

    def answer(self, c, weight):
        """Its shares of (psi, psi'), and a tag for each other signer."""
        opened = (self.prepared + weight * mul(c, SCALE * self.share)) % Q
        return opened, {i: (self.tag_for[i] + weight * (self.product_for[i] @ c)) % Q for i in self.tag_for}

    def left(self, j, c, weight, opened, tag):
        return (tag + self.tag_on[j] + weight * (self.product_on[j] @ c % Q) - inner(self.second, opened)) % Q

    def check(self, *message):
        self.failed += bool(self.left(*message).any())


def setup(key, rng, two):
    secret = np.concatenate([key.s1, key.s2])
    a, b = rng.integers(0, Q, (2, *secret.shape))
    parties = {i: Party(i, (secret + a * i + b * i * i) % Q, rng, two and i == 1) for i in SIGNERS}
    for i, p in parties.items():
        for j, r in parties.items():
            if i != j:
                r.product_for[i], p.product_on[j] = split(mul(p.first, conjugate(SCALE * r.share)).sum(1) % Q, rng)
    return parties


def prepare(key, parties, rng):
    xi = rng.integers(0, Q, (L, N))
    w = (apply(key.A, xi // 8 - Y0 - rng.integers(-16, 17, (L, N))) + rng.integers(-128, 129, (K, N))) % Q
    whole = 16 * ((w + V0) % Q) + rng.integers(0, 16, (K, N))
    rest = np.concatenate([xi, whole % Q])
    for p in parties.values():
        p.prepared, rest = split(rest, rng) if p.i != SIGNERS[-1] else (rest, None)
    for i, p in parties.items():
        for j, r in parties.items():
            if i != j:
                r.tag_for[i], p.tag_on[j] = split(inner(p.second, r.prepared), rng)
    return whole // Q


def equations(me, A, t, c, total):
    """Rows and right sides in s1, from the corrupt party's keys, public values and the sum of what is left."""
    gap = (me.first - me.second) % Q
    one, two = mul(conjugate(c), 8 * gap[:, :L]), mul(conjugate(c), 16 * gap[:, L:])
    back = np.array([mul(two, conjugate(intt(A[:, s]))).sum(1) % Q for s in range(L)]).transpose(1, 0, 2)
    return ((one + back) % Q).reshape(LINES, L * N), (total + inner(two, t)) % Q


def play(seed, two, attempts):
    rng = np.random.default_rng(seed)
    key = Key(rng)
    parties, weights = setup(key, rng, two), dict(zip(SIGNERS, lagrange(SIGNERS, 0)))
    me, rows, sides = parties[1], [], []
    for n in range(max(attempts)):
        ct, c = challenge(message_hash(key.pk, b"approved %d" % n), prepare(key, parties, rng))
        sent = {j: p.answer(c, weights[j]) for j, p in parties.items()}
        for i in SIGNERS[1:]:
            for j in set(SIGNERS) - {i}:
                parties[i].check(j, c, weights[j], sent[j][0], sent[j][1][i])
        own = weights[1] * inner((me.first - me.second) % Q, mul(c, SCALE * me.share))
        total = own + sum(me.left(j, c, weights[j], sent[j][0], sent[j][1][1]) for j in SIGNERS[1:])
        row, side = equations(me, key.A, key.t, c, total % Q)
        rows.append(row)
        sides.append(side)
    for n in attempts:
        s1, agree = solve(np.concatenate(rows[:n]), np.concatenate(sides[:n]))
        found = s1 is not None and agree and (centre(s1).reshape(L, N) == key.s1).all() and forges(key.pk, centre(s1).reshape(L, N), rng)
        yield n, found, sum(parties[i].failed for i in SIGNERS[1:])


for seed in range(2):
    for n, found, failed in play(seed, True, (213, 214)):
        report("event" if n == 214 else "control", f"two keys, key {seed}, {n} attempts, {6 * n} equations, honest checks failed {failed}", found)
for n, found, failed in play(0, False, (214,)):
    report("control", f"one key, {n} attempts, honest checks failed {failed}", found)
