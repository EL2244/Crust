"""Totally unimodular rows that bind j nonces to a request repeat after about j hashes, and a repeat gives the key.

Run: python3 attacks-unimodular-rows.py
The idea: N = 3f + 1 parties share s1 at degree 2f. For each slot a dealer shares j nonces y_b at this degree and
publishes W_b = A y_b + e_b. A request on a message gets a row a from a hash of the slot, the W_b and the message, and
the challenge c reads the high bits of the sum of a_b W_b. Each party answers once in a slot, with its share of
z = sum of a_b y_b + c s1, and 2f + 1 shares give a signature. So 2f corrupt parties complete a request with each
honest answer, and the rows must keep these responses apart. Rows are drawn from a totally unimodular family (each
minor is 0, 1 or -1), so that no prime divides a minor. Such a family has at most j^2 + j nonzero rows (Heller, 1957),
and the rows +-e_u and e_u - e_v reach this number.
The move: the corrupt parties hash messages until two have equal or opposite rows, show each to one honest party,
rebuild both z, and divide z -+ z' by c -+ c'. They win if the result is s1, and it signs for the verifier.
Real: ML-DSA-65's ring, hash and verifier, at 16 corrupt of 25. Ideal: the dealer. Honest parties answer any message.
Controls: no search, and the same search on rows from all of {-1, 0, 1}^j, with nonces a fifth as wide so that their
sums fit the bound on z. The second shows only that no repeat is found, not that such rows are safe.
"""
from itertools import combinations, product

import numpy as np

from _mldsa65 import *

F = 8
PARTIES = range(1, 3 * F + 2)
CORRUPT = list(PARTIES)[-2 * F:]


def unimodular(rows):
    rows = np.array(rows)
    for size in range(2, min(rows.shape) + 1):
        minors = np.array([rows[np.ix_(r, c)] for r in combinations(range(len(rows)), size) for c in combinations(range(rows.shape[1]), size)])
        if np.abs(np.rint(np.linalg.det(minors))).max() > 1:
            return False
    return True


def family_row(j, number):
    """Row number 'number' of the j^2 + j differences of two distinct vectors among 0, e_1, ..., e_j."""
    u, v = divmod(number, j)
    v += v >= u
    row = np.zeros(j + 1, dtype=np.int64)
    row[u], row[v] = 1, -1
    return row[1:]


def family(j, digest):
    return family_row(j, int.from_bytes(digest[:16], "little") % (j * j + j))


def ternary(j, digest):
    number = int.from_bytes(digest, "little")
    return np.array([number // 3 ** b % 3 - 1 for b in range(j)])


def share(value, rng):
    """Points of a random polynomial of degree 2f with this value at zero."""
    coefficients = [value % Q] + [rng.integers(0, Q, value.shape) for _ in range(2 * F)]
    return {i: sum(a * pow(i, k, Q) % Q for k, a in enumerate(coefficients)) % Q for i in PARTIES}


class Slot:
    """What the dealer publishes, and the public rules for row and challenge."""

    def __init__(self, key, j, rows, width, rng):
        y, e = np.rint(rng.normal(0, width, (j, L, N))).astype(np.int64), np.rint(rng.normal(0, width / 100, (j, K, N))).astype(np.int64)
        self.pk, self.j, self.rows, self.W = key.pk, j, rows, np.array([(apply(key.A, a) + b) % Q for a, b in zip(y, e)])
        self.name = shake256(self.pk + self.W.tobytes(), 32)
        self.dealt = share(y, rng)

    def row(self, message):
        return self.rows(self.j, shake256(self.name + message, 32))

    def challenge(self, message):
        w1 = high(np.tensordot(self.row(message), self.W, 1) % Q)
        return (w1, *challenge(message_hash(self.pk, message), w1))


class Party:
    def __init__(self, key_share, slot, i):
        self.key, self.slot, self.nonces, self.spent = key_share, slot, slot.dealt[i], False

    def point(self, message):
        return (np.tensordot(self.slot.row(message), self.nonces, 1) + mul(self.slot.challenge(message)[2], self.key)) % Q

    def answer(self, message):
        assert not self.spent
        self.spent = True
        return self.point(message)


def search(slot, budget):
    seen = {}
    for n in range(budget):
        message = b"request %d" % n
        row = slot.row(message)
        for sign in (1, -1):
            if (sign * row).tobytes() in seen:
                return seen[(sign * row).tobytes()], message, sign, n + 1
        seen[row.tobytes()] = message
    return b"request 0", b"request 1", 1, budget


def play(seed, j, rows, width, budget):
    rng = np.random.default_rng(seed)
    key = Key(rng)
    slot, shares = Slot(key, j, rows, width, rng), share(key.s1, rng)
    party = {i: Party(shares[i], slot, i) for i in PARTIES}
    first, second, sign, hashed = search(slot, budget)
    z, c, signed = [], [], 0
    for honest, message in ((1, first), (2, second)):
        points = [party[honest].answer(message)] + [party[i].point(message) for i in CORRUPT]
        z.append(centre(interpolate([honest] + CORRUPT, points, 0)))
        w1, ct, challenge_ = slot.challenge(message)
        c.append(challenge_)
        sig = finish(key.A, key.t1, w1, ct, challenge_, z[-1])
        signed += bool(sig) and verify(key.pk, message, sig)
    s1 = divide(z[0] - sign * z[1], c[0] - sign * c[1])
    return bool((s1 == key.s1).all()) and forges(key.pk, s1, rng), hashed, signed


for j in (2, 3, 4, 5):
    rows = {tuple(family_row(j, n)) for n in range(j * j + j)}
    print(f"j = {j}: the family has {len(rows)} rows, totally unimodular: {unimodular([r for r in rows if r > tuple(-x for x in r)])}")
for j in (2, 3):
    half = [r for r in product((-1, 0, 1), repeat=j) if r > tuple(-x for x in r)]
    most = max(size for size in range(1, len(half) + 1) if any(unimodular(pick) for pick in combinations(half, size)))
    print(f"j = {j}: the largest totally unimodular set of nonzero rows has {2 * most}")
for j in (9, 64, 1024):
    counts = []
    for trial in range(400):
        empty = Slot.__new__(Slot)
        empty.j, empty.rows, empty.name = j, family, b"%d" % trial
        counts.append(search(empty, 1 << 16)[3])
    print(f"j = {j}: a repeat after {np.mean(counts):.1f} hashes in the mean of 400 searches, beside sqrt(pi (j^2 + j) / 4) = {np.sqrt(np.pi * (j * j + j) / 4):.1f}")
for kind, name, rows, j, width, budget in (("event", "unimodular rows", family, 9, 60000, 1 << 16), ("event", "unimodular rows", family, 64, 60000, 1 << 16),
                                           ("control", "unimodular rows, no search", family, 64, 60000, 0),
                                           ("control", "all ternary rows", ternary, 64, 12000, 1 << 16)):
    for seed in range(3):
        got, hashed, signed = play(seed, j, rows, width, budget)
        report(kind, f"{name}, j = {j}, seed {seed}: {hashed} hashes, {signed} of the 2 requests signed", got)
