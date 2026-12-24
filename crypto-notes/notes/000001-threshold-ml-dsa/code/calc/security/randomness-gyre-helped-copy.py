"""Helped Gyre: one resumed copy of a helper, beside the full bound of corrupt helpers, gives the key.

Run: python3 randomness-gyre-helped-copy.py
Models: helpers as objects that can be copied, with the dealing, the covers and the extraction of specs/gyre-helped.md,
section 4, over F_q, and round 1 of the batch, which opens the squares. A secret bit is the sign of a value whose square
opens. The later rounds, the check, the hand-off and signing are ideal: Gyre's attempt runs on the nonce of slot 0.
The coordinator hands a copy of the last helper other points of one dealer, by a shift of the padded values that needs
no key. Both processes send the square of their point less one cover. The coordinator subtracts, and h + 1 points leave
one equation in the k signs of each polynomial.
Control: h - 1 corrupt helpers. Mend: digests of the handed points enter the transcript, and each message is sealed
under tags of all other helpers on this transcript (H1 and H2 of proofs/resets-moulin-tracked.md, section 4). Each
of the two parts alone leaves the move open.
"""
import copy
import functools

from _gyre_model import *


def H(*x):
    return shake256(repr([v.tobytes() if isinstance(v, np.ndarray) else v for v in x]).encode(), 32)


def stream(n, *x):
    return np.random.default_rng(list(H(*x))).integers(0, Q, n)


def through(xs, values, ys):
    """Values at the places ys of the polynomials through values at the places xs."""
    return np.array([lagrange(xs, y) for y in ys]) @ np.array(values) % Q


def seal(node, j, tags):
    return stream(BITS, "seal", node, j, functools.reduce(lambda a, b: a ^ int.from_bytes(b, "little"), tags, 0))


class Helper:
    """Helper j, counted from 0, stands at the place j + 1, and slot s at -s. keys holds its pair keys."""

    def __init__(self, j, keys, M, h, k, mend):
        self.j, self.keys, self.M, self.h, self.k, self.mend, self.rows = j, keys, M, h, k, mend, -(-BITS // (M - h))

    def flow(self, use, i, l):
        return stream(self.rows, use, self.keys[l if i == self.j else i], "rid", i, l)

    def drawn(self, use, i):
        """The helpers whose points of dealer i come from streams."""
        if use == "random":
            return [(i + 1 + x) % self.M for x in range(self.h + self.k)]
        return [(i + x) % self.M for x in range(self.k, self.M)]

    def deal(self):
        i, self.own, sent = self.j, {}, {l: {} for l in self.keys}
        for use in ("random", "cover"):
            drawn, zeros = self.drawn(use, i), self.k * (use == "cover")
            rest = [l for l in range(self.M) if l not in drawn]
            values = [self.flow(use, i, l) for l in drawn] + [np.zeros(self.rows, np.int64)] * zeros
            for l, x in zip(rest, through([l + 1 for l in drawn] + [-s for s in range(zeros)], values, [l + 1 for l in rest])):
                if l == i:
                    self.own[use] = x
                else:
                    sent[l][use] = (x + self.flow(use + " pad", i, l)) % Q
        return sent

    def tag(self, sender, receiver, node):
        return H("tag", self.keys[sender if receiver == self.j else receiver], sender, receiver, node)

    def squares(self, handed, digests):
        """Round 1. handed holds the padded points from each other dealer."""
        j, node = self.j, "rid"
        if "digests" in self.mend:
            assert digests[j] == digest(handed)
            node = H("rid", digests)
        V = np.array([[pow(i + 1, o, Q) for i in range(self.M)] for o in range(self.M - self.h)])
        point = lambda use, i: self.own[use] if i == j else self.flow(use, i, j) if j in self.drawn(use, i) else (handed[i][use] - self.flow(use + " pad", i, j)) % Q
        self.a, cover = ((V @ np.array([point(use, i) for i in range(self.M)]) % Q).T.reshape(-1)[:BITS] for use in ("random", "cover"))
        body = self.a * self.a - cover
        if "seals" in self.mend:
            body = body + seal(node, j, [self.tag(l, j, node) for l in self.keys])
        return dict(body=body % Q, node=node, tags={l: self.tag(j, l, node) for l in self.keys})


def digest(handed):
    return H(*[x for i in sorted(handed) for x in handed[i].values()])


def play(M, h, k, corrupt, mend, seed):
    rng = np.random.default_rng(seed)
    key, slots, j = Key(rng), [-s for s in range(k)], M - 1
    pair = {(a, b): rng.bytes(32) for a in range(M) for b in range(a)}
    helpers = [Helper(a, {b: pair[max(a, b), min(a, b)] for b in range(M) if b != a}, M, h, k, mend) for a in range(M)]
    dealt = [x.deal() for x in helpers]
    handed = [{i: dealt[i][l] for i in range(M) if i != l} for l in range(M)]
    digests, twin = [digest(x) for x in handed], copy.deepcopy(helpers[j])
    true = [x.squares(handed[x.j], digests) for x in helpers]
    lane = through([x + 1 for x in range(h + k)], [x.a for x in helpers[:h + k]], [0])[0]
    c, psi, _, _ = Attempt(key, rng, nonce_from_bits((lane == root(lane * lane % Q)).astype(np.int64))).run(b"approved")

    # The coordinator and helpers 0 to corrupt - 1. Dealer 0 stands at the place 1, so each output of a row moves by the same amount.
    shift = rng.integers(1, Q, twin.rows)
    other = {**handed[j], 0: {**handed[j][0], "random": (handed[j][0]["random"] + shift) % Q}}
    false = twin.squares(other, digests[:j] + [digest(other)])

    def read(m, a):
        tags = [helpers[l].tag(l, a, m["node"]) if l < corrupt else true[l]["tags"][a] for l in range(M) if l != a]
        return (m["body"] - (seal(m["node"], a, tags) if "seals" in mend else 0)) % Q

    roots = root(through([a + 1 for a in range(M)], [read(m, a) for a, m in enumerate(true)], slots))
    move = np.repeat(shift, M - h)[:BITS]
    point = (read(false, j) - read(true[j], j) - move * move) % Q * inverse(2 * move) % Q
    # A polynomial of degree h + k - 1 through k slots and h further places takes a known value at j. A place that is not corrupt is a guess.
    places = list(range(1, h + 1))
    known = [helpers[x - 1].a if x <= corrupt else rng.integers(0, Q, BITS) for x in places]
    w = lagrange(slots + places, j + 1)
    target = (point - sum(a * v % Q for a, v in zip(w[k:], known))) % Q
    signs = all_signs(k)
    hits = signs @ (roots * np.array(w[:k])[:, None] % Q) % Q == target
    if not hits.any(0).all():
        return False
    unsure = np.flatnonzero(hits.sum(0) > 1)
    guess = (signs[hits.argmax(0), 0] == 1).astype(np.int64)
    for pick in itertools.islice(itertools.product([0, 1], repeat=len(unsure)), 256):
        guess[unsure] = pick
        if key_from_nonce(key, nonce_from_bits(guess), psi, c, rng):
            return True
    return False


for M, h, k in [(7, 2, 2), (25, 8, 5), (33, 8, 9)]:
    for seed in (1, 2):
        report("event", f"{M} helpers, {h} corrupt, {k} slots, one copy, seed {seed}", play(M, h, k, h, (), seed))
    report("control", f"{M} helpers, {h - 1} corrupt, {k} slots, one copy", play(M, h, k, h - 1, (), 1))
    for part in ("digests", "seals"):
        report("event", f"{M} helpers, {h} corrupt, {k} slots, {part} alone", play(M, h, k, h, (part,), 1))
    report("mend", f"{M} helpers, {h} corrupt, {k} slots, digests and seals", play(M, h, k, h, ("digests", "seals"), 1))
