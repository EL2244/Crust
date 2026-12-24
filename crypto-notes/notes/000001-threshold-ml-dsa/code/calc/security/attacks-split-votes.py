"""Votes that are shares of z = y + c s1 at degree 2f: a split over three messages, a wrong share, and a fork.

Run: python3 attacks-split-votes.py

The setting (ideas/chain/obstacles.md#antiphon).
N = 3f + 1 parties hold shares of a key s1 and a nonce y at degree
2f, and the high bits of the commitment are public. A party votes once, with its share of z under the challenge of
the message that it was shown. Parties 2f + 2 to N are corrupt.

  split  The rule dropped: each vote adds a share of zero that depends on the message. The leader splits the 2f + 1
         honest votes as f, f and 1 over three messages. It removes what the corrupt shares give, which leaves
         polynomials P1, P2, P3 of degree f with Pk = Y + ck S. In each coordinate of the transform
         (1, c3) = a1 (1, c1) + a2 (1, c2), so P3 = a1 P1 + a2 P2. The f votes of group k give Pk(j) - pk Pk(0), where
         j is the lone voter, Zk vanishes on the group and pk = Zk(j)/Zk(0). With p1 = p2 the lone vote P3(j) then gives
         P3(0), and so the response to the third message. Groups closed under i -> 2f + 1 - i have p1 = p2 = 1.
  lie    Under the rule, a quorum of 2f + 1 votes has no spare point. One wrong share spoils the signature, and a
         change of any one voter's share mends it, so the votes fit a lie by each voter, even for one who knows the
         true response. At degree f the same votes name the liar, from public values alone.
  fork   Flooding on dealt nonces, in ML-DSA-65. Each of 2f + 1 dealers shares a piece of the nonce at degree 2f, and
         the pieces sum to widths 120,000 and 11,000, the room that the verifier leaves with no steering. Once a block
         is final, a quorum opens w = A y + e and then z, with no test. In a fork two blocks are final at one height,
         each at f honest parties, and the f corrupt parties with one copied party answer on both. Then
         z - z' = (c - c') s1. Control: no party but the corrupt answers on both, so the second block has 2f shares.
The judge is the stock verifier, and in the fork it also compares the key with s1. Ideal: the dealer of the key, the
shares of zero (drawn afresh for each message), the links and the consensus. The first two plays run in ML-DSA-87 on
the key and nonce of Latch, and no step depends on the parameter set.
"""
import numpy as np
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

import _mldsa65 as m65
from _dealt_votes import *


def whole(rng, secret, degree, n):
    """Shares of a vector of polynomials at the point 0."""
    return dict(enumerate(share(rng, secret[None], degree, n), 1))


class World:
    def __init__(self, seed, f, masked, degree=None):
        self.rng = rng = np.random.default_rng(seed)
        self.f, self.n, self.masked, self.degree = f, 3 * f + 1, masked, 2 * f if degree is None else degree
        view = View(rng)
        self.pk, self.w1 = view.pk, view.w1
        self.key, self.nonce = whole(rng, view.s1, self.degree, self.n), whole(rng, view.y, self.degree, self.n)
        self.zeros, self.voted = {}, {}
        self.corrupt = range(2 * f + 2, self.n + 1)

    def c(self, message):
        return challenge(self.pk, message, self.w1)[1]

    def mask(self, i, message):
        if not self.masked:
            return 0
        if message not in self.zeros:
            self.zeros[message] = whole(self.rng, np.zeros((L, N), dtype=np.int64), self.degree, self.n)
        return self.zeros[message][i]

    def value(self, i, message):
        return (self.nonce[i] + mul(self.c(message), self.key[i]) + self.mask(i, message)) % Q

    def vote(self, i, message):
        """A party votes on one message."""
        assert self.voted.setdefault(i, message) == message
        return self.value(i, message)

    def own(self, message):
        """The votes that the corrupt parties can form from their own shares."""
        return {i: self.value(i, message) for i in self.corrupt}

    def signed(self, message, z):
        return accepted(self.pk, message, finish(self.pk, message, self.w1, z))


def vanish(points, x):
    return int(np.prod([(x - a) % Q for a in points], dtype=object)) % Q


def split(seed, f, masked, groups):
    w = World(seed, f, masked)
    j, messages = 2 * f + 1, (b"first", b"second", b"third")
    left, known = [], []
    for group, m in zip((*groups, [j]), messages):
        own = w.own(m)
        base = dict(zip([0, *group], at_points(own, [0, *group])))
        left.append({i: ntt(w.vote(i, m) - base[i]) * pow(vanish(own, i), -1, Q) % Q for i in group})
        known.append(base[0])
    c1, c2, c3 = (ntt(w.c(m)) for m in messages)
    a2 = (c3 - c1) * inverse(c2 - c1) % Q
    a1 = (1 - a2) % Q
    factors = [vanish(g, j) * pow(vanish(g, 0), -1, Q) % Q for g in groups]
    rest = [(at_points(p, [j])[0] - k * at_points(p, [0])[0]) % Q for p, k in zip(left, factors)]
    at_zero = (left[2][j] - a1 * rest[0] % Q - a2 * rest[1] % Q) % Q * pow(factors[0], -1, Q) % Q
    z = centre(known[2] + intt(at_zero * vanish(w.corrupt, 0) % Q))
    return w.signed(messages[2], z), factors[0] == factors[1]


def honest(seed, f):
    w = World(seed, f, True)
    return w.signed(b"m", secrets_of({i: w.vote(i, b"m") for i in range(1, 2 * f + 2)}, 1)[0])


def lie(seed, f, degree):
    """f honest parties are slow, so the quorum holds the corrupt ones. It gives whether the quorum signs, and the voters that can be blamed."""
    w = World(seed, f, True, degree)
    liar = w.n
    votes = {i: w.vote(i, b"m") for i in range(1, f + 2)} | w.own(b"m")
    true = secrets_of(votes, 1)[0]
    votes[liar] = (votes[liar] + w.rng.integers(0, Q, (L, N))) % Q
    blamed = []
    for i in votes:
        others = {x: v for x, v in votes.items() if x != i}
        base = dict(list(others.items())[:degree + 1]) | ({0: true % Q} if len(others) == degree else {})
        if all((a == b).all() for a, b in zip(at_points(base, list(others)), others.values())):
            assert w.signed(b"m", secrets_of(others | {i: at_points(base, [i])[0]}, 1)[0])
            blamed.append(i)
    return w.signed(b"m", secrets_of(votes, 1)[0]), blamed


class Flooded:
    """One height: the key, and a nonce from the pieces of 2f + 1 dealers."""

    def __init__(self, seed, f):
        self.rng = rng = np.random.default_rng(seed)
        self.true, n = m65.Key(rng), 3 * f + 1
        self.pk, self.A, self.key, self.answered = self.true.pk, self.true.A, whole(rng, self.true.s1, 2 * f, n), {}
        pieces = [[whole(rng, gauss(rng, width / (2 * f + 1) ** 0.5, (rows, N)), 2 * f, n) for _ in range(2 * f + 1)]
                  for width, rows in ((120000, m65.L), (11000, m65.K))]
        self.y, self.e = ({i: sum(p[i] for p in part) % Q for i in range(1, n + 1)} for part in pieces)

    def commit(self, i):
        return (m65.apply(self.A, self.y[i]) + self.e[i]) % Q

    def challenge(self, block, commits):
        w1 = high(secrets_of(commits, 1)[0])
        return w1, *m65.challenge(m65.message_hash(self.pk, block), w1)

    def value(self, i, block, commits):
        return (self.y[i] + mul(self.challenge(block, commits)[2], self.key[i])) % Q

    def answer(self, i, block, commits, process=0):
        """A process answers for the one block that is final in its view."""
        assert self.answered.setdefault((i, process), block) == block
        return self.value(i, block, commits)


def flooded_honest(seed, f):
    w, quorum = Flooded(seed, f), range(1, 2 * f + 2)
    commits = {i: w.commit(i) for i in quorum}
    w1, ct, c = w.challenge(b"A", commits)
    sig = m65.finish(w.A, w.true.t1, w1, ct, c, secrets_of({i: w.answer(i, b"A", commits) for i in quorum}, 1)[0])
    return sig is not None and MLDSA65PublicKey.from_public_bytes(w.pk).verify(sig, b"A") is None


def fork(seed, f, copied):
    w, both, corrupt, found = Flooded(seed, f), 2 * f + 1, range(2 * f + 2, 3 * f + 2), []
    commits = {i: w.commit(i) for i in [*range(1, f + 1), both, *corrupt]}
    for process, (block, side) in enumerate(((b"A", range(1, f + 1)), (b"B", range(f + 1, 2 * f + 1)))):
        votes = {i: w.answer(i, block, commits) for i in side} | {i: w.value(i, block, commits) for i in corrupt}
        if copied or process == 0:
            votes[both] = w.answer(both, block, commits, process)
        found.append((w.challenge(block, commits)[2], secrets_of(votes, 1)[0]))
    s1 = divide(found[0][1] - found[1][1], found[0][0] - found[1][0])
    return s1 is not None and (s1 == w.true.s1).all() and m65.forges(w.pk, s1, w.rng)


SIGNED, KEY = ("accepted", "not accepted"), ("key found, a fresh message signed", "not found")
for f in (2, 4, 32):
    closed = [[i for i in range(1, 2 * f + 1) if min(i, 2 * f + 1 - i) % 2 == side] for side in (0, 1)]
    plain = [list(range(1, f + 1)), list(range(f + 1, 2 * f + 1))]
    print(f"N = {3 * f + 1}")
    report("event", "honest quorum, votes with shares of zero", honest(f, f), SIGNED)
    for kind, text, masked, groups in (("event", "no shares of zero, closed groups", False, closed),
                                       ("control", "shares of zero, closed groups", True, closed),
                                       ("limit", "no shares of zero, groups 1 to f and f + 1 to 2f", False, plain)):
        got, equal = split(f, f, masked, groups)
        report(kind, f"split: {text}, factors {'equal' if equal else 'unequal'}; the third message, on one honest vote", got, SIGNED)
    for kind, degree in (("event", 2 * f), ("control", f)):
        signs, blamed = lie(f, f, degree)
        report(kind, f"lie: degree {'2f' if degree > f else 'f'}, one wrong share, {len(blamed)} of {2 * f + 1} voters fit the lie",
               not signs and len(blamed) > 1, ("spoiled, nobody named", "the liar is named"))
    passed = sum(flooded_honest(seed, f) for seed in range(8))
    report("event", f"fork: one final block, {passed} of 8 honest attempts give a signature", passed > 4, SIGNED)
    report("event", "fork: two final blocks, one copied party answers on both", fork(f, f, True), KEY)
    report("control", "fork: two final blocks, no party but the corrupt answers on both", fork(f, f, False), KEY)
