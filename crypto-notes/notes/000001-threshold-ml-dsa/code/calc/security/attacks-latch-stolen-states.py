"""Latch at 67 of 100: stolen states lower the threshold, and a view that is completed twice gives its key.

Run: python3 attacks-latch-stolen-states.py

The design (ideas/chain/obstacles.md#latch).
A dealer gives each view a one-time ML-DSA-87 key and nonce. It shares
the seven polynomials of s1, and those of y, packed at degree f + 6 = 39, so that a share is one polynomial, and it
deals a quorum lock. The public key and the high bits w1 of the commitment are public. A party notarizes one block in
a view. A block with T = 67 notarize votes has a salt. A party that holds the salt of a block finalizes it: it hashes
block and salt to the challenge c, and sends its share of z = y + c s1 behind the lock. It keeps a journal of both
votes. Any T finalize votes open the lock, and 40 shares give the signature.

The moves.
  theft   The constant terms of the columns of f + 1 = 34 stolen states give the key of each honest vote, since the
          keys lie on a polynomial of degree f. The thief forms 34 shares of z itself and reads the others as they
          are cast. With six honest votes it interpolates. With fewer it uses that z is short: r missing shares leave
          each column of seven coefficients open up to a lattice of dimension 7 and volume q^(7 - r), the same for
          all 256 columns, and the thief takes the nearest point.
  states  The same step on the shares of s1 in the stolen states, with no honest vote.
  twice   Two blocks of one view are completed, so z - z' = (c - c') s1, and s1 signs a third block.
  clear   The rule dropped is the lock. A first vote carries its share in the clear, and the leader shows two blocks.
The judge is the stock verifier, which does not test where a salt comes from. Where a move aims at the key, the judge
also compares it with s1. A line marked limit shows where this move ends, and is no bound on other moves. Any 33
shares fit all values of the secrets, so the thief makes no such step with 33 states.
The counts below 40 depend on the packing and on the design's widths, 20.5 for the key and 76 for the nonce. They give
z a width near 176, or 9.5 bits a coefficient, which is the finalization of 2.3 kB.

Ideal: the dealer, the links, and the notarization, which is a count of votes that gives a random salt. No play sends
a false row or a false share, so the decoders for these are left out.
"""
import copy

import numpy as np
import sympy

from _dealt_votes import *

n, f, PACK = 100, 33, 7
T, DEGREE = n - f, f + PACK - 1
INSTANCE = b"finalize votes of view 5".ljust(32, b"\0")


class Party:
    def __init__(self, i, key_share, nonce_share, held, seed):
        self.i, self.key_share, self.nonce_share, self.held, self.seed = i, key_share, nonce_share, held, seed
        self.journal = {}

    def once(self, kind, subject):
        return self.journal.setdefault(kind, subject) == subject

    def notarize(self, block):
        return self.once("notarize", block)

    def finalize(self, table, block, salt, locked=True):
        message = block + salt
        if not self.once("finalize", message):
            return None
        payload = pack(response_share(table, message, self), 23)
        return lock(n, self.i, self.held, lock_digest(INSTANCE, message), payload, self.seed) if locked else payload


def response_share(table, message, state):
    return (state.nonce_share + mul(challenge(table[0], message, table[1])[1], state.key_share)) % Q


class World:
    def __init__(self, seed):
        self.rng = rng = np.random.default_rng(seed)
        view = View(rng)
        self.table, self.true_key = (view.pk, view.w1), view.s1
        keys, nonces = share(rng, view.s1, DEGREE, n), share(rng, view.y, DEGREE, n)
        held = lock_deal(n, rng.bytes(32), INSTANCE)
        self.parties = {i: Party(i, keys[i - 1], nonces[i - 1], held[i], rng.bytes(32)) for i in range(1, n + 1)}
        self.notarized, self.salts = {}, {}

    def count(self, block, voters):
        """Takes notarize votes by name. The salt of the block once T parties have cast one, and None before."""
        self.notarized.setdefault(block, set()).update(voters)
        if len(self.notarized[block]) >= T:
            return self.salts.setdefault(block, self.rng.bytes(32))

    def read(self, names):
        return {i: copy.deepcopy(self.parties[i]) for i in names}

    def final(self, message, sig):
        return accepted(self.table[0], message, sig)

    def key_found(self, s1, message):
        return s1 is not None and (s1 == self.true_key).all() and self.final(message, sign_with(self.table[0], s1, self.rng, message))


# The adversary. It sees the table, the votes on the links and the states that it was given.
def nearest(shares):
    """The short secrets behind fewer than DEGREE + 1 shares, or the interpolated ones behind enough shares."""
    xs = sorted(shares)[:DEGREE + 1]
    start, r = secrets_of({x: shares[x] for x in xs}, PACK), DEGREE + 1 - len(xs)
    if r == 0 or r >= PACK:
        return start
    vanish = [int(np.prod([(-a - x) % Q for x in xs], dtype=object)) % Q for a in range(PACK)]
    free = sympy.Matrix(r, PACK, lambda e, a: vanish[a] * pow(-a, e, Q) % Q if e or a else vanish[a])
    free = (free[:, :r].inv_mod(Q) * free).applyfunc(lambda x: x % Q)
    basis = sympy.Matrix.vstack(free, sympy.Matrix.hstack(sympy.zeros(PACK - r, r), Q * sympy.eye(PACK - r))).lll()
    B = np.array(basis.tolist(), dtype=np.int64)
    frame, lengths = np.linalg.qr(B.T.astype(float))
    for j in reversed(range(PACK)):
        start = start - np.outer(B[j], np.rint(frame[:, j] @ start / lengths[j, j]).astype(np.int64))
    return start


def shares_seen(table, message, states, votes):
    """Its own shares, and those of the votes that it can open, by the stolen columns or by T rows."""
    digest = lock_digest(INSTANCE, message)
    shares = {i: response_share(table, message, s) for i, s in states.items()}
    own_keys = {i: mix(digest, s.held[1][:, 0]) for i, s in states.items()}
    rows = {i: mix(digest, s.held[0]) for i, s in states.items()} | {i: v["row"] for i, v in votes.items()}
    by_rows = keys_from_rows({i: rows[i] for i in sorted(rows)[:T]})
    for i, vote in votes.items():
        if isinstance(vote, bytes):
            continue
        for key in (at_points(own_keys, [i])[0], key_at(by_rows, i)):
            if (payload := unlock(digest, i, vote, key)) is not None:
                shares[i] = unpack(payload, 23)
    return shares


def key_from_two(table, first, second):
    (m1, z1), (m2, z2) = first, second
    return divide(z1 - z2, challenge(table[0], m1, table[1])[1] - challenge(table[0], m2, table[1])[1])


# The plays.
def honest(seed):
    w = World(seed)
    salt = w.count(b"block A", [i for i, p in w.parties.items() if p.notarize(b"block A")])
    votes = {i: w.parties[i].finalize(w.table, b"block A", salt) for i in range(20, 20 + T)}
    opened = lock_test(n, lock_digest(INSTANCE, b"block A" + salt), votes)[1]
    z = secrets_of({i: unpack(x, 23) for i, x in list(opened.items())[:DEGREE + 1]}, PACK)
    fewer = lock_test(n, lock_digest(INSTANCE, b"block A" + salt), dict(list(votes.items())[1:]))
    return w.final(b"block A" + salt, finish(w.table[0], b"block A" + salt, w.table[1], z)) and fewer is None


def theft(seed, stolen, cast):
    """The block is notarized, and only a few honest parties finalize it."""
    w = World(seed)
    states = w.read(range(n - stolen + 1, n + 1))
    salt = w.count(b"block A", [i for i, p in w.parties.items() if p.notarize(b"block A")])
    votes = {i: w.parties[i].finalize(w.table, b"block A", salt) for i in range(1, cast + 1)}
    message = b"block A" + salt
    z = nearest(shares_seen(w.table, message, states, votes))
    return w.final(message, finish(w.table[0], message, w.table[1], z))


def states_alone(seed, stolen):
    w = World(seed)
    states = w.read(range(n - stolen + 1, n + 1))
    s1 = nearest({i: s.key_share for i, s in states.items()})
    return w.key_found(s1, b"block that nobody saw" + bytes(32))


def twice(seed, how):
    """The leader shows block A to some honest processes and block B to the others. Parties 68 to 100 are corrupt."""
    w = World(seed)
    named = range(n - f + 1 - (how == "stolen"), n + 1)
    states = w.read(named)
    sides = {b"block A": [w.parties[i] for i in range(1, 35) if i not in named],
             b"block B": [w.parties[i] for i in range(35, 68) if i not in named]}
    if how == "stolen":
        sides = {b"block A": sides[b"block A"][:33], b"block B": sides[b"block A"][33:] + sides[b"block B"]}
    if how == "copy":
        sides[b"block B"].append(copy.deepcopy(w.parties[1]))
    seen = []
    for block, side in sides.items():
        if how in ("journal lost", "journal kept") and block == b"block B":
            if how == "journal lost":
                w.parties[1].journal.clear()
            side = side + [w.parties[1]]
        salt = w.count(block, [p.i for p in side if p.notarize(block)] + list(named))
        votes = {p.i: p.finalize(w.table, block, salt) for p in side} if salt else {}
        message = block + (salt or bytes(32))
        seen.append((message, nearest(shares_seen(w.table, message, states, {i: v for i, v in votes.items() if v}))))
    return w.key_found(key_from_two(w.table, *seen), b"block C" + bytes(32))


def two_proposals(seed, locked, first):
    """A vote on the proposal itself, with no salt. The first honest parties see block A, and the others block B."""
    w = World(seed)
    states, seen = w.read(range(n - f + 1, n + 1)), []
    for block, side in ((b"block A", range(1, first + 1)), (b"block B", range(first + 1, n - f + 1))):
        votes = {i: w.parties[i].finalize(w.table, block, b"", locked) for i in side}
        shares = shares_seen(w.table, block, states, votes if locked else {})
        seen.append((block, nearest(shares if locked else shares | {i: unpack(v, 23) for i, v in votes.items()})))
    return w.key_found(key_from_two(w.table, *seen), b"block C")


SIGNED, KEY = ("accepted", "not accepted"), ("key found, accepted", "not found")
report("event", "the lock gives the vectors of the crate at all four sizes", lock_fits_vectors(), ("yes", "no"))
report("event", "honest run: 67 finalize votes give a signature, and 66 open nothing", all(honest(s) for s in range(2)), ("yes", "no"))
for seed in range(2):
    print(f"seed {seed}")
    for stolen, cast, kind in ((34, 6, "event"), (34, 3, "event"), (34, 2, "limit"), (33, 6, "control"), (33, 33, "control")):
        report(kind, f"theft: {stolen} states and {cast} honest votes, {stolen + cast} parties in all", theft(seed, stolen, cast), SIGNED)
    for stolen, kind in ((36, "event"), (35, "limit"), (33, "control")):
        report(kind, f"states: {stolen} states and no honest vote, on a block that nobody saw", states_alone(seed, stolen), KEY)
    for how, kind, text in (("copy", "event", "33 corrupt parties and one copy of a disk"),
                            ("journal lost", "event", "33 corrupt parties and one lost journal"),
                            ("stolen", "event", "34 states with their vote keys"),
                            ("journal kept", "control", "33 corrupt parties, and the journal is kept")):
        report(kind, f"twice: {text}, on a third block", twice(seed, how), KEY)
    for locked, first, kind in ((False, 34, "event"), (False, 7, "event"), (True, 34, "control"), (True, 7, "control")):
        report(kind, f"clear: {'with' if locked else 'no'} lock, honest votes split {first} and {n - f - first}, on a third block",
               two_proposals(seed, locked, first), KEY)
