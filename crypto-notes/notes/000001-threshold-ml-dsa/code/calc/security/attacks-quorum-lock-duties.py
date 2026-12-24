"""The quorum lock: what three duties of the caller guard against (specs/quorum-lock.md, "What the caller must ensure").

Run: python3 attacks-quorum-lock-duties.py

  seed     A party's seed serves two instances. It votes alone in the first, which never opens, and is read in the
           second. The salt of its vote is a hash of seed and payload, so the reader tests each of 1,024 guesses.
           Control: a new seed for the committee of the second instance.
  shared   The rule dropped: the dealer's hash takes the instance. Seven instances then share six polynomials. Six
           open, and each gives one sum of the six polynomials of keys under known multipliers. These six equations
           give the keys of the seventh, in which one party has voted. Controls: the rule kept, and five openings.
  after    After an opening, T rows give the whole polynomial, so anyone forms a vote with a payload of its choice
           for a party that never voted. It passes its check, and no voter rejects it. Control: T - 1 rows.
The judge compares the payload that the adversary reads with the true one, or runs the first Test of Open, at which
Open stops when the T lowest rows are true.
Real: Deal, Lock and Test. Ideal: the dealer and the links.
"""
import numpy as np

from _dealt_votes import *
from _mldsa65 import solve


class Voter:
    """Party 1. It joins a committee, takes its share of an instance and votes."""

    def __init__(self, n, rng, renews):
        self.n, self.rng, self.renews, self.seed = n, rng, renews, None

    def join(self, instance):
        self.instance, self.held = instance, lock_deal(self.n, self.rng.bytes(32), instance)[1]
        if self.seed is None or self.renews:
            self.seed = self.rng.bytes(32)

    def vote(self, message, payload):
        held, self.held = self.held, None
        return lock(self.n, 1, held, lock_digest(self.instance, message), payload, self.seed)


def seed_play(n, rng, kept):
    guesses, first, voter = [b"payload %04d" % k for k in range(1024)], rng.bytes(32), Voter(n, rng, not kept)
    payload = guesses[rng.integers(1024)]
    voter.join(first)
    vote = voter.vote(b"m", payload)
    voter.join(rng.bytes(32))
    read = dict(vars(voter))
    return [g for g in guesses if H(b"salt", read["seed"] + bytes([1]) + lock_digest(first, b"m") + g, 16) == vote["salt"]] == [payload]


def rank(M):
    M, r = M % Q, 0
    for c in range(M.shape[1]):
        rows = r + np.flatnonzero(M[r:, c])
        if len(rows):
            M[[r, rows[0]]] = M[[rows[0], r]]
            M[r + 1:] = (M[r + 1:] - np.outer(M[r + 1:, c] * pow(int(M[r, c]), -1, Q) % Q, M[r])) % Q
            r += 1
            if r == len(M):
                break
    return r


def forms(digests, terms):
    """The equations over Z_q that the keys under these digests give on the keys in the first polynomials."""
    return np.block([[times(np.eye(9, dtype=np.int64), a).T for a in multipliers(d)[:terms]] for d in digests])


def shared_play(n, rng, apart, opened):
    t, dealer = n - (n - 1) // 3, rng.bytes(32)
    instances = [rng.bytes(32) for _ in range(7)]
    digests = [lock_digest(x, b"m") for x in instances]
    held = [lock_deal(n, dealer, x if apart else bytes(32)) for x in instances]
    keys = [lock_test(n, digests[m], {i: lock(n, i, held[m][i], digests[m], b"open", rng.bytes(32)) for i in range(1, t + 1)})[0]
            for m in range(opened)]
    payload = rng.bytes(32)
    lone = lock(n, 2, held[6][2], digests[6], payload, rng.bytes(32))
    # The unknowns are the keys of party 2 in the six polynomials. With five equations the last unknown is set to zero.
    parts = solve(forms(digests[:opened], opened), np.concatenate([key_at(k, 2) for k in keys]))[0].reshape(opened, 9)
    parts = np.concatenate([parts, np.zeros((6 - opened, 9), dtype=np.int64)])
    if not apart:
        print(f"  rank of the opened keys {rank(forms(digests[:opened], 6))} of 54, and {rank(forms(digests[:opened] + digests[6:], 6))} with the key that is sought")
    return unlock(digests[6], 2, lone, mix(digests[6], parts)) == payload


def after_play(n, rng, seen):
    t, instance = n - (n - 1) // 3, rng.bytes(32)
    digest, held = lock_digest(instance, b"m"), lock_deal(n, rng.bytes(32), instance)
    votes = {i: lock(n, i, held[i], digest, b"a true payload", rng.bytes(32)) for i in range(1, t + 1)}
    rows = at_points({i: votes[i]["row"] for i in range(1, seen + 1)}, range(n + 1))
    forged = sealed(n, n, digest, bytes(16), rows[n], np.stack([key_at(row, n) for row in rows]), b"never was cast")
    fits = all(votes[i]["tags"][n - 1] == H(b"tag", digest + votes[i]["salt"] + bytes([i, n]) + enc(key_at(forged["row"], i)), TAG) for i in votes)
    return fits and lock_test(n, digest, votes | {n: forged})[1].get(n) == b"never was cast"


report("event", "the lock gives the vectors of the crate at all four sizes", lock_fits_vectors(), ("yes", "no"))
for n in (7, 100):
    rng, t = np.random.default_rng(n), n - (n - 1) // 3
    print(f"N = {n}")
    report("event", "seed: one seed for both instances", seed_play(n, rng, True))
    report("control", "seed: a new seed for the second instance", seed_play(n, rng, False))
    report("event", "shared: one set of polynomials, six instances open", shared_play(n, rng, False, 6))
    report("control", "shared: one set of polynomials, five instances open", shared_play(n, rng, False, 5))
    report("control", "shared: each instance dealt apart, six open", shared_play(n, rng, True, 6))
    report("event", f"after: a vote for a silent party from {t} rows", after_play(n, rng, t), ("passes", "does not pass"))
    report("control", f"after: the same from {t - 1} rows", after_play(n, rng, t - 1), ("passes", "does not pass"))
