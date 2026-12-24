#!/usr/bin/env python3
"""Nonces that each signer derives from its stored secret and the request (ideas/across/state.md, Derive it or forget it).
Run: python3 randomness-rime-derived-nonces.py      (it imports code/rime/reference; two to five minutes on four cores)

Parties run Rime's reference at ML-DSA-65's sizes, in suite 1, over ideal links. No process is copied, no source repeats and
no machine has a fault. In the derived form a signer reads no source and keeps nothing between sessions. It gets the request
(signer set and message) before its offer, the bytes of its handle and its salt are a keyed hash of this request, and it reveals
on no other. The coordinator is corrupt and asks for one approved message again and again. The adversary reads messages and the
shares of corrupt signers. A signer of Rime sends its piece of w under a pad, with a digest that binds the seed of the pad, and
the coordinator reports the sum. So three moves change w: other nonces, another pad, and another sum. A proof is ideal: a box
that holds all shares tells a signer the digests and the sum that the request gives. Replicated seeds are not played.
"Key" means a signature on a message that nobody approved, for the verifier of the package cryptography."""
from _rime_hosts import *

ASKS = 5  # the most sessions of a play


class Derives:
    """A process of the derived form. pinned names what it compares with the box before it reveals: digests, sum."""

    def __init__(self, key, i, S, message, pinned=()):
        self.key, self.x, self.S, self.message, self.pinned = key, Keeps(key.shares[i]), S, message, pinned

    def derived(self, purpose, size):
        return core.HK(b"derived", [self.x.a.key, purpose, core.set_code(self.S), self.message], size)

    def offer(self): return self.x.offer(self.derived(b"handle", 48))
    def commit(self, request): return self.x.commit(request[:64] + self.derived(b"salt", 32), self.derived(b"next", 48))
    def sign(self, request): return self.x.sign(request)

    def reveal(self, request):
        P, at = self.key.P, 64 + len(core.set_code(self.S))
        digests, total = request[at:at + 64 * P.T], request[at + 64 * P.T:][:sign.padded_size(P, P.K)]
        true = box(self.key, self.S, self.message) if self.pinned else None
        core.require("digests" not in self.pinned or digests == true[0], "a digest has no proof")
        core.require("sum" not in self.pinned or total == true[1], "the sum is not that of the proved commitments")
        return self.x.reveal(request, lambda gid, S, ctx, message: (S, ctx, message) == (self.S, b"", self.message))


class Cheats(sign.Signer):
    """A corrupt signer in session n. It keeps handle and salt, and takes other nonces under its digest, or another pad
    under its padded commitments."""

    def __init__(self, a, move, n):
        super().__init__(a)
        self.move, self.n = move, le(n, 1)

    def nonce(self, s, k):
        return super().nonce(Record(tk=core.HK(b"other", [s.tk, self.n])) if self.move == "nonces" else s, k)

    def commit(self, request, fresh):
        out, s = super().commit(request, fresh), self.states[request[:64]]
        if self.move == "pad":
            s.sd = core.HK(b"other", [s.sd, self.n], 48)
            s.cm = sign.commitment(self.g, self.i, s.sd)[0]
        return s.cm + out[64:]


def box(key, S, message):
    """The ideal proofs: what the signers in S commit to on this request if all of them derive."""
    co = committed({i: Derives(key, i, S, message) for i in S})
    return b"".join(m.cm for m in co.m.values()), core.pack(sum(m.sw for m in co.m.values()) % 2**sign.pad_bits(key.P), sign.pad_bits(key.P))


def ask(key, S, corrupt, form, pinned, message, move, n):
    """Session n on new processes. It gives the coordinator's record and the replies to Sign."""
    p = {i: Derives(key, i, S, message, pinned) if form == "derived" else Process(key.shares[i], Source(f"sound/{i}")) for i in S}
    for i in corrupt:  # It follows the code in the first session.
        p[i] = Derives(key, i, S, message)
        p[i].x = Cheats(key.shares[i], move if n else None, n)
    co = committed(p)
    if move == "sum" and n:  # The coordinator adds a vector of its own to the sum that it reports.
        co.m[S[0]].sw = co.m[S[0]].sw + core.unpack(fresh(f"shift/{n}", sign.padded_size(key.P, key.P.K)), sign.pad_bits(key.P))
    co = revealed(p, co, message)
    return co, {i: p[i].sign(co.asks[i]) for i in S}


def summed(key, corrupt, co, replies):
    """For each attempt that all honest signers answered: the challenge, and the sum of their responses less the masks that
    corrupt signers can form. Masks between honest signers cancel in this sum."""
    lb, known, honest = label(co), {l: key.shares[l] for l in corrupt}, [i for i in co.S if i not in corrupt]
    z = {i: responses(key.P, replies[i]) for i in honest}
    return {k: (co.picks[k].c, sum(unmasked(known, i, co.S, lb, k, z[i][k]) for i in honest) % q)
            for k in z[honest[0]] if all(k in x for x in z.values())}


def play(T, N, cheaters, form, pinned, move, seed):
    key = born(1, T, N, seed)
    S = tuple(range(1, T + 1))
    corrupt, seen = S[T - cheaters:], []
    for n in range(ASKS):
        message = b"two" if move == "message" and n % 2 else b"one"
        answers = summed(key, corrupt, *ask(key, S, corrupt, form, pinned, message, move, n))
        if any(forges(key, rest(key, corrupt, S), old, answers) for old in seen):
            return f"key after {n + 1} sessions"
        seen.append(answers)
    return "no key"


def repeats(T, N, seed):
    """Nobody cheats, and one request comes twice."""
    key = born(1, T, N, seed)
    S = tuple(range(1, T + 1))
    (co, a), (_, b) = (ask(key, S, (), "derived", ("digests", "sum"), b"one", None, n) for n in range(2))
    signature = co.finish(a)
    assert a == b and verifies(key.g, b"one", signature)
    return "equal replies and a signature"


BOTH = ("digests", "sum")
LINES = [
    ("derived, one corrupt signer takes other nonces", 2, 3, 1, "derived", (), "nonces"),
    ("the same at 3 of 5, beside two honest signers", 3, 5, 1, "derived", (), "nonces"),
    ("the same if proofs pin the digests alone", 2, 3, 1, "derived", ("digests",), "nonces"),
    ("control: proofs pin the digests and the sum", 2, 3, 1, "derived", BOTH, "nonces"),
    ("control: the same at 3 of 5", 3, 5, 1, "derived", BOTH, "nonces"),
    ("control: honest signers draw fresh bytes and forget", 2, 3, 1, "fresh", (), "nonces"),
    ("control: the same at 3 of 5", 3, 5, 1, "fresh", (), "nonces"),
    ("derived, one corrupt signer takes another pad, and proofs pin the sum alone", 2, 3, 1, "derived", ("sum",), "pad"),
    ("control: proofs pin the digests and the sum", 2, 3, 1, "derived", BOTH, "pad"),
    ("derived, no signer is corrupt, the coordinator reports another sum", 2, 3, 0, "derived", (), "sum"),
    ("the same at 3 of 5", 3, 5, 0, "derived", (), "sum"),
    ("control: proofs pin the digests and the sum", 2, 3, 0, "derived", BOTH, "sum"),
    ("control: fresh bytes", 2, 3, 0, "fresh", (), "sum"),
    ("control, none of the three moves: derived, two approved messages in turn", 2, 3, 0, "derived", (), "message"),
]

if __name__ == "__main__":
    print(f"2 of 3 unless said, three keys a line, up to {ASKS} sessions.")
    results = each([(play, *line[1:], f"derived/{seed}") for line in LINES for seed in range(3)])
    for n, line in enumerate(LINES):
        got = results[3 * n:3 * n + 3]
        print(f"{line[0]}: {tally(got)}")
        assert all(x.startswith("key") != line[0].startswith("control") for x in got), line[0]
    for T, N in ((2, 3), (3, 5)):
        print(f"honest runs under proofs, {T} of {N}, one request twice: {tally(each([(repeats, T, N, f'derived/{seed}') for seed in range(3)]))}")
