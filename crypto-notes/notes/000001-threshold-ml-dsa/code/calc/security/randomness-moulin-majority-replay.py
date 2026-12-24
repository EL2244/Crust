"""Majority Moulin at f = 1: one repeat or copy at one party gives its share, and with one more share the key.

Run: python3 randomness-moulin-majority-replay.py
Models: the part of a batch of specs/moulin-majority.md that touches the mask of the key, at 3 of 3, modulo the 44-bit
prime P. A party draws one public nonce. Run keys hash the pairwise keys and all nonces, and give dealt points and
pads. The coordinator returns x - xhat, and each party sends its part of sum g x_k shat_k* less a mask under a pad that
cancels in the sum. At the commit point it erases its run keys and tags the others, and on their tags it sends its
share of s - shat. A process takes each step once, and discloses its run keys only before it commits. The nonce x is
ideal, and all other rounds are left out. The coordinator records a batch, reports a failure to all its processes, and
then drives one party alone on the replies: a new process on the same bytes, or a copy from before the commit point.
Route A: it reports a failure, and the party discloses its run keys.
Route B: it adds 1 to one value of x - xhat in each attempt, and subtracts the two answers. Each attempt shows one of
the five polynomials of the mask, so the share of s1 takes one hit in a batch of eight and two in a batch of four.
Route B with weights: it adds 9^k / g_k at polynomial k of one attempt. This shows the sum of 9^k times the share, two
such sums give the sum of 9^k s_k, and its digits are the key. So the key takes one hit at a party in any batch.
Control: the source is fresh.
Mend: each message is sealed under the other parties' tags on the transcript, which the attacker holds for recorded
transcripts and for corrupt parties alone.
"""
import copy

import numpy as np

from _mldsa65 import *

P, PARTIES, SCALE = 240 * Q * 2**13 + 1, (1, 2, 3), [5] * L + [20] * K
H = lambda *parts: shake256(repr(parts).encode(), 32)
others = lambda i: [j for j in PARTIES if j != i]


def stream(key, label, shape):
    data = shake256(key + repr(label).encode(), 8 * int(np.prod(shape)))
    return (np.frombuffer(data, dtype="<u8") % P).astype(object).reshape(shape)


def product(a, b):
    """The product in Z_P[X]/(X^256 + 1), as one long multiplication."""
    join = lambda v: int.from_bytes(b"".join(int(x).to_bytes(13, "little") for x in v % P), "little")
    f = (join(a) * join(b)).to_bytes(13 * 2 * N, "little")
    c = np.array([int.from_bytes(f[13 * i:13 * i + 13], "little") for i in range(2 * N)], dtype=object)
    return (c[:N] - c[N:]) % P


def point(i, keys, label, shape):
    """Party i's point of a dealt value. Each dealer's line passes through stream values at the two other parties."""
    own = interpolate(others(i), [stream(keys[j], (label, i, j), shape) for j in others(i)], i, P)
    return (own + sum(stream(keys[j], (label, j, i), shape) for j in others(i))) % P


class Party:
    def __init__(self, i, pair, share, sealed):
        self.i, self.pair, self.share, self.sealed = i, pair, share, sealed

    def start(self, fresh, nonces):
        """False if the list lacks the party's own nonce."""
        self.rid = self.view = H(nonces)
        self.keys, self.stage = {j: H(k, self.rid) for j, k in self.pair.items()}, "dealt"
        self.mask = point(self.i, self.keys, "shat", (L + K, N))
        return nonces[self.i] == H("nonce", fresh)

    def tag(self, label, a, b, context):
        return H(self.pair[a if b == self.i else b], label, a, b, context)

    def send(self, label, context, message):
        """The message with the key that opens it, and the party's tags toward the others."""
        lock = H([self.tag(label, j, self.i, context) for j in others(self.i)]) if self.sealed else None
        return lock, message, {j: self.tag(label, self.i, j, context) for j in others(self.i)}

    def turn(self, stages, then):
        fits, self.stage = self.stage in stages, then if self.stage in stages else self.stage
        return fits

    def products(self, opened):
        if not self.turn(["dealt"], "checked"):
            return None
        self.view = H(self.view, opened.tolist())
        x = point(self.i, self.keys, "xhat", opened.shape) + opened
        u = np.array([sum(g * product(p, conjugate(m)) for g, p, m in zip(SCALE, row, self.mask)) for row in x])
        pad = sum((1 if j > self.i else -1) * stream(k, "pad", u.shape) for j, k in self.keys.items())
        weight = lagrange(PARTIES, 0, P)[self.i - 1]
        return self.send("view", self.view, (weight * (u - point(self.i, self.keys, "mask", u.shape)) + pad) % P)

    def commit(self):
        if not self.turn(["checked"], "committed"):
            return None
        self.keys, self.view = None, H(self.view, "sums")
        return self.send("view", self.view, {j: self.tag("committed", self.i, j, self.view) for j in others(self.i)})

    def load(self, tags):
        if not self.turn(["committed"], "ready") or any(tags[j] != self.tag("committed", j, self.i, self.view) for j in others(self.i)):
            return None
        self.view = H(self.view, "committed")
        return self.send("view", self.view, (self.share - self.mask) % P)

    def disclose(self):
        if not self.turn(["dealt", "checked"], "dropped"):
            return None
        keys, self.keys = self.keys, None
        return self.send("failed", self.rid, keys)


def read(sent, i, tags):
    """Opens a message if it is not sealed, or if the attacker holds one tag of each other party that fits."""
    lock, message, _ = sent
    a, b = others(i)
    return message if lock is None or any(H([x, y]) == lock for x in tags[a, i] for y in tags[b, i]) else None


def weighed(share):
    return sum(9 ** k * share[k] for k in range(L + K)) % P


def shown_by(h, parties, corrupt, route, event, attempts, hits, rng):
    """One recorded batch, then party h alone. Its share of s1, or on the route with weights one sum of its share."""
    tags = {(i, j): [] for i in PARTIES for j in others(i)}

    def collect(sent):
        for i, out in sent.items():
            for j, t in (out[2] if out else {}).items():
                tags[i, j].append(t)
        return {i: out and read(out, i, tags) for i, out in sent.items()}

    fresh = {i: rng.bytes(32) for i in PARTIES}
    nonces = {i: H("nonce", fresh[i]) for i in PARTIES}
    assert all(p.start(fresh[i], nonces) for i, p in parties.items())
    early = copy.deepcopy(parties[h])
    xhat = interpolate([1, 2], [point(i, parties[i].keys, "xhat", (attempts, L + K, N)) for i in (1, 2)], 0, P)
    opened = (np.rint(rng.normal(0, 687338, xhat.shape)).astype(np.int64) - xhat) % P
    recorded = collect({i: p.products(opened) for i, p in parties.items()})[h]
    late = copy.deepcopy(parties[h])
    echo = collect({i: p.commit() for i, p in parties.items()})
    load = collect({i: p.load({j: echo[j][i] for j in others(i)}) for i, p in parties.items()})[h]
    assert recorded is not None and load is not None
    assert not any(collect({i: p.disclose() for i, p in parties.items()}).values())

    def again():
        if event == "copy":
            return copy.deepcopy(late if route == "A" else early)
        p, drawn, listed = Party(h, parties[h].pair, parties[h].share, parties[h].sealed), fresh[h], dict(nonces)
        if event == "fresh":
            drawn = rng.bytes(32)
            assert not p.start(drawn, listed)
            listed[h] = H("nonce", drawn)
        assert p.start(drawn, listed)
        return p

    def answer(label, context, sent):
        for j in corrupt:
            tags[j, h].append(parties[j].tag(label, j, h, context))
        return read(sent, h, tags)

    def moved_by(p, moves):
        """The change of the party's message, less its weight, when x - xhat moves at the places (attempt, polynomial)."""
        moved = opened.copy()
        for (a, k), by in moves.items():
            moved[a, k, 0] = (moved[a, k, 0] + by * pow(SCALE[k], -1, P)) % P
        new = answer("view", H(p.rid, moved.tolist()), p.products(moved))
        return None if new is None else conjugate((new - recorded) * pow(lagrange(PARTIES, 0, P)[h - 1], -1, P) % P)

    if route == "A":
        p = again()
        keys = answer("failed", p.rid, p.disclose())
        return None if keys is None else (load[:L] + point(h, keys, "shat", (L + K, N))[:L]) % P
    if route == "B with weights":
        change = moved_by(again(), {(0, k): 9 ** k for k in range(L + K)})
        return None if change is None else (weighed(load) + change[0]) % P
    mask = np.zeros((L, N), dtype=object)
    for hit in range(hits):
        part = range(hit * attempts, min(L, (hit + 1) * attempts))
        if (change := moved_by(again(), {(k % attempts, k): SCALE[k] for k in part})) is None:
            return None
        for k in part:
            mask[k] = change[k % attempts] * pow(SCALE[k], -1, P) % P
    return (load[:L] + mask) % P


def play(hit, corrupt, route, event="repeat", sealed=False, attempts=8, hits=1):
    """With one hit party and nobody corrupt the judge compares shares, and else it asks for a forgery."""
    rng = np.random.default_rng(1)
    key = Key(rng)
    s, slope = np.concatenate([key.s1, key.s2]).astype(object), stream(rng.bytes(32), "slope", (L + K, N))
    pair = {(i, j): rng.bytes(32) for i in PARTIES for j in PARTIES if i < j}
    parties = {i: Party(i, {j: pair[min(i, j), max(i, j)] for j in others(i)}, (s + i * slope) % P, sealed) for i in PARTIES}
    weights = route == "B with weights"
    got = {j: weighed(parties[j].share) if weights else parties[j].share[:L] for j in corrupt}
    for h in hit:
        got[h] = shown_by(h, parties, corrupt, route, event, attempts, hits, rng)
    if any(v is None for v in got.values()):
        return False
    if len(got) == 1:
        return bool((got[hit[0]] == parties[hit[0]].share[:L]).all())
    s1 = interpolate(list(got), list(got.values()), 0, P)
    if weights:
        digits = (s1 + (9 ** (L + K) - 1) // 2) % P
        s1 = np.array([digits // 9 ** k % 9 - 4 for k in range(L)])
    return forges(key.pk, centre(s1, P).astype(np.int64), rng)


for route, attempts in (("A", 8), ("B", 8), ("B with weights", 4)):
    for hit, corrupt, text in (([1], [2], "at one party beside one curious party"), ([1, 3], [], "at two parties, in two batches, nobody corrupt")):
        for event in ("repeat", "copy"):
            report("event", f"route {route}, {attempts} attempts, a {event} {text}: forgery", play(hit, corrupt, route, event, attempts=attempts))
            report("mend", f"route {route}, the same in the sealed form", play(hit, corrupt, route, event, True, attempts))
        report("control", f"route {route}, the same with fresh sources", play(hit, corrupt, route, "fresh", attempts=attempts))
report("event", "route A, 4 attempts, one repeat, nobody corrupt: the share of s1", play([1], [], "A", attempts=4))
report("event", "route B, 8 attempts, one repeat, nobody corrupt: the share of s1", play([1], [], "B"))
report("event", "route B, 4 attempts, two repeats, nobody corrupt: the share of s1", play([1], [], "B", attempts=4, hits=2))
report("control", "route B, 4 attempts, one repeat: the share of s1", play([1], [], "B", attempts=4))
