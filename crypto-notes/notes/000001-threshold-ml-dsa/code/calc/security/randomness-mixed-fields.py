"""Kinds of field under masks, mixed: four rules, and what opens slot by slot on link keys.

Run: python3 randomness-mixed-fields.py
Models: three signers over ML-DSA-65's ring. Party 0 is corrupt, party 2 is good and answers each round once, and party 1
is the target. Nodes, tags, masks, pads and coins are SHAKE256 values. The attacker is the coordinator with party 0.
The play on kept terms is on one value modulo q.
The second part lists all states of three and four senders on link keys, with sender 0 as owner or keeper, and reads by
linear algebra modulo 257 what the messages of one slot show of the values of honest senders.
"""
import itertools

import numpy as np

from _mldsa65 import *

H = lambda *parts: shake256(repr(parts).encode(), 32)


def stream(key, node, slot, shape):
    raw = np.frombuffer(shake256(H("mask", key, node, slot), 8 * int(np.prod(shape))), dtype=np.uint64)
    return (raw % Q).astype(np.int64).reshape(shape)


class World:
    def __init__(self, seed):
        self.rng = rng = np.random.default_rng(seed)
        self.A, self.pair = expand_a(rng.bytes(32)), {(0, 1): rng.bytes(32), (0, 2): rng.bytes(32), (1, 2): rng.bytes(32)}
        self.piece, self.base, self.mu = rng.integers(-4, 5, (L, N)), rng.bytes(32), rng.bytes(64)  # base: the key of the base's tag on private messages
        self.tagged = {}

    def session(self):
        self.seed, self.root = self.rng.bytes(32), self.rng.bytes(32)
        return self.root

    def mask(self, i, node, slot, shape):
        return sum((1 if i < j else -1) * stream(self.pair[min(i, j), max(i, j)], node, slot, shape) for j in range(3) if j != i) % Q

    def good(self, r, node):
        """Party 2 takes one node in each round of a session."""
        return self.tagged.setdefault((self.root, r), node) == node

    def filler(self, node, shape):
        return stream(self.seed, node, "abort", shape)


def clear_after_abort(seed, rule):
    """No clone. Party 2 deals the nonce of party 1 in a private message with a tag. The response leaves in the clear
    behind the echo. The coordinator hands on a ciphertext of its own, under its digest, and the tag fails in secret."""
    w = World(seed)
    root, nonce, tag = w.session(), np.zeros((L, N), np.int64), bytes(32)
    node = H(root, H("digest", nonce.tobytes(), tag))
    abort = tag != H("tag", w.base, nonce.tobytes())
    c = challenge(w.mu, high(apply(w.A, nonce)))[1]
    assert w.good(1, node)
    z = w.filler(node, (L, N)) if abort and rule else (nonce + mul(c, w.piece)) % Q
    return bool((divide(z - nonce, c) == w.piece).all())


def kept_after_abort(seed, rule):
    """No clone. In each session party 2 sends a long-term point under a pad and a tag, and party 1 keeps the point that it
    reads under its masks, against the negative that party 2 sends. One bit of the ciphertext is flipped in each session."""
    w = World(seed)
    point, bits = int(w.rng.integers(Q)), []
    for b in range(23):
        root = w.session()
        pad = int.from_bytes(H("pad", root)[:3], "little") % (1 << 23)
        box, tag = point ^ pad, H("tag", w.base, root, point ^ pad)
        box ^= 1 << b
        node = H(root, H("digest", box, tag))
        abort = tag != H("tag", w.base, root, box)
        own = int(w.filler(node, (1,))[0]) if abort and rule else (box ^ pad) % Q
        kept = (own + w.mask(1, node, "kept", (1,))[0]) % Q
        assert w.good(1, node)
        others = (-point + w.mask(2, node, "kept", (1,))[0] + w.mask(0, node, "kept", (1,))[0]) % Q
        reply = (others + (1 << b)) % Q
        bits.append(int((reply + kept) % Q == 0))  # the verdict in the clear
    return sum(x << b for b, x in enumerate(bits)) == point


def torn_table(seed, torn, form):
    """No clone. The first message is the piece plus the image of fresh coins under a public table, whose digest is a
    derived value that the node hashes. The build of party 1 holds zeros in place of the table."""
    w = World(seed)
    root, table = w.session(), w.rng.integers(1, Q, N)
    mine = np.zeros(N, np.int64) if torn else table
    node = H(root, H("table", mine.tobytes()))
    image = mul(mine, stream(w.seed, node, "coins", (L, N)))
    y = image % Q if form == "public" else (w.piece + image) % Q
    w.good(1, H(root, H("table", table.tobytes())))
    if form == "masked":
        y = (y + w.mask(1, node, "sum", (L, N)) + stream(w.pair[0, 1], node, "sum", (L, N))) % Q
        if w.good(1, node):
            return False  # the node settles, and only the sum with the message of party 2 shows
    return bool((centre(y) == w.piece).all())


TWIST = np.exp(1j * np.pi * np.arange(N) / N)
spectrum = lambda a: np.fft.fft(a * TWIST)


def own_opener(seed, public, count=20000):
    """Clones. Round 1 fixes a nonce and sends a commitment in the clear. Round 2 has a secret accept bit, and the opener
    leaves under gates, with a uniform element in its place after a rejection. Round 3 tests the listed opener in the
    clear, against memory or against the commitment. The opener opens once, and clones then take other challenges."""
    w = World(seed)
    spec = spectrum(w.piece)

    def second(root, y, opener, digest):
        node, c = H(root, digest), sample_in_ball(digest)
        z = y + np.rint((np.fft.ifft(spectrum(c) * spec) / TWIST).real).astype(np.int64)
        return node, c, opener if np.abs(z).max() < GAMMA1 - BETA else H(w.seed, node, "abort")

    def verdicts(root, y, opener, listed, n):
        cs, bits = np.zeros((n, N)), np.zeros(n)
        for k in range(n):
            node, cs[k], entry = second(root, y, opener, w.rng.bytes(48))
            assert not w.good(2, node)  # party 2 sends no gate here, so this node never settles
            bits[k] = H("commit", listed) == H("commit", opener) if public else listed == entry
        return cs, bits

    for _ in range(200 if public else 1500):
        root, y, opener = w.session(), w.rng.integers(-GAMMA1 + 1, GAMMA1 + 1, (L, N)), w.rng.bytes(32)
        node, _, opened = second(root, y, opener, w.rng.bytes(48))
        assert w.good(2, node)
        if opened == opener and 0.3 < verdicts(root, y, opener, opened, 40)[1].mean() < 0.7:
            break
    else:
        return False  # no session whose clear verdict varies
    cs, bits = verdicts(root, y, opener, opened, count)
    x, v = np.concatenate([cs, np.ones((count, 1))], 1), np.zeros(N + 1)
    for _ in range(30):
        p = 1 / (1 + np.exp(-np.clip(x @ v, -30, 30)))
        v += np.linalg.solve(x.T @ (x * (p * (1 - p))[:, None]) + 1e-3 * np.eye(N + 1), x.T @ (bits - p) - 1e-3 * v)
    u = v[:N] / np.std(v[:N]) * np.sqrt(20 / 3)
    scale = min(np.linspace(0.85, 1.15, 301), key=lambda a: np.abs(a * u - np.rint(a * u)).sum())
    guess = conjugate(np.rint(scale * u).astype(np.int64))
    turns = [np.concatenate([-guess[N - k:], guess[:N - k]]) for k in range(N)]
    return any((sign * t == p).all() for t in turns for sign in (1, -1) for p in w.piece)


def run(kind, text, play, seeds=5):
    results = {play(seed) for seed in range(seeds)}
    assert len(results) == 1, text
    report(kind, f"{text}; {seeds} seeds", results.pop())


run("event", "a clear field after a failed secret verdict, formed as for a pass: key piece, no clone", lambda s: clear_after_abort(s, False))
run("mend", "the same with a uniform element in its place", lambda s: clear_after_abort(s, True))
run("event", "a kept term after a failed secret verdict, formed from the failed state: a long-term point from 23 sessions, no clone", lambda s: kept_after_abort(s, False))
run("mend", "the same with a uniform element in its place", lambda s: kept_after_abort(s, True))
run("event", "the listed opener is tested against memory after a secret verdict: a polynomial of the piece up to a turn, 20,000 clones", lambda s: own_opener(s, False), 3)
run("mend", "the same with the test against the commitment", lambda s: own_opener(s, True), 3)
run("event", "a clear first message on a torn table: key piece, no clone", lambda s: torn_table(s, True, "clear"))
run("control", "the same with the true table", lambda s: torn_table(s, False, "clear"))
run("mend", "the torn table with a first message that reads no secret of the record", lambda s: torn_table(s, True, "public"))
run("mend", "the torn table with the message under masks", lambda s: torn_table(s, True, "masked"))


def shown(rows, masks):
    """The linear forms in the values that the rows fix once all hidden masks are unknown. A row is masks, then values."""
    rows, at = [list(r) for r in rows], 0
    for col in range(len(rows[0]) if rows else 0):
        pivot = next((k for k in range(at, len(rows)) if rows[k][col] % 257), None)
        if pivot is None:
            continue
        rows[at], rows[pivot] = rows[pivot], rows[at]
        inv = pow(rows[at][col], -1, 257)
        rows[at] = [v * inv % 257 for v in rows[at]]
        for k in range(len(rows)):
            if k != at and rows[k][col] % 257:
                f = rows[k][col]
                rows[k] = [(a - f * b) % 257 for a, b in zip(rows[k], rows[at])]
        at += 1
    return [tuple(r[masks:]) for r in rows[:at] if not any(r[:masks])]


def states(n):
    """Who is honest, who has sent, and for each pair the key at each end: 0 if out, else the number of a hidden key."""
    pairs = list(itertools.combinations(range(n), 2))
    for up in itertools.product((1, 0), repeat=n):
        ways = [((0, 0),) if not (up[i] or up[j]) else ((1, 1), (1, 2)) if up[i] and up[j] else ((1, 1), (1, 2), (0, 0), (1, 0), (0, 1)) for i, j in pairs]
        for keys in itertools.product(*ways):
            end = {}
            for p, ((i, j), (a, b)) in enumerate(zip(pairs, keys)):
                end[i, j], end[j, i] = a and 2 * p + a, b and 2 * p + b
            for sent in itertools.product((1, 0), repeat=n):
                yield up, end, sent


def row(n, up, end, i, peers, value):
    r = [0] * (n * (n - 1) + n)
    for j in peers:
        if end[i, j]:
            r[end[i, j] - 1] = 1 if i < j else -1
    r[n * (n - 1) + i] = int(value and up[i])
    return r


def complete(n, up, end, sent):
    """Whether a part of the graph of hidden masks holds an honest sender and has no loose end."""
    edge = lambda i, j: end[i, j] and end[i, j] == end[j, i] and sent[j]
    for start in range(n):
        if up[start] and sent[start]:
            part, stack = {start}, [start]
            while stack:
                i = stack.pop()
                new = {j for j in range(n) if j != i and edge(i, j)} - part
                part |= new
                stack += new
            if all(not end[i, j] or edge(i, j) for i in part for j in range(n) if j != i):
                return True
    return False


for n in (3, 4):
    count = dict(states=0, early=0, mixed=0, keeper=0)
    m, bad = n * (n - 1), 0
    for up, end, sent in states(n):
        if not any(up):
            continue
        count["states"] += 1
        others = lambda i: [j for j in range(n) if j != i]
        tied = lambda i: all(sent[j] for j in others(i) if up[j] or end[i, j])
        whole = shown([row(n, up, end, i, others(i), True) for i in range(n) if sent[i]], m)
        whole = [f for f in whole if any(f)]
        bad += whole not in ([], [up]) or bool(whole) and not all(sent[i] and tied(i) for i in range(n) if up[i])
        bad += bool(whole) != complete(n, up, end, sent)
        star = shown([row(n, up, end, j, others(0) if j == 0 else [0], j == 0) for j in range(n) if sent[j]], m)
        star = [f for f in star if any(f)]
        bad += bool(star) and not (up[0] and sent[0] and tied(0))
        bad += bool(star) != bool(up[0] and sent[0] and all(not end[0, j] or end[0, j] == end[j, 0] and sent[j] for j in others(0)))
        count["early"] += bool(star) and not whole
        near = [j for j in others(0) if up[j] and end[j, 0] and end[j, 0] == end[0, j]]
        count["mixed"] += not up[0] and sent[0] and 0 < len(near) < sum(up) and all(end[0, j] == end[j, 0] and sent[j] for j in others(0) if end[0, j])
        slot = [row(n, up, end, j, others(j), True) for j in others(0) if sent[j]]
        seen = [f for f in shown(slot, m) if any(f)]
        if up[0]:
            both = [f for f in shown(slot + [row(n, up, end, 0, others(0), True)], m) if any(f)]
            bad += bool(seen) or both not in ([], [up]) or bool(both) and not all(all(sent[k] or k == 0 for k in others(i) if up[k] or end[i, k]) for i in range(n) if up[i])
        else:
            bad += seen not in ([], [up])
            count["keeper"] += bool(seen)
    print(f"slots   | {n} senders, {count['states']} states | claims that do not hold: {bad}")
    print(f"slots   | an entry of an honest sender opens and the sum does not: {count['early']} states")
    print(f"slots   | the star of a corrupted sender is complete on some honest senders and not all: {count['mixed']} states")
    print(f"slots   | the slot of a corrupted keeper shows the sum over honest senders: {count['keeper']} states")
