"""Each part of the compiler against copies and repeats is needed.

Run: python3 randomness-compiler.py
Models: a commit, reveal and respond signer with local Gaussian nonces and no rejection, over ML-DSA-65's ring, with
three signers. Party 0 is corrupt, party 1 is copied or repeats its source, and party 2 is honest.
Hedges: 'strings' (the nonce is derived from fresh strings of all signers) and 'echo' (each message is encrypted under
a key made of the other signers' tags on the transcript, and each party sends its own tags beside it). The attacker is
the coordinator with party 0. It sees all ciphertexts and tags and tries each pair of tags as a key. Hashes are
SHAKE256. A process takes each step once. The goal is party 1's key piece. Two plays take the waiting form of the echo, where a message leaves in the
clear once the party holds the valid tags of the others. The last two lines judge what an honest coordinator opens.
"""
import copy
import pickle

import numpy as np

from _mldsa65 import *

H = lambda *parts: shake256(repr(parts).encode(), 32)
xor = lambda a, b: bytes(np.frombuffer(a, np.uint8) ^ np.frombuffer(b, np.uint8))


def seal(key, message):
    data = b"plain:" + pickle.dumps(message)
    return xor(data, shake256(key, len(data)))


def unseal(key, box):
    data = xor(box, shake256(key, len(box)))
    return pickle.loads(data[6:]) if data[:6] == b"plain:" else None


class Refused(Exception):
    pass


class Party:
    def __init__(self, i, A, piece, lasting, pair, strings, echo):
        self.i, self.A, self.piece, self.lasting, self.pair = i, A, piece, lasting, pair
        self.strings, self.echo = strings, echo

    def draw(self, label):
        rng = np.random.default_rng(list(H(self.seed, label)))
        self.y = np.rint(rng.normal(0, 7e4, (L, N))).astype(np.int64)
        self.w = (apply(self.A, self.y) + np.rint(rng.normal(0, 1.4e4, (K, N))).astype(np.int64)) % Q

    def start(self, fresh):
        self.steps = ["commit", "reveal", "respond"]
        self.seed, self.string = H(self.lasting, fresh, "seed"), H(self.lasting, fresh, "string")
        if not self.strings:
            self.draw(b"")
        return self.string

    def turn(self, step):
        if self.steps[:1] != [step]:
            raise Refused
        self.steps.pop(0)

    def send(self, message):
        """The message as it leaves, and this party's tags on its transcript."""
        if not self.echo:
            return message, {}
        a, b = (H(k, j, self.i, self.view) for j, k in self.pair.items())
        held = lambda tags: message if set(tags) == {a, b} else None  # the party's answer to the tags that it is handed
        out = held if self.echo == "waiting" else seal(xor(a, b), message)
        return out, {j: H(k, self.i, j, self.view) for j, k in self.pair.items()}

    def commit(self, strings, mu):
        self.turn("commit")
        assert strings[self.i] == self.string
        self.view, self.mu = H(strings, mu), mu
        if self.strings:
            self.draw(self.view if self.strings is True else H(strings[:2], mu))  # a control leaves out party 2's string
        return self.send(H(self.w.tobytes()))

    def reveal(self, commitments):
        self.turn("reveal")
        self.view, self.commitments = H(self.view, commitments), commitments
        return self.send(self.w)

    def respond(self, ws):
        self.turn("respond")
        assert len(ws) == len(self.commitments) == 3 and all(H(w.tobytes()) == c for w, c in zip(ws, self.commitments))
        self.view = H(self.view, [w.tobytes() for w in ws])
        c = challenge(self.mu, high(sum(ws)))[1]
        return self.send((c, self.y + zmul(c, self.piece)))


class Coordinator:
    """Keeps every tag that it has seen or can compute with party 0's keys, and opens what these open."""

    def __init__(self, corrupt):
        self.corrupt, self.tags = corrupt, {(i, j): [] for i in range(3) for j in range(3)}

    def round(self, parties, step):
        sent = [step(p) for p in parties]
        for p, (_, tags) in zip(parties, sent):
            for j, tag in tags.items():
                self.tags[p.i, j].append(tag)
            if p.echo and p.i != 0:
                self.tags[0, p.i].append(H(self.corrupt.pair[p.i], 0, p.i, p.view))
        return [self.read(p.i, m) if p.echo else m for p, (m, _) in zip(parties, sent)]

    def read(self, i, box):
        j, k = (x for x in range(3) if x != i)
        for a in self.tags[j, i]:
            for b in self.tags[k, i]:
                if (message := box((a, b)) if callable(box) else unseal(xor(a, b), box)) is not None:
                    return message
        return None


def world(seed, strings, echo):
    rng = np.random.default_rng(seed)
    A, keys = expand_a(rng.bytes(32)), {(a, b): rng.bytes(32) for a in range(3) for b in range(a)}
    pair = lambda i: {j: keys[max(i, j), min(i, j)] for j in range(3) if j != i}
    parties = [Party(i, A, rng.integers(-4, 5, (L, N)), rng.bytes(32), pair(i), strings, echo) for i in range(3)]
    return rng, parties, Coordinator(parties[0])


def finish_session(net, parties, commitments):
    ws = net.round(parties, lambda p: p.reveal(commitments))
    return ws, net.round(parties, lambda p: p.respond(ws))


def recovers(a, b, piece):
    if a is None or b is None or (a[0] == b[0]).all():
        return False
    return bool((divide(a[1] - b[1], a[0] - b[0]) == piece).all())


def copy_of_one(seed, strings, echo, late=False):
    """Copy party 1 after its commitment, replay party 2's messages, and change the corrupt party's nonce."""
    rng, P, net = world(seed, strings, echo)
    U, mu = [p.start(rng.bytes(32)) for p in P], rng.bytes(64)
    c = net.round(P, lambda p: p.commit(U, mu))
    twin = copy.deepcopy(P[1])
    w, z = finish_session(net, P, c)
    P[0].draw(b"other")
    net.round([twin], lambda p: p.reveal([H(P[0].w.tobytes()), c[1], c[2]]))
    stored = []
    second = net.round([twin], lambda p: stored.append(p.respond([P[0].w, w[1], w[2]])) or stored[0])[0]
    if late:  # party 2 is corrupted afterwards, and its lasting pair key gives the missing tag
        net.tags[2, 1].append(H(P[2].pair[1], 2, 1, twin.view))
        second = net.read(1, stored[0][0])
    return recovers(z[1], second, P[1].piece)


def repeat_at_one(seed, strings, echo):
    """Party 1's source repeats in two sessions on one message. Party 0 repeats too, so only party 2 is fresh."""
    rng, P, net = world(seed, strings, echo)
    stuck, mu, z = [rng.bytes(32), rng.bytes(32)], rng.bytes(64), []
    for _ in range(2):
        U = [p.start(stuck[p.i] if p.i < 2 else rng.bytes(32)) for p in P]
        z.append(finish_session(net, P, net.round(P, lambda p: p.commit(U, mu)))[1][1])
    return recovers(*z, P[1].piece)


def repeat_and_replay(seed, strings, echo):
    """Party 1's source repeats, and its second process gets party 2's recorded string and messages."""
    rng, P, net = world(seed, strings, echo)
    stuck, mu = rng.bytes(32), rng.bytes(64)
    U = [p.start(stuck if p.i == 1 else rng.bytes(32)) for p in P]
    c = net.round(P, lambda p: p.commit(U, mu))
    w, z = finish_session(net, P, c)
    again = Party(1, P[1].A, P[1].piece, P[1].lasting, P[1].pair, strings, echo)
    again.start(stuck)
    net.round([again], lambda p: p.commit(U, mu))
    P[0].draw(b"other")
    net.round([again], lambda p: p.reveal([H(P[0].w.tobytes()), c[1], c[2]]))
    return recovers(z[1], net.round([again], lambda p: p.respond([P[0].w, w[1], w[2]]))[0], P[1].piece)


def stored_copy(seed, echo, falls):
    """A copy of party 1 is stored after its commitment. It runs on after the session, and after party 2 has fallen."""
    rng, P, net = world(seed, True, echo)
    U, mu = [p.start(rng.bytes(32)) for p in P], rng.bytes(64)
    c = net.round(P, lambda p: p.commit(U, mu))
    twin = copy.deepcopy(P[1])
    w, z = finish_session(net, P, c)
    P[0].draw(b"other")

    def step(act):
        out = act(twin)
        if falls:
            net.tags[2, 1].append(H(P[2].pair[1], 2, 1, twin.view))
        return out

    if net.round([twin], lambda p: step(lambda p: p.reveal([H(P[0].w.tobytes()), c[1], c[2]])))[0] is None and echo == "waiting":
        return False  # the copy does not take its step without the tags
    return recovers(z[1], net.round([twin], lambda p: step(lambda p: p.respond([P[0].w, w[1], w[2]])))[0], P[1].piece)


def garbled(seed, lies):
    """An honest coordinator opens party 1's commitment under the tags that it got. True if the result is garbage."""
    rng, P, _ = world(seed, True, True)
    U, mu = [p.start(rng.bytes(32)) for p in P], rng.bytes(64)
    sent = [p.commit(U, mu) for p in P]
    tag = rng.bytes(32) if lies else sent[0][1][1]
    return unseal(xor(tag, sent[2][1][1]), sent[1][0]) != H(P[1].w.tobytes())


def copy_of_both(seed, strings, echo, copied=True):
    """Both honest parties are copied after their commitments. A control asks the same processes again."""
    rng, P, net = world(seed, strings, echo)
    U, mu = [p.start(rng.bytes(32)) for p in P], rng.bytes(64)
    c = net.round(P, lambda p: p.commit(U, mu))
    twins = copy.deepcopy(P) if copied else [copy.deepcopy(P[0]), *P[1:]]
    z = finish_session(net, P, c)[1]
    twins[0].draw(b"other")
    try:
        again = finish_session(net, twins, [H(twins[0].w.tobytes()), c[1], c[2]])[1]
    except Refused:
        return False
    return recovers(z[1], again[1], P[1].piece)


SEEDS = range(5)
plays = [
    ("party 1 copied after its commitment", copy_of_one, lambda strings, echo: echo),
    ("party 1's source repeats", repeat_at_one, lambda strings, echo: strings),
    ("both honest parties copied", copy_of_both, lambda strings, echo: False),
    ("party 1's source repeats, and party 2 is replayed", repeat_and_replay, lambda strings, echo: echo),
]
for name, play, safe in plays:
    for strings in (False, True):
        for echo in (False, True):
            results = {play(seed, strings, echo) for seed in SEEDS}
            assert len(results) == 1
            hedges = " and ".join(w for w, on in (("strings", strings), ("echo", echo)) if on) or "no hedge"
            report("mend" if safe(strings, echo) else "event", f"{name}; {hedges}; five seeds", results.pop())
report("control", "no copy, the same processes are asked again; no hedge; five seeds", any(copy_of_both(seed, False, False, False) for seed in SEEDS))
for echo in (False, True):
    blind = all(repeat_at_one(seed, "without party 2", echo) for seed in SEEDS)
    report("event", f"party 1's source repeats; strings without party 2's{' and echo' * echo}; five seeds", blind)
late = all(copy_of_one(seed, True, True, late=True) for seed in SEEDS)
report("event", "party 1 copied; strings and echo; party 2 corrupted later, lasting pair keys; five seeds", late)
for echo, name in ((True, "sealed"), ("waiting", "waiting")):
    report("event", f"a stored copy of party 1 runs on under forged tags, party 2 corrupted before; {name} echo; five seeds",
           all(stored_copy(seed, echo, True) for seed in SEEDS))
    report("control", f"the same, party 2 not corrupted; {name} echo; five seeds", any(stored_copy(seed, echo, False) for seed in SEEDS))
words = ("garbage", "the message")
report("event", "party 0 sends one false tag, and party 1's sealed message is opened; five seeds", all(garbled(seed, True) for seed in SEEDS), words)
report("control", "the same with the true tag; five seeds", any(garbled(seed, False) for seed in SEEDS), words)
