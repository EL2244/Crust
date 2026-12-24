"""A supply of prepared nonces beside consensus: who may spend it, and what forks, restarts and clones do to it (ideas/chain/every-block-keys.md).

Run: python3 attacks-chain-signer-supply.py   (a few seconds)

There are 25 validators and a quorum of 17. Key and nonces are Shamir shares modulo q, of degree 8 where a line says nothing else.
The key is a stock key of ML-DSA-65. A nonce is (y, y') with w = A y + y', for y at half the stock width and y' within 2,000, so nearly all attempts pass.
An honest party sends its point of w, and its point of z = y + c s1 once for a nonce, on the block that it reads.
With echoes it echoes one block for a height, keeps this mark on disk, and answers only on 17 echoes of its block.
In the parts on thresholds and forks an answer waits for no showings and no decoding on 17 points, as in the count of proofs/group-key.md, Theorem 8.
In the part on restarts and clones an attempt needs 17 holders that show one message (specs/group-key.md, section 3), and a process with no points shows nothing.
There a late party gets its point from nine holders, and files open under a key of which 17 parts are needed.
The adversary holds the cheaters' points and carries all messages. A fork is granted: it shows each honest party a final block of its choice.
"The key" means that OpenSSL's verifier takes its signature on a message that was never signed.
Ideal: dealing, help, signatures on echoes, lists and records, the hidden test, which lets points of z leave only if the attempt gives a signature, and check and replay of a batch.
"""
import copy

import numpy as np
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

import _mldsa65 as m
from _mldsa65 import K, L, N as DEG, Q
from _stock_judge import stock_takes

N, T, F = 25, 17, 8
rng = np.random.default_rng(5)
KEY = m.Key(rng)
OTHER = m.expand_a(bytes(32))
A, B = b"block", b"rival"


def share(v, degree):
    coef = [v % Q] + [rng.integers(0, Q, v.shape) for _ in range(degree)]
    return {i: sum(c * pow(i, e, Q) % Q for e, c in enumerate(coef)) % Q for i in range(1, N + 1)}


def opened(points, at=0):
    return m.interpolate(list(points), list(points.values()), at)


def backed(words, text, count):
    return len({i for i, x in filter(None, words) if x == text}) >= count


class Party:
    def __init__(self, i, key, nonce, echoes=False, files=False):
        self.i, self.key, self.echoes, self.matrix = i, key, echoes, KEY.A
        self.nonce, self.disk, self.restarted = nonce, {}, False
        if files:
            self.file_key = rng.integers(0, Q, 4)
            self.disk["file"] = (self.file_key, nonce)

    def restart(self, parts=(), lose=()):
        """Memory goes. The file opens if these parts of its key give the key."""
        self.nonce, self.restarted = None, True
        [self.disk.pop(x, None) for x in lose]
        if "file" in self.disk and parts and (opened(parts) == self.disk["file"][0]).all():
            self.nonce = self.disk["file"][1]

    def once(self, kind, text):
        """An echo of a block, or a signature on a record."""
        return (self.i, text) if self.disk.setdefault(kind, text) == text else None

    def commit(self):
        return (m.apply(self.matrix, self.nonce[0]) + self.nonce[1]) % Q

    def answer(self, block, echoes, c):
        if self.nonce is None or self.echoes and not backed(echoes, block, T):
            return None
        y, self.nonce = self.nonce[0], None
        self.disk.pop("file", None)
        return (y + m.mul(c, self.key)) % Q

    def reshare(self, block, echoes, listed):
        """Points of its share for the committee that the block names."""
        return share(self.key, T - 1) if backed(echoes, block, T) and listed in (None, block) else None

    def take_matrix(self, state, signed, tests):
        if not tests or backed(signed, state.tobytes(), F + 1):
            self.matrix = state


class Supply:
    """One nonce that passes on both blocks, dealt to the places in holders. The first f places are corrupt."""

    def __init__(self, f=F, degree=F, key_degree=None, need=0, holders=range(1, N + 1), **rules):
        while True:
            self.y, self.y2 = rng.integers(-2 ** 18, 2 ** 18, (L, DEG)), rng.integers(-2000, 2000, (K, DEG))
            self.w1 = m.high(m.apply(KEY.A, self.y) + self.y2)
            if all(self.finish(b, self.y + m.zmul(self.challenge(b), KEY.s1)) for b in (A, B)):
                break
        key, y, y2 = share(KEY.s1, key_degree or degree), share(self.y, degree), share(self.y2, degree)
        self.degree, self.need = max(degree, key_degree or 0), need
        self.bad = {i: (key[i], y[i], y2[i]) for i in range(1, f + 1)}
        self.good = [Party(i, key[i], (y[i], y2[i]) if i in holders else None, **rules) for i in range(f + 1, N + 1)]

    def challenge(self, block):
        return m.challenge(m.message_hash(KEY.pk, block), self.w1)[1]

    def finish(self, block, z):
        return m.finish(KEY.A, KEY.t1, self.w1, *m.challenge(m.message_hash(KEY.pk, block), self.w1), z)

    def echoes(self, block, parties, cheaters=True):
        return [p.once("echo", block) for p in parties] + [(i, block) for i in self.bad if cheaters]

    def help(self, parties):
        have = [p for p in parties if p.nonce is not None]
        for p in parties if len(have) > self.degree else ():
            if p.nonce is None and not p.restarted:
                p.nonce = tuple(opened({h.i: h.nonce[k] for h in have}, p.i) for k in (0, 1))

    def sign(self, block, parties, echoes=None, cheaters=True):
        """The response on this block from these honest parties and the cheaters, or None if the points are too few."""
        echoes, c = echoes or self.echoes(block, parties, cheaters), self.challenge(block)
        if sum(p.nonce is not None for p in parties) + len(self.bad) * cheaters < self.need:
            return None
        points = {p.i: z for p in parties for z in [p.answer(block, echoes, c)] if z is not None}
        points |= {i: (y + m.mul(c, k)) % Q for i, (k, y, _) in self.bad.items() if cheaters}
        return m.centre(opened(points)) if len(points) > self.degree else None

    def both(self, z, z2):
        return z is not None and z2 is not None and stock_takes(KEY.pk, m.divide(z - z2, self.challenge(A) - self.challenge(B)))

    def less_nonce(self, z, points):
        return stock_takes(KEY.pk, m.divide(z - opened(points | {i: y for i, (_, y, _) in self.bad.items()}), self.challenge(A)))


# ---- Thresholds

def few_holders(degree):
    """The cheaters see one response, and interpolate the nonce from their eight points."""
    s = Supply(degree=degree, key_degree=F)
    return s.less_nonce(s.sign(A, s.good), {})


def two_sets(f):
    s = Supply(f=f, degree=T - 1)
    return s.both(s.sign(A, s.good[:T - f]), s.sign(B, s.good[T - f:]))


def memories(count):
    s = Supply(f=0)
    return stock_takes(KEY.pk, m.centre(opened({p.i: p.key for p in s.good[:count]})))


def spoiled(f):
    """A product of degree 16 opens from the first 17 answers, and those of cheaters come first. One of them is false. The check fails, and the replay names the liar, who is ignored from then on."""
    ignored = set()
    while True:
        a, b = (share(rng.integers(0, Q, 1), F) for _ in range(2))
        points = {i: a[i] * b[i] % Q for i in range(1, N + 1) if i not in ignored}
        true, liar = opened(points), next((i for i in range(1, f + 1) if i not in ignored), None)
        if liar:
            points[liar] = (points[liar] + 1) % Q
        if opened(dict(list(points.items())[:T])) == true:
            return len(ignored)
        ignored.add(liar)


# ---- Forks

def fork(echoes):
    """Nine honest parties read one branch and eight the other."""
    s = Supply(echoes=echoes)
    return s.both(s.sign(A, s.good[:9]), s.sign(B, s.good[9:]))


def lost_mark(lose):
    """One of the nine restarts after its echo, and is asked to echo the rival."""
    s = Supply(echoes=True)
    first = s.echoes(A, s.good[:9])
    s.good[0].restart(lose=lose)
    return s.both(s.sign(A, s.good[1:9], first), s.sign(B, [s.good[0], *s.good[9:]]))


def two_records(lose):
    """A party signs a record beside eight honest parties, restarts, and is asked to sign a rival record beside the other eight."""
    s = Supply()
    first = [p.once("record", A) for p in s.good[:9]] + [(i, A) for i in s.bad]
    s.good[0].restart(lose=lose)
    return backed(first, A, T) and backed([p.once("record", B) for p in [s.good[0], *s.good[9:]]] + [(i, B) for i in s.bad], B, T)


def false_committee(listed):
    """The stored key has degree 16. Nine honest parties read and echo a branch that names strangers as the next committee."""
    s = Supply(key_degree=T - 1)
    echoes = s.echoes(b"strangers", s.good[:9])
    dealt = {p.i: opened(d) for p in s.good[:9] for d in [p.reshare(b"strangers", echoes, listed)] if d}
    return stock_takes(KEY.pk, m.centre(opened(dealt | {i: k for i, (k, _, _) in s.bad.items()})))


def false_matrix(tests):
    """A newcomer syncs a state with another matrix, which the eight cheaters have signed. Its point of w less the true point is (A' - A) times its point of y."""
    s = Supply()
    p = s.good[-1]
    p.take_matrix(OTHER, [(i, OTHER.tobytes()) for i in s.bad], tests)
    gap, rows = m.ntt(p.commit() - opened({x.i: x.commit() for x in s.good[:9]}, p.i)), (OTHER - KEY.A) % Q
    point = m.intt(np.array([m.solve(rows[:, :, i], gap[:, i])[0] for i in range(DEG)]).T)
    return s.less_nonce(s.sign(A, s.good[:9]), {p.i: point})


# ---- Restarts and clones

def restart(happens, files=False, timely=False):
    """Eight honest parties were late, and hold no point. They hold a part of the file key only after a timely period. The cheaters are silent. True if no signature forms."""
    s = Supply(need=T, holders=range(1, T + 1), echoes=True, files=files)
    p = s.good[0]
    if happens:
        parts = share(p.file_key, T - 1) if files else {}
        p.restart({x.i: parts[x.i] for x in s.good[:T if timely else 9] if parts})
    s.help(s.good)
    z = s.sign(A, s.good, cheaters=False)
    return z is None or MLDSA65PublicKey.from_public_bytes(KEY.pk).verify(s.finish(A, z), A)


def clone(files):
    """A copy of one honest disk starts as a second process. It holds its own part of the file key, and asks the cheaters and the eight parties of its side for theirs."""
    s = Supply(need=T, echoes=True, files=files)
    twin = copy.deepcopy(s.good[0])
    parts = share(twin.file_key, T - 1) if files else {}
    twin.restart({i: parts[i] for i in [twin.i, *s.bad, *(p.i for p in s.good[9:])] if parts})
    return s.both(s.sign(A, s.good[:9]), s.sign(B, [twin, *s.good[9:]]))


def lasting(disk, keepers=8, cloned=False):
    """Dealers pad each party's point under a key of that party, and all receivers keep the padded points in memory. The keys are long-term keys on disk, or come with the dealing.
    A party with no point asks the running receivers for its padded point."""
    s = Supply(need=T, echoes=True)
    pads = {p.i: [rng.integers(0, Q, x.shape) for x in p.nonce] for p in s.good}
    padded = {p.i: [(x + r) % Q for x, r in zip(p.nonce, pads[p.i])] for p in s.good}
    early, late = (s.good, []) if cloned else (s.good[:9], s.good[9:])
    for p in s.good:
        p.kept = padded if p in early else {}
        p.nonce = p.nonce if p in early else None
        p.disk |= {"pad": pads[p.i]} if disk else {}
    lost = [copy.deepcopy(s.good[0])] if cloned else early[:9 - keepers]
    for p in lost:
        p.restart()
        p.kept = {}
    side = [*lost, *s.good[9:]] if cloned else s.good
    for p in lost + late:
        for x in [h.kept[p.i] for h in side if p.i in h.kept and "pad" in p.disk][:1]:
            p.nonce = tuple((a - r) % Q for a, r in zip(x, p.disk["pad"]))
    if cloned:
        return s.both(s.sign(A, s.good[:9]), s.sign(B, side))
    s.help(s.good)
    z = s.sign(A, s.good, cheaters=False)
    return z is None or MLDSA65PublicKey.from_public_bytes(KEY.pk).verify(s.finish(A, z), A)


def one_seed(holders, fragments, seeds=256):
    """A piece of 18 values comes from a short seed. The holders have their points and, for one late party, one each of the fragments of its points under a pad
    from a short key, of which nine rebuild them. True if one seed alone fits their views."""
    pieces, pads = rng.integers(0, Q, (2, seeds, 2, F + 1))
    points, held = share(pieces[0], F), range(1, holders + 1)
    code = lambda v: np.array([sum(v[:, e] * pow(i, e, Q) % Q for e in range(F + 1)) % Q for i in held])
    seen, padded = code((points[N] + pads[0]) % Q), {code(pad).tobytes() for pad in pads}

    def fits(piece):
        line = {0: piece} | {i: points[i] for i in held[:F]}
        return all((opened(line, i) == points[i]).all() for i in held) and (not fragments or ((seen - code(opened(line, N))) % Q).tobytes() in padded)
    return sum(map(fits, pieces)) == 1


free = [sum(not {0, gap} & {(a + k) % N for k in range(T)} for a in range(N)) for gap in range(1, 13)]
print("sets of 17 neighbours that hold neither of two slow validators, at 1 to 12 steps apart:", *free)
assert free == [7, 6, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0]
key, stall, records = ("the key", "no key"), ("no signature", "a signature"), ("both have 17 signatures", "one has")
fit = ("one seed fits", "more fit")
THRESHOLDS = (
    ("event", "a nonce of degree 7, which eight holders know, and one response", lambda: few_holders(7), key),
    ("control", "degree 8", lambda: few_holders(8), key),
    ("event", "key and nonce of degree 16, any 17 spend the nonce, nine cheaters", lambda: two_sets(9), key),
    ("control", "eight cheaters", lambda: two_sets(8), key),
    ("event", "limit: nine memories are read", lambda: memories(9), key),
    ("control", "eight", lambda: memories(8), key),
)
FORKS = (
    ("event", "a fork, no echoes", lambda: fork(False), key),
    ("control", "echoes", lambda: fork(True), key),
    ("event", "a fork, echoes, one mark lost at a restart", lambda: lost_mark(["echo"]), key),
    ("control", "the mark is kept", lambda: lost_mark([]), key),
    ("event", "two records, and a restart that forgets the first signature", lambda: two_records(["record"]), records),
    ("control", "it is kept on disk", lambda: two_records([]), records),
    ("event", "key of degree 16, a false branch names the next committee", lambda: false_committee(None), key),
    ("control", "parties test it against the operator's list", lambda: false_committee(b"next committee"), key),
    ("event", "a newcomer takes the matrix from a false state", lambda: false_matrix(False), key),
    ("control", "it asks for nine signatures", lambda: false_matrix(True), key),
)
RESTARTS = (
    ("event", "limit: eight late, eight silent, one restart", lambda: restart(True), stall),
    ("control", "no restart", lambda: restart(False), stall),
    ("event", "limit: the same with files, where the late parties hold no part of the file key", lambda: restart(True, True), stall),
    ("control", "they hold parts", lambda: restart(True, True, True), stall),
    ("event", "files, echoes, a fork and one clone", lambda: clone(True), key),
    ("control", "values in memory only", lambda: clone(False), key),
    ("event", "limit: eight late, eight silent, one restart, receivers keep all points under pads that came with the dealing", lambda: lasting(False), stall),
    ("control", "pads from long-term keys on disk", lambda: lasting(True), stall),
    ("event", "limit: the same, and all nine receivers restart", lambda: lasting(True, keepers=0), stall),
    ("event", "long-term pads, echoes, a fork and one clone", lambda: lasting(True, cloned=True), key),
    ("control", "pads that came with the dealing", lambda: lasting(False, cloned=True), key),
    ("event", "eight holders of a seeded piece, with fragments under a short pad key", lambda: one_seed(8, True), fit),
    ("control", "eight bare points", lambda: one_seed(8, False), fit),
    ("event", "nine bare points", lambda: one_seed(9, False), fit),
)
for title, rows in (("Thresholds", THRESHOLDS), ("Forks", FORKS), ("Restarts and clones", RESTARTS)):
    print(title)
    for kind, text, play, words in rows:
        m.report(kind, text, play(), words)
print("Batches")
for f in (1, 4, 8, 0):
    got = spoiled(f)
    assert got == f
    m.report("event" if f else "control", f"{'limit: ' * bool(f)}one check on the first 17 answers, cheaters: {f}", got, (f"rounds spoiled: {got}", "none spoiled"))
