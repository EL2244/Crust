"""Tracked Moulin under copies (proofs/resets-moulin-tracked.md, section 3): a copy exits while the run commits, and the budget.

Run: python3 resets-moulin-tracked.py
Models: processes as state machines that can be copied, at 3 of 5, with the printed fields (P of 44 bits, q), a ring of
degree 4,096 modulo a 131-bit Q in place of degree 16,384, K-PKE at rank 6, and real names, tags, seals, pads, votes
and disputes on lists. The whole variant has all parts: a key for each pair, a signed second message
and exits on signed votes.
A run has the messages that the plays read: start, ciphertexts, upload, the engine's step on the summed key,
audit, last token, commit and key step; then rounds 1 and 3 of an attempt and the request for a proof. Signatures,
proofs, the checks of the engine and the rejection test are ideal, so each attempt is accepted and its labels open.
The adversary reads only what processes send. Parties are hit one after the other, each in a session of three, beside
signers that are good unless a line names corrupt ones.
"""
import copy
import pickle

from _mldsa65 import *

P, RING, BIGQ, NS = 240 * Q * 2 ** 13 + 1, 4096, (1 << 131) - 1, (K + L) * N
BASE = {"name", "votes", "keys", "view", "seals", "pads", "blame", "labels"}
ALL = BASE | {"pairs", "signed"}


def enc(x):
    """An injective encoding."""
    if isinstance(x, bytes):
        return b"b%d:" % len(x) + x
    if isinstance(x, np.ndarray):
        return enc(b"".join(int(v).to_bytes(17, "little") for v in x.reshape(-1)))
    if isinstance(x, dict):
        return enc(sorted(x.items()))
    if isinstance(x, (list, tuple)):
        return b"l%d:" % len(x) + b"".join(enc(v) for v in x)
    return enc(repr(x).encode())


def H(label, *x, n=64):
    return shake256(enc((label,) + x), n)


def xor(a, b):
    return (np.frombuffer(a, dtype=np.uint8) ^ np.frombuffer(b, dtype=np.uint8)).tobytes()


def stream(seed, n, m):
    w = 24 if m > 1 << 64 else 8
    raw = shake256(seed, w * n)
    return np.array([int.from_bytes(raw[i:i + w], "little") % m for i in range(0, w * n, w)], dtype=object)


def normal(seed, n, sigma):
    rng = np.random.default_rng(list(seed[:32]))
    return np.array([int(x) for x in np.rint(rng.normal(0, sigma, n))], dtype=object)


def ring_mul(a, s):
    big = lambda v: int.from_bytes(b"".join(int(x).to_bytes(20, "little") for x in v), "little")
    f = (big(a) * big(s + 32)).to_bytes(40 * RING, "little")
    f = np.array([int.from_bytes(f[i:i + 20], "little") for i in range(0, len(f), 20)], dtype=object)
    run = np.cumsum(a)
    return (f[:RING] - f[RING:] - 32 * (2 * run - run[-1])) % BIGQ


A0, B0, H0 = (stream(x, RING, BIGQ) for x in (b"a", b"b", b"h"))

# K-PKE at rank 6, eta = 2, (du, dv) = (12, 6). Compression to 12 bits loses nothing modulo 3329.
# The coins hash plaintext and key. With the part "fo" the receiver encrypts again and compares.
KQ, R = 3329, 6
A6 = np.random.default_rng(99).integers(0, KQ, (R, R, 256))


def nmul(a, b):
    f = np.append(np.convolve(a, b), 0)
    return (f[:256] - f[256:]) % KQ


def cbd(seed, n):
    b = np.unpackbits(np.frombuffer(shake256(seed, n * 128), dtype=np.uint8)).reshape(n, 256, 4).astype(np.int64)
    return b[..., 0] + b[..., 1] - b[..., 2] - b[..., 3]


def kem_gen(seed):
    s, e = cbd(seed + b"s", R), cbd(seed + b"e", R)
    ek = np.array([(sum(nmul(A6[i, j], s[j]) for j in range(R)) + e[i]) % KQ for i in range(R)])
    return ek.tobytes(), s


def encaps(ek, m):
    key, coins = (lambda g: (g[:32], g[32:]))(H("G", m, H("ek", ek)))
    t = np.frombuffer(ek, dtype=np.int64).reshape(R, 256)
    r, e1, e2 = cbd(coins + b"r", R), cbd(coins + b"1", R), cbd(coins + b"2", 1)[0]
    u = np.array([(sum(nmul(A6[j, i], r[j]) for j in range(R)) + e1[i]) % KQ for i in range(R)])
    bits = np.unpackbits(np.frombuffer(m, dtype=np.uint8)).astype(np.int64)
    v = (sum(nmul(t[j], r[j]) for j in range(R)) + e2 + 1665 * bits) % KQ
    return key, u.tobytes() + (((v * 64 + KQ // 2) // KQ) % 64).tobytes()


def decrypt(s, ct):
    x = np.frombuffer(ct, dtype=np.int64)
    u, v = x[:R * 256].reshape(R, 256), (x[R * 256:] * KQ + 32) // 64
    w = (v - sum(nmul(s[j], u[j]) for j in range(R) if u[j].any())) % KQ
    return np.packbits(((w > 832) & (w < 2497)).astype(np.uint8)).tobytes()


def decaps(s, ek, z, ct, fo):
    m = decrypt(s, ct)
    if not fo:
        return H("G", m, H("ek", ek))[:32]
    key, again = encaps(ek, m)
    return key if again == ct else H("J", z, ct, n=32)


SIGNED = set()  # ideal signatures: a text counts for a party once its code has signed it


def sign(i, *text):
    SIGNED.add((i, H("text", *text)))
    return H("text", *text)


def valid(i, sig, *text):
    return sig == H("text", *text) and (i, sig) in SIGNED


# Values that follow from seeds. The adversary calls the same functions on seeds that it has learnt.
def engine(opened):
    return normal(H("s", opened), RING, 2), normal(H("u", opened), RING, 2), normal(H("v", opened), RING, 10.5 * P)


def piece_seeds(opened):
    return [H("piece", opened, k, n=48) for k in range(38)]


def piece(seed):
    return stream(H("y", seed), L * N, Q)


def picks(node, i):
    return sorted(np.random.default_rng(list(H("audit", node, i)[:32])).choice(38, 8, replace=False).tolist())


def zero(i, keys, n, m):
    return sum((1 if i < j else -1) * stream(H("zero", k), n, m) for j, k in keys.items()) % m


def pair(i, j):
    return min(i, j), max(i, j)


def pair_keys(shared, node, i, j):
    return H("op", shared, node, pair(i, j), n=48), H("tagkey", shared, node, pair(i, j), n=32)


def tag(key, sender, receiver, node):
    return H("tag", key, sender, receiver, node, n=32)


def seal_key(tags):
    key = bytes(32)
    for a in tags:
        key = xor(key, a)
    return key


def unseal(msg, tags):
    """The body of a message, given the tags toward its sender, or None if the check value fails."""
    if "clear" in msg:
        return msg["clear"]
    key = seal_key(tags)
    if H("check", msg["node"], msg["from"], key, n=32) != msg["check"]:
        return None
    return pickle.loads(xor(msg["sealed"], H("G seal", msg["node"], msg["from"], key, n=len(msg["sealed"]))))


class Process:
    def __init__(self, i, S, stored, share, draw, parts, quorum=None):
        self.i, self.S, self.parts, self.quorum = i, S, parts, quorum or len(S)
        self.share = share  # (point of s modulo P, point of s1 modulo q)
        self.v = H("v", stored, draw, S, n=48)
        self.closed = H("closed", self.v, n=48)
        made = {j: kem_gen(H("kem", self.v, j if "pairs" in parts else 0)) for j in S if j < i}
        self.ek, self.dk = ({j: x[n] for j, x in made.items()} for n in (0, 1))
        self.voted = self.committed = self.passed = False
        self.stage, self.nodes, self.lie = {}, {}, None

    def has(self, part):
        return part in self.parts

    def first(self):
        once = H("one-time key", self.v)
        return dict(i=self.i, ek=self.ek, once=once, sig=sign(self.i, "first", self.S, self.ek if self.has("keys") else b"", once))

    def second(self, firsts):
        for f in firsts:
            if not valid(f["i"], f["sig"], "first", self.S, f["ek"] if self.has("keys") else b"", f["once"]):
                return None
        # Without the part "keys" the name holds no key, and the plaintext reads none, as printed.
        self.name = H("name", [(f["i"], f["once"], f["ek"] if self.has("keys") else b"") for f in firsts])
        self.o = H("o", self.v, self.name if self.has("name") else b"", n=48)
        self.shared, cts, self.plain = {}, {}, {}
        for f in firsts:
            if f["i"] > self.i:
                self.plain[f["i"]] = H("plain", self.closed, self.name, f["i"], n=32)
                self.shared[f["i"]], cts[f["i"]] = encaps(f["ek"][self.i], self.plain[f["i"]])
        self.entry = dict(i=self.i, o=H("hash of o", self.o), cts={j: H("ct", c) for j, c in cts.items()})
        self.entry["sig"] = sign(self.i, "second", self.name, self.entry["o"], self.entry["cts"])
        return self.entry, cts

    def keys(self, entries, fresh, cts):
        if self.entry not in entries or any(H("ct", cts[e["i"]]) != e["cts"][self.i] for e in entries if e["i"] < self.i):
            return False
        if self.has("signed") and not all(valid(e["i"], e["sig"], "second", self.name, e["o"], e["cts"]) for e in entries):
            return False
        self.node = self.second_node = H("node", self.name, entries, fresh)
        for j, c in cts.items():
            self.shared[j] = decaps(self.dk[j], self.ek[j], self.closed, c, self.has("fo"))
        both = {j: pair_keys(k, self.node, self.i, j) for j, k in self.shared.items()}
        self.op, self.tagkey = ({j: b[n] for j, b in both.items()} for n in (0, 1))
        self.opened = H("open", self.o, self.node if self.has("view") else b"", n=48)
        return True

    def row(self):
        return {j: H("row", H("h", self.op[j]), H("h", self.tagkey[j])) for j in self.op}

    def tags(self, node):
        return {j: tag(k, self.i, j, node) for j, k in self.tagkey.items()}

    def send(self, body, node=None, sealed=True):
        node = node or self.node
        self.nodes[node] = True
        self.entry = H("entry", body)
        msg = {"from": self.i, "node": node, "tags": self.tags(node)}
        if not sealed:
            return {**msg, "clear": body}
        key, raw = seal_key(tag(k, j, self.i, node) for j, k in self.tagkey.items()), pickle.dumps(body, 4).ljust(512, b".")
        return {**msg, "sealed": xor(raw, H("G seal", node, self.i, key, n=len(raw))), "check": H("check", node, self.i, key, n=32)}

    def body(self, r, common):
        """The printed message of round r, from the open seed: what a replay rebuilds."""
        if r == 3:
            s, _, v = engine(self.opened)
            return [(ring_mul(A0, s) + v) % BIGQ, [H("seed", x) for x in piece_seeds(self.opened)]]
        if r == 4:
            s, u, _ = engine(self.opened)
            return (ring_mul(common, s) + ring_mul(B0, u) + stream(H("wide", self.opened), RING, BIGQ)) % BIGQ
        if r == 5:
            self.audited = picks(self.node, self.i)
            return {k: piece_seeds(self.opened)[k] for k in self.audited}
        return "ready"

    def third(self, entries, fresh, cts):
        if not self.keys(entries, fresh, cts):
            return None
        self.round = 3
        return {**self.step(None), "row": self.row()}

    def step(self, common):
        body = self.body(self.round, common)
        if self.lie == self.round:
            body = "false"
        return self.send((H("token", self.closed, self.node, n=32), body), sealed=self.has("seals"))

    def take(self, entries, common):
        """Rounds 4 to 6, and the commit as round 7."""
        if self.voted or entries.get(self.i) != self.entry:
            return None
        self.node, self.round = H("node", self.node, entries, common), self.round + 1
        if self.round < 7:
            return self.step(common)
        self.committed = True
        self.mask = (engine(self.opened)[2][:NS] + zero(self.i, self.op, NS, P)) % P
        self.serving = [x for k, x in enumerate(piece_seeds(self.opened)) if k not in self.audited]
        self.labels = [H("accept label", self.opened, a, n=28) for a in range(30)]
        self.o = self.opened = self.op = None
        return self.send(sign(self.i, "commit", self.node), sealed=self.has("seals"))

    def weight(self, m):
        return lagrange(self.S, 0, m)[self.S.index(self.i)]

    def key_step(self, sigs):
        if not self.committed or not all(valid(j, sigs[j], "commit", self.node) for j in self.S):
            return None
        self.passed, self.node = True, H("node", self.node, "key")
        return (self.weight(P) * self.share[0] + self.cover(NS, P) - self.mask) % P

    def cover(self, n, m):
        """With the part "batch share", a sharing of zero from the tag keys masks the stored share anew in each batch."""
        return zero(self.i, {j: H("share", k, m) for j, k in self.tagkey.items()}, n, m) if self.has("batch share") else 0

    def vote(self):
        if self.committed:
            return None
        self.voted = True
        return sign(self.i, "abort", self.name)

    def exit(self, votes):
        if self.committed:
            return None
        count = sum(valid(j, votes.get(j), "abort", self.name) for j in self.S)
        if self.has("votes") and (not self.voted or count < self.quorum):
            return None
        self.voted = True
        return dict(o=self.o, op=self.op, h={j: H("h", k) for j, k in self.tagkey.items()})

    def round1(self, a, message):
        if not self.passed or not 0 <= a < len(self.serving) or a in self.stage:
            return None
        node = H("node", self.node, a, message)
        self.stage[a] = [node]
        return self.send(H("pad seed of w", self.serving[a]), node, self.has("seals"))

    def pad_seeds(self, node):
        return {j: H("pad", k, node, n=32) for j, k in self.tagkey.items()}

    def round3(self, a, message, seeds):
        if len(self.stage[a]) != 1:
            return None
        node = H("node", self.stage[a][0], seeds)
        self.stage[a].append(node)
        c = sample_in_ball(H("challenge", message, seeds, n=48))
        z = piece(self.serving[a]) + mul(c, ((self.weight(Q) * self.share[1] + self.cover(L * N, Q)) % Q).astype(np.int64).reshape(L, N)).reshape(-1)
        pad = zero(self.i, self.pad_seeds(node), L * N, Q) if self.has("pads") else 0
        return node, c, (z + stream(H("label", node, self.i, self.labels[a]), L * N, Q) + pad) % Q

    def prove(self, a, labels):
        if len(self.stage[a]) != 2:
            return None
        node = H("node", self.stage[a][1], "response proof", labels if self.has("labels") else b"")
        self.stage[a].append(node)
        body = self.pad_seeds(self.stage[a][1]) if labels[self.i] == self.labels[a] else "refuse"
        return self.send(body, node, self.has("blame"))

    def dispute_list(self, node):
        if node not in self.nodes:
            return None
        out = (self.tags(node), {j: H("h", tag(k, j, self.i, node), n=32) for j, k in self.tagkey.items()})
        return out, sign(self.i, "dispute", node, out)

    def dispute_open(self, node, j, signed):
        out, sig = signed
        if node not in self.nodes or not valid(j, sig, "dispute", node, out):
            return None
        k = self.tagkey[j]
        if out[0][self.i] == tag(k, j, self.i, node) and out[1][self.i] == H("h", tag(k, self.i, j, node), n=32):
            return None
        return k


class World:
    def __init__(self, seed, parts, quorum=None):
        SIGNED.clear()
        self.rng, self.parts, self.quorum = np.random.default_rng(seed), parts, quorum
        self.key = Key(self.rng)
        deal = lambda s, m: (lambda co: {i: (co[0] + co[1] * i + co[2] * i * i) % m for i in range(1, 6)})(
            [s.reshape(-1).astype(object)] + [stream(self.rng.bytes(32), s.size, m) for _ in range(2)])
        p, q = deal(np.concatenate([self.key.s1, self.key.s2]), P), deal(self.key.s1, Q)
        self.shares = {i: (p[i], q[i]) for i in p}
        self.stored = {i: self.rng.bytes(32) for i in p}

    def start(self, i, S, draw=None):
        return Process(i, S, self.stored[i], self.shares[i], draw or self.rng.bytes(64), self.parts, self.quorum)

    def wins(self, got, m):
        if len(got) < 3 or any(v is None for v in got.values()):
            return False
        s1 = sum(w * got[i] for w, i in zip(lagrange(list(got), 0, m), got))[:L * N] % m
        s1 = np.array([int(v) if v < m // 2 else int(v - m) for v in s1], dtype=object)
        return max(abs(v) for v in s1) <= ETA and forges(self.key.pk, s1.astype(np.int64).reshape(L, N), self.rng)


class Run:
    """An honest run up to round 'stop', with a stored copy of party i after each of its messages."""

    def __init__(self, w, i, S, stop=8, draw=None, change=None):
        self.w, self.i, self.S, self.snap, self.body, self.msgs, self.entries = w, i, S, {}, {}, {}, {}
        self.draw = draw or w.rng.bytes(64)
        p = self.p = {j: w.start(j, S, self.draw if j == i else None) for j in S}
        self.firsts = [p[j].first() for j in S]
        self.snap[1] = copy.deepcopy(p[i])
        two = {j: p[j].second(self.firsts) for j in S}
        self.snap[2] = copy.deepcopy(p[i])
        self.second, self.fresh = [two[j][0] for j in S], w.rng.bytes(32)
        self.cts = {j: {l: two[l][1][j] for l in S if l < j} for j in S}
        if change:
            change(self)
        self.common = {4: H0, 5: w.rng.bytes(32), 6: b"", 7: b""}
        for r in range(3, min(stop, 7) + 1):
            m = {j: p[j].third(self.second, self.fresh, self.cts[j]) if r == 3 else p[j].take(self.entries[r - 1], self.common[r]) for j in S}
            if change:
                change(self, r, m)
            self.msgs[r], self.body[r] = m, self.read(m)
            self.snap[r] = copy.deepcopy(p[i])
            if None in self.body[r].values():
                self.failed = r
                return
            self.entries[r] = {j: H("entry", x) for j, x in self.body[r].items()}
        self.node2 = p[i].second_node
        if stop == 8:
            self.keyed = {j: p[j].key_step(self.body[7]) for j in S}
            self.snap[8] = copy.deepcopy(p[i])
            self.audited = list(self.body[5][i][1])

    def read(self, m):
        return {j: m[j] and unseal(m[j], [m[l]["tags"][j] for l in m if l != j and m[l]]) for j in m}

    def sign(self, a):
        """All sign one approved message on attempt a, and the coordinator asks for proofs. It reads party i's response."""
        p, i = self.p, self.i
        self.seeds = self.read({j: p[j].round1(a, b"approved by all") for j in self.S})
        out = {j: p[j].round3(a, b"approved by all", self.seeds) for j in self.S}
        self.labels = {j: p[j].labels[a] for j in self.S}  # ideal: they open once all have answered on one node
        self.label = self.labels[i]
        pads = self.read({j: p[j].prove(a, self.labels) for j in self.S})[i]
        return self.strip(out[i], pads)

    def strip(self, out, pads):
        node, c, sent = out
        z = sent - stream(H("label", node, self.i, self.label), L * N, Q)
        if "pads" in self.w.parts and isinstance(pads, dict):
            z = z - zero(self.i, pads, L * N, Q)
        return c, (z % Q).astype(np.int64).reshape(L, N)

    def unweigh(self, x, m):
        return x * pow(self.p[self.i].weight(m), -1, m) % m

    def from_mask(self, v, op):
        return self.unweigh(self.keyed[self.i] + v[:NS] + zero(self.i, op, NS, P), P)

    def from_piece(self, seeds):
        """seeds: guesses of piece seeds by index. One that serves, and one signature, give the share of s1."""
        serving = [k for k in range(38) if k not in self.audited]
        use = [k for k in serving if k in seeds]
        if not use:
            return None
        c, z = self.sign(serving.index(use[0]))
        d = divide(z - piece(seeds[use[0]]).astype(np.int64).reshape(L, N), c)
        return self.unweigh((d % Q).reshape(-1).astype(object), Q)

    def false_sum(self, tagkeys):
        """A copy answers the engine's step on h + 1. The difference is the secret, and the upload gives the noise."""
        h = H0.copy()
        h[0] += 1
        m = copy.deepcopy(self.snap[3]).take(self.entries[3], h)
        body = unseal(m, [tag(k, j, self.i, m["node"]) for j, k in tagkeys.items()])
        if body is None:
            return None
        d = (body[1] - self.body[4][self.i][1]) % BIGQ
        s = np.array([x if x < 64 else x - BIGQ for x in d], dtype=object)
        if max(abs(x) for x in s) > 31:
            return None
        v = (self.body[3][self.i][1][0] - ring_mul(A0, s)) % BIGQ
        return np.array([x if x < BIGQ // 2 else x - BIGQ for x in v], dtype=object)

    def from_shared(self, shared):
        both = {j: pair_keys(k, self.node2, self.i, j) for j, k in shared.items()}
        v = self.false_sum({j: b[1] for j, b in both.items()})
        return None if v is None else self.from_mask(v, {j: b[0] for j, b in both.items()})


LOW, HIGH = [(i, [i, 4, 5]) for i in (1, 2, 3)], [(i, [1, 2, i]) for i in (3, 4, 5)]


def opened(run, ex):
    return H("open", ex["o"], run.node2 if "view" in run.w.parts else b"", n=48)


def exit_of(run, twin, corrupt=()):
    votes = {j: sign(j, "abort", twin.name) if j in corrupt else run.p[j].vote() for j in run.S if j != run.i}
    return twin.exit({**votes, run.i: twin.vote()})


def copy_exits(w, i, S, corrupt=()):
    run = Run(w, i, S)
    ex = exit_of(run, run.snap[6], corrupt)
    return ex and run.from_mask(engine(opened(run, ex))[2], ex["op"])


def votes_first(w, i, S, corrupt=()):
    """The copy exits first, on as few votes of good parties as the quorum allows. Then all are asked to commit."""
    run = Run(w, i, S, stop=6)
    twin = run.snap[6]
    votes = {i: twin.vote(), **{j: sign(j, "abort", twin.name) for j in corrupt}}
    for j in [j for j in S if j not in votes][:max(0, twin.quorum - len(votes))]:
        votes[j] = run.p[j].vote()
    ex = twin.exit(votes)
    assert ex
    m = {j: run.p[j].take(run.entries[6], b"") for j in S}
    sigs = {j: H("text", "commit", run.p[i].node) for j in S}
    run.keyed = {i: run.p[i].key_step(sigs)}
    return None if run.keyed[i] is None else run.from_mask(engine(opened(run, ex))[2], ex["op"])


def play(f, victims, m, parts, seed=1, **kw):
    w = World(seed, parts)
    return w.wins({i: f(w, i, S, **kw) for i, S in victims}, m)


PLAYS = [("a copy exits, and the run commits", copy_exits, LOW, P, ALL, {"votes"}, {})]

print("plays beside good signers, unless a line names a corrupt one")
for text, f, victims, m, form, cut, kw in PLAYS:
    for seed in (1, 2):
        report("event", f"{text}, without {' and '.join(sorted(cut))}, seed {seed}", play(f, victims, m, form - cut, seed, **kw))
    report("mend", f"{text}, with all parts", play(f, victims, m, form, **kw))


print("the budget: three listed, whole variant")
for kind, corrupt, victims, quorum in [("event", (4, 5), (1,), 3), ("event", (5,), (1, 2), 2), ("control", (5,), (1, 2), 3), ("control", (), (1, 2, 3), 2)]:
    for order, f in (("commit first", copy_exits), ("votes first", votes_first)):
        w = World(3, ALL, quorum)
        got = {i: f(w, i, [i, 4, 5], corrupt) for i in victims}
        text = f"{len(corrupt)} corrupt, {len(victims)} hit in turn by one copy each, a disclosure on {quorum} votes, {order}"
        report(kind, text, w.wins({**got, **{j: w.shares[j][0] for j in corrupt}}, P))
