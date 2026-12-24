"""An executable model of the masked sum and of committed pads, with ideal proofs.

A World names the rules that are switched off. Everything else follows the page.
"""

import ast
import random
from collections import Counter, namedtuple
from functools import reduce

from blake3 import blake3

from circuits import GF256, field_power, field_times

V_MAX = 2**51 - 1
MAX_TERMS = 4097
FEE_ASSET = 0
calls = Counter()  # compressions of H, by tag


def encode(fields):
    """Digests and salts as they are, integers in 8 bytes or as many as they need.
    The relations fix the lengths of the strings, so that an input parses in one way."""
    return b"".join(
        x if isinstance(x, bytes) else x.to_bytes(max(8, x.bit_length() // 8 + 1), "little", signed=True)
        for x in fields
    )


def H(tag, *fields):
    data = encode(fields)
    blocks = max(1, -(-len(data) // 64))
    calls[tag] += blocks + (blocks - 1) // 16  # BLAKE3 adds a parent call per further chunk
    return blake3(data, derive_key_context=tag).digest()


def G(y):
    return blake3(y, derive_key_context="challenge").digest(64)


def F(key, *fields, length=32):
    return blake3(repr(fields).encode(), key=key).digest(length)


def xor(*strings):
    return bytes(reduce(lambda a, b: a ^ b, column) for column in zip(*strings))


def encrypt(key, message, length):
    nonce = random.randbytes(16)
    return nonce, xor(repr(message).encode().ljust(length), F(key, nonce, length=length))


def decrypt(key, ciphertext):
    nonce, body = ciphertext
    try:
        return ast.literal_eval(xor(body, F(key, nonce, length=len(body))).decode())
    except (ValueError, SyntaxError):
        return None


# ---- codes. An element of K is a tuple of coordinates, and a value maps assets to integers.


class Code:
    coordinates, masks, assets = 1, 1, 1

    def add(self, *xs):
        return tuple(sum(column) % self.modulus for column in zip(*xs))

    def neg(self, x):
        return tuple(-a % self.modulus for a in x)

    def zero(self):
        return (0,) * self.coordinates

    def contains(self, x):
        return len(x) == self.coordinates and all(0 <= a < self.modulus for a in x)

    def split(self, string, parts):
        n = len(string) // parts
        return [int.from_bytes(string[i * n : (i + 1) * n], "little") for i in range(parts)]

    def challenge(self, y):
        return tuple(a % self.modulus for a in self.split(G(y), self.coordinates))

    def pad(self, key, sid):
        return tuple(self.element(F(key, "mask", sid, j, length=128 * self.coordinates)) for j in range(self.masks))

    def element(self, string):
        return tuple(a % self.modulus for a in self.split(string, self.coordinates))

    def lam(self, gamma, mask):
        if self.masks == 1:
            return mask[0]
        return self.add(mask[0], tuple(g * u for g, u in zip(gamma, mask[1])))

    def mask_sum(self, signed):
        """The sum of (sign, mask) pairs."""
        return tuple(
            self.add(self.zero(), *[m[j] if s > 0 else self.neg(m[j]) for s, m in signed]) for j in range(self.masks)
        )

    def mask_bytes(self, mask):
        n = ((self.modulus - 1).bit_length() + 7) // 8
        return b"".join(a.to_bytes(n, "little") for x in mask for a in x)


class Vector(Code):
    """The vector codes and, with modulus 2^k and one coordinate, the ring code."""

    def __init__(self, modulus, coordinates, masks):
        self.modulus, self.coordinates, self.masks = modulus, coordinates, masks

    def phi(self, gamma, v):
        return tuple(g**self.masks * sum(v.values()) % self.modulus for g in gamma)


class Reciprocal(Code):
    def __init__(self, modulus, masks):
        self.modulus, self.masks = modulus, masks
        self.assets = 1 << modulus.bit_length() - 2

    def challenge(self, y):
        return (2 * self.assets + self.split(G(y), 1)[0] % (self.modulus - 2 * self.assets),)

    def phi(self, gamma, v):
        return (sum(b * pow(gamma[0] - a, -1, self.modulus) for a, b in v.items()) % self.modulus,)


class Power(Code):
    """K is the multiplicative group of GF(2^256)."""

    modulus, assets, order = 1 << 256, 1 << 254, (1 << 256) - 1

    def add(self, *xs):
        return (reduce(lambda a, b: field_times(a, b, GF256), [x[0] for x in xs], 1),)

    def neg(self, x):
        return (field_power(x[0], self.order - 1, GF256),)

    def zero(self):
        return (1,)

    def element(self, string):
        return (1 + self.split(string, 1)[0] % self.order,)

    def challenge(self, y):
        return (1 << 255 | self.split(G(y), 1)[0] % (1 << 255),)

    def phi(self, gamma, v):
        return self.add(
            *[
                (
                    (field_power(gamma[0] ^ a, abs(b), GF256),)
                    if b >= 0
                    else self.neg((field_power(gamma[0] ^ a, -b, GF256),))
                )
                for a, b in v.items()
            ]
        )


CODES = {
    "vector": Vector(2**64 - 59, 2, 1),
    "ring": Vector(2**192, 1, 1),
    "vector, two masks": Vector(2**68 - 23, 2, 2),
    "one prime, two masks": Vector(2**130 - 5, 1, 2),
    "reciprocal": Reciprocal(2**256 - 189, 1),
    "reciprocal, two masks": Reciprocal(2**256 - 189, 2),
    "power": Power(),
    "toy": Vector(101, 1, 1),
}  # the toy code of the page's introduction is not enabled
EXACT = "exact"

# ---- notes, parts and transactions

Note = namedtuple("Note", "sign asset amount seed")
Opening = namedtuple("Opening", "salt mask notes")
Body = namedtuple("Body", "code public parts other")  # parts are (descriptor, count) pairs
Transaction = namedtuple("Transaction", "body zs data proofs")


def note(signed_amount, asset=FEE_ASSET):
    return Note(1 if signed_amount >= 0 else -1, asset, abs(signed_amount), random.randbytes(32))


def commitment(n):
    return H("note", n.asset.to_bytes(32, "little"), n.amount, n.seed)


def tachygrams(notes):
    return tuple(sorted(H("nullifier", n.seed) if n.sign > 0 else commitment(n) for n in notes))


def net(notes):
    v = Counter()
    for n in notes:
        v[n.asset] += n.sign * n.amount
    return {a: b for a, b in v.items() if b}


class Refused(Exception):
    pass


def require(condition):
    if not condition:
        raise Refused


class World:
    def __init__(self, *off):
        self.off = set(off)
        self.secret = random.randbytes(32)
        self.witnesses = {}

    def on(self, rule):
        return rule not in self.off

    def rule(self, name, condition):
        require(condition or not self.on(name))

    def lengths(self, n, *strings):
        self.rule("lengths", all(isinstance(s, bytes) and len(s) == n for s in strings))

    # An ideal proof exists only for a statement whose relation holds, and yields its witness.

    def prove(self, relation, statement, witness):
        relation(statement, witness)
        proof = F(self.secret, relation.__name__, statement)
        self.witnesses[proof] = witness
        return proof

    def verify(self, relation, statement, proof):
        return proof in self.witnesses and proof == F(self.secret, relation.__name__, statement)

    def check_terms(self, notes, count, data, assets):
        self.rule("terms counted", len(notes) == count)
        self.rule("ledger data", data == tachygrams(notes))
        self.rule("assets", all(0 <= n.asset < assets for n in notes))
        self.rule("range", all(0 <= n.amount <= V_MAX for n in notes))
        self.rule("sign", all(n.sign in (1, -1) for n in notes))
        self.lengths(32, *[n.seed for n in notes])

    def check_counts(self, public, counts, assets):
        self.rule("nonempty", len(counts) >= 1)
        self.rule("assets", all(0 <= a < assets for a in public))
        self.rule("range", all(abs(b) <= V_MAX for b in public.values()))
        self.rule("count", sum(counts) + len(public) <= MAX_TERMS)

    # ---- the masked sum

    def descriptor(self, code, o):
        notes = [n for n in o.notes if n.sign > 0 or self.on("outputs bound")]
        mask = CODES[code].mask_bytes(o.mask) if code != EXACT and self.on("mask bound") else b""
        spends = sum(n.sign > 0 for n in notes)
        return H(
            f"part {spends} {len(notes) - spends}", *map(commitment, sorted(notes, key=lambda n: -n.sign)), mask, o.salt
        )

    def digest(self, body):
        return H("body", repr(body).encode())

    def part(self, statement, o):
        code, y, gamma, d, count, z, data = statement
        require(self.descriptor(code, o) == d)
        self.lengths(32, o.salt)
        if code == EXACT:
            self.check_terms(o.notes, count, data, 1 << 254)
            self.rule("value proved", z == sorted(net(o.notes).items()))
            return
        c = CODES[code]
        self.check_terms(o.notes, count, data, c.assets)
        require(len(o.mask) == c.masks and all(c.contains(x) for x in o.mask))
        self.rule("value proved", z == c.add(c.lam(gamma, o.mask), c.phi(gamma, net(o.notes))))

    def answer(self, body, i, o, gamma=None):
        """The masked value, proof and ledger data of part i, given its opening."""
        c, y = CODES[body.code], self.digest(body)
        gamma = gamma or c.challenge(y)
        z, data = c.add(c.lam(gamma, o.mask), c.phi(gamma, net(o.notes))), tachygrams(o.notes)
        return z, self.prove(self.part, (body.code, y, gamma, *body.parts[i], z, data), o), data

    def accepts(self, tx, gamma=None, error=None):
        """The consensus rules. A challenge or an error in the sum can be passed in
        only when the rule against it is off."""
        body, y, m = tx.body, self.digest(tx.body), len(tx.body.parts)
        counts = [count for _, count in body.parts]
        try:
            self.rule("distinct", len({d for d, _ in body.parts}) == m)
            self.rule("shape", m == len(tx.proofs) == len(tx.data))
            require(body.code == EXACT or body.code in CODES)
            self.rule("code enabled", body.code != "toy")
            if body.code == EXACT:
                self.check_counts(body.public, counts, 1 << 254)
                self.rule("exact only alone", m <= 1)
                gamma, zs = None, [sorted(body.public.items())] * m
            else:
                c = CODES[body.code]
                self.check_counts(body.public, counts, c.assets)
                if gamma is None or self.on("challenge hashed"):
                    gamma = c.challenge(y)
                if error is None or self.on("own sum"):
                    error = c.zero()
                self.rule("shape", len(tx.zs) == max(m - 1, 0))
                require(all(c.contains(z) for z in tx.zs))
                self.rule("nonzero", body.code != "power" or (0,) not in tx.zs)
                zs = list(tx.zs) + [c.add(c.phi(gamma, body.public), error, *map(c.neg, tx.zs))]
        except Refused:
            return False
        return all(
            self.verify(self.part, (body.code, y, gamma, *part, z, data), proof)
            for part, z, data, proof in zip(body.parts, zs, tx.data, tx.proofs)
        )

    def imbalance(self, public, proofs, notes=lambda witness: witness.notes):
        """The extracted values less the public balance."""
        total = [n for proof in proofs for n in notes(self.witnesses[proof])]
        return net(total + [note(-b, a) for a, b in public.items()])

    # ---- committed pads, in the one-digest form

    def pad_part(self, statement, witness):
        m, i, form, root, count, z, data = statement
        notes, pads, rest = witness
        self.check_terms(notes, count, data, 1)
        self.rule("all pads", sorted(pads) == [j for j in range(m) if j != i])
        self.lengths(32, *[s for s, _ in pads.values()], *rest.values())
        self.lengths(8, *[r for _, r in pads.values()])
        if self.on("pads bound"):
            own = {pair(i, j): H("pair", *pads[j]) for j in pads}
            require(pad_root(m, form, own, rest) == root)
        signed = sum(int.from_bytes(r, "little") * (1 if j > i else -1) for j, (_, r) in pads.items())
        self.rule("value proved", z == (sum(net(notes).values()) + signed) % 2**64)

    def accepts_pads(self, form, root, public, counts, zs, data, proofs):
        m = len(counts)
        try:
            self.check_counts(public, counts, 1)
            self.rule("shape", len(zs) == max(m - 1, 0))
            require(len(data) == len(proofs) == m)
        except Refused:
            return False
        zs = list(zs) + [(sum(public.values()) - sum(zs)) % 2**64]
        return all(
            self.verify(self.pad_part, (m, i, form, root, counts[i], zs[i], data[i]), proofs[i]) for i in range(m)
        )

    # ---- the star form, with one digest

    def star_part(self, statement, witness):
        m, i, root, public, count, data = statement
        notes, entries, openings = witness
        self.check_terms(notes, count, data, 1)
        self.rule("list bound", H("list", *entries) == root)
        self.rule("list length", len(entries) == m - 1)
        self.lengths(32, *entries, *[s for s, _ in openings])
        v = sum(net(notes).values())
        if i:
            self.rule("entries opened", entries[i - 1] == H("pair", openings[0][0], v))
        else:
            self.rule("entries opened", entries == [H("pair", *o) for o in openings])
            self.rule("value proved", v + sum(x for _, x in openings) == public)

    def accepts_star(self, root, public, counts, data, proofs):
        m = len(counts)
        try:
            self.check_counts(public, counts, 1)
            require(len(data) == len(proofs) == m)
        except Refused:
            return False
        return all(
            self.verify(self.star_part, (m, i, root, sum(public.values()), counts[i], data[i]), proofs[i])
            for i in range(m)
        )


def pair(i, j):
    return min(i, j), max(i, j)


def pad_root(m, form, known, rest):
    """The digest over all pairs. known maps pairs to their hashes. A node of the tree with
    no known pair below it is read from rest, or written to it if all pairs are known there."""
    pairs = [(i, j) for i in range(m) for j in range(i + 1, m)]
    if form == "chain":
        entries = [known[p] if p in known else rest[p] for p in pairs]
        return entries[0] if m == 2 else H("list", *entries)

    def node(i, j, size):  # rows from i and columns from j
        below = [(a, b) for a, b in pairs if i <= a < i + size and j <= b < j + size]
        if not below:
            return None
        if not any(p in known for p in below):
            return rest[i, j, size]
        if size == 1:
            digest = known[i, j]
        else:
            h = size // 2
            children = [node(a, b, h) for a in (i, i + h) for b in (j, j + h)]
            children = [x for x in children if x]
            digest = children[0] if len(children) == 1 else H("list", *children)
        rest.setdefault((i, j, size), digest)
        return digest

    return node(0, 0, 1 << (m - 1).bit_length())


# ---- honest parties


class Party:
    """Position i of a session. keys maps the other positions to pairwise keys."""

    def __init__(self, world, sid, i, keys, notes, keeps_state=None):
        self.world, self.sid, self.i, self.keys, self.notes = world, sid, i, keys, notes
        self.keeps_state = world.on("once") if keeps_state is None else keeps_state
        self.answered = None

    def once(self, x):
        require(self.answered in (None, x) or not self.keeps_state)
        self.answered = x

    def start(self, pads=None, shift=None):
        """Round 1. A test may set the pads, and shift makes the party add to its mask."""
        code = self.sid[0]
        c = CODES[code]
        pads = pads or {j: c.pad(k, self.sid) for j, k in self.keys.items()}
        mask = c.mask_sum([(j - self.i, r) for j, r in pads.items()] + [(1, shift)] * bool(shift))
        self.opening = Opening(random.randbytes(32), mask, self.notes)
        self.entry = self.world.descriptor(code, self.opening), len(self.notes)
        return self.entry

    def respond(self, body):
        """Round 2, for a body that the owner approves."""
        code, _, m = self.sid
        require(body.code == code and len(body.parts) == m and body.parts[self.i] == self.entry)
        require([d for d, _ in body.parts].count(self.entry[0]) == 1)
        y = self.world.digest(body)
        self.once(y)
        answer = self.world.answer(body, self.i, self.opening)
        if CODES[code].masks == 2 or not self.world.on("lock"):
            return answer, None
        share = lambda key, index: lock_share(self.world, key, self.sid, index, y)
        key = xor(*[share(k, self.i) for k in self.keys.values()])
        return (encrypt(key, answer, 400 + 140 * len(self.notes)), {j: share(k, j) for j, k in self.keys.items()})

    def pad_openings(self):
        strings = {j: F(k, "pair", self.sid, length=40) for j, k in self.keys.items()}
        return {j: (s[:32], s[32:]) for j, s in strings.items()}

    def pad_hashes(self):
        return {pair(self.i, j): H("pair", *o) for j, o in self.pad_openings().items()}

    def respond_with_pads(self, form, entries):
        m, own = self.sid[2], self.pad_hashes()
        require(len(entries) == m * (m - 1) // 2 and all(entries[p] == own[p] for p in own))
        self.once(sum(net(self.notes).values()))
        return pad_answer(self.world, m, self.i, form, entries, self.notes, self.pad_openings())


def pad_answer(world, m, i, form, entries, notes, pads):
    rest = dict(entries) if form == "chain" else {}
    root = pad_root(m, form, entries, rest)
    signed = sum(int.from_bytes(r, "little") * (1 if j > i else -1) for j, (_, r) in pads.items())
    z, data = (sum(net(notes).values()) + signed) % 2**64, tachygrams(notes)
    proof = world.prove(world.pad_part, (m, i, form, root, len(notes), z, data), (notes, pads, rest))
    return root, z, proof, data


def lock_share(world, key, sid, index, y):
    return F(
        key, "lock", sid, index if world.on("lock has index") else None, y if world.on("lock has digest") else None
    )


def session(world, code, notes, **options):
    """One party for each list of notes, with matched keys."""
    m = len(notes)
    sid = code, random.randbytes(16), m
    keys = {(i, j): random.randbytes(32) for i in range(m) for j in range(i + 1, m)}
    return [
        Party(world, sid, i, {j: keys[pair(i, j)] for j in range(m) if j != i}, notes[i], **options) for i in range(m)
    ]


def unlock(replies):
    """Every answer, from the messages sent."""
    return [
        sent if shares is None else decrypt(xor(*[replies[j][1][i] for j in range(len(replies)) if j != i]), sent)
        for i, (sent, shares) in enumerate(replies)
    ]


def assemble(body, answers):
    zs, proofs, data = zip(*answers)
    return Transaction(body, zs[:-1], data, proofs)
