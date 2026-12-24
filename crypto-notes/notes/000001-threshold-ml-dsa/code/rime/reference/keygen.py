"""Key generation through an untrusted coordinator: four rounds and a certification. Then recovery from a seed.

Round 1 commits to coins and to the seeds that each party will deal. Round 2 opens the coins under a signature, which
puts all honest parties on one view. Round 3 sends seeds under ML-KEM and images under a pad. Round 4 opens the images.
"""
import fips
from core import (ESTIMATE, F, H, HK, ID, Reader, Record, common, dealt, held, image, key_check,
                  keygen_head, le, pack_mod_q, pair_number, piece, q, require, residual, sample, scale, set_code, split, subsets, xor)
from fips import pk_encode, power2round, unpack
from suites import FEWER, params, suite_of

SIG = 4627  # bytes of an ML-DSA-87 signature


# A party's only lasting secret is a 32-byte seed, which gives its ML-DSA-87 identity key.

def identity(seed): return fips.keygen(87, HK(b"identity", [seed], 32))
def identity_verifies(key, use, m, sig): return fips.verify_listed(key, keygen_head(use), m, sig)
def identity_verifies_afresh(key, use, m, sig): return fips.filled(key) and fips.verify.__wrapped__(87, key, keygen_head(use), m, sig)  # no stored verdict


def identity_sign(seed, use, m, rnd):
    sig = fips.sign(identity(seed)[1], keygen_head(use), m, rnd)
    require(sig, "the identity signature did not finish")
    return sig


def describe(P, name, keys):
    require(len(keys) == P.N and all(len(k) == 2592 for k in keys) and len(name) < 256, "a key or name of another length")  # (V1)
    return bytes([1, P.suite.byte, P.T, P.N, len(name)]) + le(P.K, 2) * bool(P.suite.byte & FEWER) + name + b"".join(keys)


def read_description(b):
    r = Reader(b)
    version, byte, T, N, size = r.take(5)
    P = suite_of(byte) and params(suite_of(byte), T, N, r.number(2) if byte & FEWER else 0)
    require(version == 1 and P, "no such parameter set")  # (V1)
    name, keys = r.take(size), {j: r.take(2592) for j in range(1, N + 1)}
    r.done()
    require(len(set(keys.values())) == N, "two identity keys are equal")  # (V1)
    return Record(bytes=b, P=P, name=name, keys=keys, pid=HK(b"description", [b]))


def place_of(description, seed):
    found = [j for j, key in description.keys.items() if key == identity(seed)[0]]
    require(found, "the description does not list this seed's key")
    return found[0]


# Lengths, which the description fixes.

def above(P, i): return range(i + 1, P.N + 1)
def sent(P, i, j): return [U for U in dealt(P, i) if j not in U]
def gated(P, j): return [m for m in range(1, j) if P.bound and dealt(P, m)]  # the dealers whose openings j gates
def image_size(P): return 23 * P.n2 // 8
def coin_digest_size(P): return 96 if P.seed_keys else 64
def private_size(P, i, j): return 1568 + 32 * len(sent(P, i, j))


def ids_size(P, j):
    if P.seed_keys:
        return 64 * len(dealt(P, j))
    return 64 + 2592 if P.form == "open" else 64 * (P.N - j + 1)


def entry_size(P, k, j):
    m = len(dealt(P, j))
    return [32 + coin_digest_size(P) + 64 * (P.N - j), 1568 + 32,
            64 * (P.N - j) + ids_size(P, j) + (64 + image_size(P) * m) * (m > 0), 48 * (m > 0) + 48 * len(gated(P, j))][k - 1]


def secret_size(P): return 32 * (len(held(P, 1)) + (0 if P.seed_keys else 1 if P.form == "open" else P.N))


def key_id(P, key, sid, i, j): return F(key, ID, pair_number(i, j), H(P, b"id", [sid]))[:64]
def seed_id(P, seed, sid, U): return H(P, b"piece/key", [seed, sid, set_code(U)], 96)[32:]
def root_keys(P, root): return split(H(P, b"root/key", [root]), 32)  # the key of F, and the open form's session key seed


class Run:
    """What parties and the coordinator both keep: the open round k, the entries so far, and the views that hash them."""

    def __init__(self, description):
        self.d = read_description(description)
        self.P, self.k, self.views, self.entries = self.d.P, 1, [self.d.pid], {}

    def signed(self, j, entry): return HK(b"round", [self.views[-1], le(self.k, 2), le(j, 2), HK(b"entry", [entry])])
    def coin_digest(self, j, coin): return H(self.P, b"dkg/coin", [self.views[0], le(j, 2), coin], coin_digest_size(self.P))
    def deal_digest(self, i, j, x): return H(self.P, b"dkg/deal", [self.views[0], le(i, 2), le(j, 2), x])
    def image_pad(self, j, opening, size): return H(self.P, b"dkg/image", [self.views[2], le(j, 2), opening], size)
    def pair_seed(self, key, i, j, ct): return HK(b"pair", [key, self.views[2], le(i, 2), le(j, 2), ct])
    def listed_deal(self, entries, i, j): return split(entries[i][32 + coin_digest_size(self.P):], 64)[j - i - 1]

    def read_entry(self, r, j): return r.take(entry_size(self.P, self.k, j)), r.take(SIG * (self.k == 2))

    def test_signatures(self, listed, own=0):
        if self.k == 2:
            for j, (entry, sig) in listed.items():
                require(j == own or identity_verifies(self.d.keys[j], b"round", self.signed(j, entry), sig), "signature")  # (V3)
            for j, (entry, _) in listed.items():
                require(fips.kem_key_valid(entry[:1568]), "encapsulation key", j)  # (V4)

    def close_round(self, entries):
        """Tests the public part of each entry, and moves to the next view."""
        P, k, images = self.P, self.k, {}
        for j, entry in entries.items():
            if k == 1:  # A deal of no seeds has one digest, so it gives its sender no free bytes.
                empty = [m for m in above(P, j) if not sent(P, j, m)]
                require(all(self.listed_deal(entries, j, m) == self.deal_digest(j, m, b"") for m in empty), "empty deal")  # (V2)
            if k == 2:
                require(self.coin_digest(j, entry[1568:]) == self.entries[1][j][32:32 + coin_digest_size(P)], "coin", j)  # (V4)
            if k == 4 and dealt(P, j):
                padded = self.entries[3][j][64 * (P.N - j) + ids_size(P, j):]
                gates = [split(entries[l], 48)[gated(P, l).index(j) - len(gated(P, l))] for l in above(P, j) if P.bound]
                clear = xor(padded, self.image_pad(j, xor(entry[:48], *gates), len(padded)))
                require(clear[:64] == bytes(64), "opening")  # (V7)
                images.update(zip(dealt(P, j), split(clear[64:], image_size(P))))
        for U, x in images.items():
            require((unpack(x, 23) < q).all(), "image")  # (V7)
        self.entries[k] = entries
        self.views.append(HK(b"view", [self.views[-1], le(k, 2), b"".join(HK(b"entry", [e]) for e in entries.values()), b""]))
        self.k += 1
        if k == 2:
            both = H(P, b"dkg/rho", [self.views[1], b"".join(e[1568:] for e in entries.values())], 96)
            self.rho, self.sid = both[:32], both[32:]
        if k == 4:
            ids = [e[64 * (P.N - j):][:ids_size(P, j)] for j, e in self.entries[3].items()]
            self.public = self.rho + self.sid + b"".join(ids + [images[U] for U in subsets(P.N, P.T - 1)])


class Party(Run):
    """One party in one run. It takes one reply a round, and ends at its first failed test."""

    def __init__(self, seed, description, fresh):
        super().__init__(description)
        self.seed, self.i, self.ps, self.over = seed, place_of(self.d, seed), {}, False
        self.run = HK(b"run", [seed, self.views[0], fresh])
        self.role = self.draw(b"role")
        self.seeds = {U: self.deal(b"seed", set_code(U)) for U in dealt(self.P, self.i)}

    def draw(self, *name): return HK(b"draw", [self.run, self.views[-1], *name])
    def deal(self, name, x=bytes(2), size=32): return H(self.P, b"dkg/draw", [self.role, name, x], size)
    def pair_key(self, j): return H(self.P, b"dkg/pairkey", [HK(b"give", [self.ps[j]])], 32)
    def gate(self, j): return HK(b"open", [self.ps[j], self.views[3]], 48)
    def payload(self, j): return b"".join(self.seeds[U] for U in sent(self.P, self.i, j))

    def message(self):
        """The message of the open round: entry, signature, private messages."""
        P, i, sig, private = self.P, self.i, b"", b""
        if self.k == 1:
            deals = [self.deal_digest(i, j, self.payload(j)) for j in above(P, i)]
            entry = self.draw(b"nonce")[:32] + self.coin_digest(i, self.deal(b"coin")) + b"".join(deals)
        if self.k == 2:
            ek, self.dk = fips.kem_keygen(*split(self.draw(b"kem"), 32))
            entry = ek + self.deal(b"coin")
            sig = identity_sign(self.seed, b"round", self.signed(i, entry), self.draw(b"sig")[:32])
        if self.k == 3:
            entry = b""
            for j in above(P, i):
                ek = self.entries[2][j][:1568]
                key, ct = fips.kem_encaps(ek, self.draw(b"m", le(j, 2), ek)[:32])
                p = self.ps[j] = self.pair_seed(key, i, j, ct)
                x = xor(self.payload(j), HK(b"pad", [p], len(self.payload(j))))
                entry, private = entry + HK(b"tag", [p, x]), private + ct + x
            entry += self.identifiers() + self.padded_images()
        if self.k == 4:
            entry = self.opening and xor(self.opening, *[self.gate(j) for j in above(P, i) if P.bound])
            entry += b"".join(self.gate(m) for m in gated(P, i))
        self.mine = entry, sig
        return entry + sig + private

    def identifiers(self):
        P, i = self.P, self.i
        if P.seed_keys:
            return b"".join(seed_id(P, self.seeds[U], self.sid, U) for U in dealt(P, i))
        key, session_seed = root_keys(P, self.deal(b"root"))
        if P.form == "open":
            return key_id(P, key, self.sid, i, i) + fips.keygen(87, session_seed)[0]
        return key_id(P, key, self.sid, i, i) + b"".join(key_id(P, self.pair_key(j), self.sid, i, j) for j in above(P, i))

    def padded_images(self):
        P, self.opening = self.P, b""
        pieces = [piece(P, self.seeds[U], self.sid, U) for U in dealt(P, self.i)]
        require(all(s is not None for s in pieces), "no piece")  # (V5)
        if not pieces:
            return b""
        clear = bytes(64) + b"".join(pack_mod_q(image(P, self.rho, s)) for s in pieces)
        self.opening = self.deal(b"opening", self.views[2], 48)
        return xor(clear, self.image_pad(self.i, self.opening, len(clear)))

    def step(self, reply):
        """Takes the reply of the open round, and gives the next message or the certification."""
        P, i, r, got = self.P, self.i, Reader(reply), {}
        require(not self.over, "the run is over")
        self.over = True  # A failed test leaves this set.
        listed = {j: self.read_entry(r, j) for j in above(P, 0)}
        private = {j: r.take(private_size(P, j, i)) for j in range(1, i) if self.k == 3}
        r.done()
        require(listed[i] == self.mine, "the own entry was changed")  # (V2)
        self.test_signatures(listed, i)
        for j, m in private.items():
            ct, x = m[:1568], m[1568:]
            p = self.ps[j] = self.pair_seed(fips.kem_decaps(self.dk, ct), j, i, ct)
            require(split(listed[j][0], 64)[i - j - 1] == HK(b"tag", [p, x]), "tag")  # (V6)
            got[j] = xor(x, HK(b"pad", [p], len(x)))
        self.close_round({j: entry for j, (entry, _) in listed.items()})
        for j, x in got.items():
            require(self.listed_deal(self.entries[1], j, i) == self.deal_digest(j, i, x), "deal")  # (V6)
            self.seeds.update(zip(sent(P, j, i), split(x, 32)))
        if self.k > 4:
            return self.certify()
        message, self.over = self.message(), False
        return message

    def certify(self):
        """The secrets, encrypted under the seed, and a signature on them and the group, once they load."""
        P, i, g = self.P, self.i, group(self.d, self.views[4], self.public)
        secret = b"".join(self.seeds[U] for U in held(P, i))
        if not P.seed_keys:
            secret = self.deal(b"root") + b"".join(self.pair_key(j) for j in sorted(self.ps) if P.form != "open") + secret
        box = make_box(self.seed, g.gid, i, secret)
        load(g, i, open_box(self.seed, g.gid, i, box))
        return box + identity_sign(self.seed, b"certify", certified(g, i, box), self.draw(b"sig")[:32])


class Coordinator(Run):
    """It holds no secret. It sends all entries to all parties, and passes private messages on."""

    def replies(self, messages):
        P, listed, private = self.P, {}, {}
        for j in above(P, 0):
            r = Reader(messages[j])
            listed[j] = self.read_entry(r, j)
            private.update({(j, i): r.take(private_size(P, j, i)) for i in above(P, j) if self.k == 3})
            r.done()
        self.test_signatures(listed)
        self.close_round({j: entry for j, (entry, _) in listed.items()})
        everyone = b"".join(entry + sig for entry, sig in listed.values())
        return {i: everyone + b"".join(private.get((j, i), b"") for j in range(1, i)) for i in listed}

    def recovery_data(self, certifications):
        for j in above(self.P, 0):
            require(len(certifications[j]) == secret_size(self.P) + 64 + SIG, "certification")
        data = le(len(self.d.bytes), 4) + self.d.bytes + self.views[4] + self.public
        data += b"".join(certifications[j] for j in above(self.P, 0))
        check(data)
        return data


# The recovery data is public. It fixes the key, and holds each party's secrets under that party's seed.

def group(d, view, public):
    P, r = d.P, Reader(public)
    rho, sid = r.take(32), r.take(64)
    ids = {j: r.take(ids_size(P, j)) for j in d.keys}
    images = {U: r.mod_q(P.n2) for U in subsets(P.N, P.T - 1)}
    r.done()
    t = sum(images.values()) % q
    gid = HK(b"group", [d.pid, view, HK(b"public", [public])])
    return Record(d=d, P=P, gid=gid, rho=rho, sid=sid, ids=ids, images=images, t=t, pk=pk_encode(rho, power2round(t)[0]))


def certified(g, j, box): return HK(b"certify", [g.gid, le(j, 2), box])


def check(data):
    """The group of recovery data that all N parties have certified."""
    r = Reader(data)
    d = read_description(r.take(r.number(4)))
    P = d.P
    view, public = r.take(64), r.take(96 + sum(ids_size(P, j) for j in d.keys) + image_size(P) * len(subsets(P.N, P.T - 1)))
    boxes = {j: (r.take(secret_size(P) + 64), r.take(SIG)) for j in d.keys}
    r.done()
    g = group(d, view, public)
    for j, (box, sig) in boxes.items():
        require(identity_verifies(d.keys[j], b"certify", certified(g, j, box), sig), "certification")  # (V10)
    g.boxes = {j: box for j, (box, _) in boxes.items()}
    return g


def make_box(seed, gid, i, secret):
    mac = HK(b"mac", [seed, gid, le(i, 2), secret])
    return xor(secret, HK(b"box", [seed, mac], len(secret))) + mac


def open_box(seed, gid, i, box):
    secret = xor(box[:-64], HK(b"box", [seed, box[-64:]], len(box) - 64))
    require(HK(b"mac", [seed, gid, le(i, 2), secret]) == box[-64:], "the box does not open")
    return secret


def seed_ids(g): return {U: x for j in g.ids for U, x in zip(dealt(g.P, j), split(g.ids[j], 64))}


def key_from_seeds(g, seeds, i, j):
    return H(g.P, b"pair", [g.sid, set_code({i, j})] + [seeds[U] for U in common(g.P, i, j)], 32)


def estimate(g, pieces, j, key, variances):
    """The sum of the pieces that this party and j both hold, plus noise that their key fixes."""
    x = sample(g.P, key, ESTIMATE, H(g.P, b"estimate", [g.sid]), (variances[0], 1), (variances[1], 1))
    require(x is not None, "the sampler gave no value")
    return x + scale(g.P, sum(s for U, s in pieces.items() if j not in U))


def load(g, i, secret):
    """A party's keys and pieces from its secrets, tested against the public data."""
    P, keys, session_seed = g.P, split(secret, 32), None
    if P.seed_keys:
        seeds = dict(zip(held(P, i), keys))
        for U, seed in seeds.items():
            require(seed_id(P, seed, g.sid, U) == seed_ids(g)[U], "seed")  # (V8)
        key, pair = key_from_seeds(g, seeds, i, i), {j: key_from_seeds(g, seeds, i, j) for j in g.ids if j != i}
    else:
        key, session_seed = root_keys(P, keys[0])
        pair = dict(zip([j for j in g.ids if j != i and P.form != "open"], keys[1:]))
        seeds = dict(zip(held(P, i), keys[1 + len(pair):]))
        require(key_id(P, key, g.sid, i, i) == g.ids[i][:64], "own key")  # (V8)
        require(P.form != "open" or fips.keygen(87, session_seed)[0] == g.ids[i][64:], "session key")
        for j in pair:
            require(key_id(P, pair[j], g.sid, i, j) == split(g.ids[min(i, j)], 64)[abs(i - j)], "pair key")  # (V8)
    pieces = {U: piece(P, seed, g.sid, U) for U, seed in seeds.items()}
    for U, s in pieces.items():
        require(s is not None and (image(P, g.rho, s) == g.images[U]).all(), "piece")  # (V8)
    estimates = {j: estimate(g, pieces, j, pair[j], P.estimate[:2]) for j in pair if any(P.estimate[:2])}
    if P.estimate[4:]:
        estimates[i] = estimate(g, pieces, i, key, P.estimate[4:6])
    mine = [S for S in subsets(P.N, P.T) if i in S]
    require(all(key_check(P, P.place(i, S), residual(P, pieces, estimates, i, S)) for S in mine), "key check")  # (V9)
    return Record(g=g, i=i, key=key, session_seed=session_seed, pair=pair, seeds=seeds, pieces=pieces, estimates=estimates)


def recover(seed, description, data, i=0, box=None):
    """The share of a seed under the trusted description. After a repair, the new device names its place i and its own box."""
    require(data.startswith(le(len(description), 4) + description), "the data hold another description")
    g = check(data)
    require(not i or g.P.seed_keys and i in g.ids and len(box) == secret_size(g.P) + 64, "no such repaired share")
    i = i or place_of(g.d, seed)
    box = box or g.boxes[i]
    a = load(g, i, open_box(seed, g.gid, i, box))
    a.mac = box[-64:]
    return a


# A key is published once each party has shown that its stored seed and the recovery data give its share.

MAGIC = b"rime/record"


def acknowledge(seed, description, gid, data, fresh):
    require(recover(seed, description, data).g.gid == gid, "another group")
    return identity_sign(seed, b"ack", gid, fresh)


def confirm(data, acks): return MAGIC + le(len(data), 4) + data + b"".join(acks)


def confirmed(pid, record):
    """The group of a confirmed record, for a relying party that knows the hash pid of the description."""
    r = Reader(record)
    require(r.take(len(MAGIC)) == MAGIC, "not a confirmed record")
    g = check(data := r.take(r.number(4)))
    acks = {j: r.take(SIG) for j in g.ids}
    r.done()
    require(g.d.pid == pid, "another description")
    for j, ack in acks.items():
        require(identity_verifies(g.d.keys[j], b"ack", g.gid, ack), "acknowledgement")
    g.data = data
    return g
