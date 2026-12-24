"""Graupel's resharing, key file and erasure on messages, with named rules that a play can drop.

Real: the steps of section 8 of specs/graupel-keygen.md at their sizes, that is committees, requests, ML-KEM-1024, pair
keys, tags, points, blinds, weights, lists, records and all messages as bytes, and the report and key file of section 9.
Under all rules, which are those of RESHARE_RULES, the parties give each line of graupel/reshare/vectors/run.txt
(attacks-graupel-reshare-parties.py tests this). Signing, and the ideal evaluation under it, are those of _graupel.py.
On a smaller ring a point has that ring's size and 40 blinds.
Left out, so each play keeps to these rules itself: steps in order and once in each process, no run where a share of the
committee stands, bindings, stored key files at admission, checksums and the keyed form of the mark. A host is a
dictionary of places with step 3 of section 9 alone. Move.start tells the request anew at each call.
"""
from functools import lru_cache

from cryptography.hazmat.primitives.asymmetric.mlkem import MLKEM1024PrivateKey

from _graupel import *
from _graupel_ring import _intt, _mix, _ntt

BLINDS, NEW, CAPSULE = 40, 128, 1568
RESHARE_RULES = {
    "told": "the party was told this request", "hashes": "group key and committees hash to the fields of the request",
    "R1 size": "S lists T or more parties", "R1 rising": "S rises strictly", "R1 own": "an old party finds its number and its committee",
    "R2": "the new order is above the old one", "keys apart": "no key stands twice in the two committees",
    "table": "the table has the hash in the group key", "zero point": "the zero rows' halves have no common zero",
    "own nonce": "the own nonce stands at its place", "joined": "an old party tests all tags before it deals",
    "dealt": "a new party tests the dealers' tags", "own bytes": "the own 64 bytes stand at their place",
    "weights": "a new party tests the tags on the view before it lists", "R3": "the own list stands at its place",
    "R4": "the lists lie on one polynomial", "R5": "the values at 0 are small",
    "stored handle": "the last tags name the handle, which holds the lists", "record": "the coin key hashes the record",
    "durable": "the last tags leave only after a whole write",
}


# FIPS 203: Encaps_internal, since the steps fix its coins. Keys and decapsulation come from the stock library.
_Z = np.array([[pow(17, (2 * int(format(i, "07b")[::-1], 2) + 1) * j, 3329) for j in range(128)] for i in range(128)])
_ZI = np.array([[pow(int(x), -1, 3329) * pow(128, -1, 3329) % 3329 for x in row] for row in _Z]).T
_kem_ntt = lambda f, m=_Z: (f.reshape(-1, 128, 2).transpose(0, 2, 1) @ m.T % 3329).transpose(0, 2, 1)
_bits = lambda b: np.unpackbits(np.frombuffer(b, dtype=np.uint8), bitorder="little").astype(np.int64)


def _kem_mul(a, b):
    return np.stack([a[..., 0] * b[..., 0] + a[..., 1] * b[..., 1] % 3329 * _Z[:, 1], a[..., 0] * b[..., 1] + a[..., 1] * b[..., 0]], -1) % 3329


@lru_cache(512)
def _kem_public(ek):
    def sample(i, j):
        b = np.frombuffer(hashlib.shake_128(ek[1536:] + bytes([i, j])).digest(840), dtype=np.uint8).astype(np.int64).reshape(-1, 3)
        v = np.stack([b[:, 0] + 256 * (b[:, 1] % 16), b[:, 1] // 16 + 16 * b[:, 2]], 1).ravel()
        return v[v < 3329][:256].reshape(128, 2)
    t = (_bits(ek[:1536]).reshape(-1, 12) << np.arange(12)).sum(1)
    return np.array([[sample(i, j) for j in range(4)] for i in range(4)]), t.reshape(4, 128, 2), bool((t < 3329).all())


def encapsulate(ek, m):
    """(capsule, secret)"""
    g = hashlib.sha3_512(m + hashlib.sha3_256(ek).digest()).digest()
    x = np.array([_bits(hashlib.shake_256(g[32:] + bytes([n])).digest(128)).reshape(256, 2, 2).sum(2) @ [1, -1] for n in range(9)])
    (a, t, _), y = _kem_public(ek), _kem_ntt(x[:4] % 3329)
    u = _kem_ntt(_kem_mul(a, y[None]).sum(1) % 3329, _ZI).reshape(4, 256) + x[4:8]
    v = _kem_ntt(_kem_mul(t, y).sum(0) % 3329, _ZI).reshape(256) + x[8] + 1665 * _bits(m)
    press = lambda z, d: pack(((z % 3329 << d) + 1664) // 3329 % (1 << d), 1 << d)
    return press(u, 11) + press(v, 5), g[:32]


@lru_cache(512)
def _kem_private(host):
    return MLKEM1024PrivateKey.from_seed_bytes(host)


kem_key = lambda host: _kem_private(host).public_key().public_bytes_raw()
decapsulate = lambda host, capsule: _kem_private(host).decapsulate(capsule)


class Committee:
    def __init__(self, T, order, keys):
        self.T, self.order, self.keys = T, order, list(keys)
        self.hash = Hash("committee", T, len(self.keys), hashes.num(order, 8), *self.keys)

    def valid(self):
        return 2 <= self.T <= len(self.keys) <= 128 and all(len(k) == 1568 and _kem_public(k)[2] for k in self.keys)


def register(deal, committee):
    """The dealer writes its committee, order 0, a zero origin and the mark into all records."""
    for r in deal.records.values():
        r.update(order=0, committee=committee.hash, origin=bytes(64), mark=1)


def record_bytes(r):
    return (r["group"] + bytes([r["i"]]) + r["share"] + b"".join(r["pair"]) + r["ck"] + hashes.num(r["order"], 8)
            + r["committee"] + r["origin"] + bytes([r["mark"]]))


def report_of(r):
    return hashes.num(r["order"], 8) + r["committee"] + r["group"] + r["origin"]


def request(group, old, new, S):
    return Hash("key", group) + old.hash + new.hash + bytes(S)


def read_q(data, count):
    n = (28 * count + 7) // 8
    return np.array([unpack(data[n * p:n * (p + 1)], QS[p], count) for p in CHAIN])


size_q = lambda count: 6 * ((28 * count + 7) // 8)
scalar = lambda w: np.array([w % p for p in QS[:6]]).reshape(6, 1)
M6 = MODS[:, 0]


def weight_at(points, x, a):
    """The Lagrange weight of the point a in the value at x, mod Q."""
    w = 1
    for k in points:
        if k != a:
            w = w * (x - k) * pow(a - k, -1, Q) % Q
    return w


def through(values, x):
    """The value at x of the polynomial through {point: residues}."""
    return sum(v * scalar(weight_at(list(values), x, a)) % M6 for a, v in values.items()) % M6


def pair_key(a, b, tid, from_a, from_b, secret_ab, secret_ba):
    both = (from_a, from_b) if a < b else (from_b, from_a)
    return xor(PRF(secret_ab, "pair", a, b, tid, *both).read(32), PRF(secret_ba, "pair", b, a, tid, *both).read(32))


def tag(key, rid, a, b, name, sender, view):
    return PRF(key, "echo", rid, min(a, b), max(a, b), name, sender, view).read(32)


def stream(key, rid, a, b, name, count):
    return np.array([uniform(PRF(key, "reshare-point", rid, min(a, b), max(a, b), name, p), QS[p], count) for p in CHAIN])


def weights_of(rid, fresh, n):
    """The 40 vectors of step 4, each of 3 n values."""
    return (np.frombuffer(G("reshare-weights", rid, fresh).read(BLINDS * 3 * n), dtype=np.uint8).astype(np.int16) - 128).reshape(BLINDS, 3 * n)


def weighed(loaded, weights, x, first=True):
    """<wt_k, (ct0 + ct1 x)> over the zero rows for x by coefficient (6, n), as residues (6, 40). first=False leaves ct0 out."""
    R = loaded.ring
    e = R.ev(x.reshape(6, R.c, 256))
    phases = np.concatenate([R.co((R.mul(c1, e) + (c0 if first else 0)) % MODS).reshape(6, -1) for c0, c1 in loaded.rows["zero"]], axis=1)
    return (phases.astype(np.float64) @ weights.T.astype(np.float64)).astype(np.int64) % M6


class Participant:
    """What old and new parties share. told is the set of requests that the operator has told. A telling admits one run."""

    def __init__(self, host, group, old, new, req, fresh, told, drop):
        assert set(drop) <= set(RESHARE_RULES), drop
        self.host, self.group, self.old, self.new, self.fresh, self.drop = host, group, old, new, fresh, frozenset(drop)
        g, self.S = read_group(group), list(req[192:])
        self.check("told", req in told)
        told.discard(req)
        self.check("hashes", req[:192] == g["kid"] + old.hash + new.hash and old.valid() and new.valid()
                   and (old.T, len(old.keys)) == (g["T"], g["N"]))
        self.check("R1 size", len(self.S) >= g["T"])
        self.check("R1 rising", all(a < b for a, b in zip(self.S, self.S[1:])))
        self.check("form", all(1 <= j <= g["N"] for j in self.S))
        self.check("R2", new.order > old.order)
        self.check("keys apart", len(set(old.keys + new.keys)) == len(old.keys) + len(new.keys))
        self.tid = Hash("reshare-task", req)
        self.numbers = self.S + [NEW + i for i in range(1, len(new.keys) + 1)]
        self.ek = [old.keys[j - 1] for j in self.S] + new.keys
        self.keys = [bytes(32)] * len(self.numbers)

    def check(self, rule, holds):
        if not holds and rule not in self.drop:
            raise Refuse(rule)

    def clone(self):
        return copy.copy(self)

    def coins(self, use, n, view):
        return PRF(self.lasting, "reshare-draw", self.numbers[self.place], self.fresh, use, n, view)

    def keyed(self, place):
        m = len(self.S)
        return [o for o in range(len(self.numbers)) if o != place and (place >= m or o >= m)]

    def tag(self, o, name, view, sender=None):
        a, b = self.numbers[self.place], self.numbers[o]
        return tag(self.keys[o], self.rid, a, b, name, a if sender is None else b, view)

    def stream(self, o, name):
        return stream(self.keys[o], self.rid, self.numbers[self.place], self.numbers[o], name, self.n + BLINDS)

    def test_tags(self, rule, reply, places, name, view):
        self.check("length", len(reply) == 32 * len(places))
        self.check(rule, reply == b"".join(self.tag(o, name, view, o) for o in places))

    def step1(self):
        self.nonce = self.coins("nonce", 0, self.tid).read(64)
        self.sent = {o: encapsulate(self.ek[o], self.coins("capsule", self.numbers[o], self.tid).read(32)) for o in self.keyed(self.place)}
        return self.nonce + b"".join(c for c, _ in self.sent.values())

    def step2(self, reply):
        count = len(self.numbers)
        self.check("length", len(reply) == 64 * count + CAPSULE * len(self.sent))
        self.check("own nonce", split(reply[:64 * count], 64)[self.place] == self.nonce)
        self.rid, self.keys = Hash("reshare-id", self.tid, bytes(self.S), reply[:64 * count]), list(self.keys)
        for (o, (to, secret)), back in zip(self.sent.items(), split(reply[64 * count:], CAPSULE)):
            self.keys[o] = pair_key(self.numbers[self.place], self.numbers[o], self.tid, to, back, secret, decapsulate(self.host, back))
        return b"".join(self.tag(o, "joined", self.rid) for o in range(len(self.S)) if o != self.place)


class Old(Participant):
    def __init__(self, record, host, n, old, new, req, fresh, told, drop=()):
        super().__init__(host, record["group"], old, new, req, fresh, told, drop)
        self.check("R1 own", record["i"] in self.S and (old.hash, old.order) == (record["committee"], record["order"])
                   and kem_key(host) == old.keys[record["i"] - 1])
        self.n, self.place, self.lasting, self.share = n, self.S.index(record["i"]), record["ck"], read_q(record["share"], n)
        self.keys[:len(self.S)] = [record["pair"][j - 1] for j in self.S]

    def blinds(self):
        w = [1, 6]
        while len(w) < 26:
            w.append(7 * w[-1] - w[-2])
        draws = chain(self.coins("blinds", 0, self.rid), [1], 27 * BLINDS).reshape(BLINDS, 27)
        return draws.astype(object) @ np.array(w + [542 << 61], dtype=object)

    def dealt(self):
        """The values at 0."""
        return np.hstack([self.share * scalar(weight_at(self.S, 0, self.S[self.place])) % M6, rns(self.blinds())])

    def step3(self, reply):
        m, T, N = len(self.S), self.new.T, len(self.new.keys)
        self.test_tags("joined", reply, [o for o in range(m + N) if o != self.place], "joined", self.rid)
        values = {0: self.dealt(), **{i: self.stream(m + i - 1, "point") for i in range(1, T)}}
        far = [pack_q((through(values, i) + self.stream(m + i - 1, "pad")) % M6) for i in range(T, N + 1)]
        return b"".join(self.tag(m + i, "dealt", self.rid) for i in range(N)) + b"".join(far)


class New(Participant):
    def __init__(self, host, hk, index, group, loaded, old, new, req, fresh, told, drop=(), read=weights_of):
        super().__init__(host, group, old, new, req, fresh, told, drop)
        self.loaded, self.n, self.index, self.lasting, self.read, self.record = loaded, loaded.ring.n, index, hk, read, None
        self.check("table", loaded.hash == read_group(group)["table"])
        self.check("zero point", not loaded.zero_point)
        self.check("own key", kem_key(host) == new.keys[index - 1])
        self.place = len(self.S) + index - 1
        self.others = [o for o in range(len(self.S), len(self.numbers)) if o != self.place]

    def step4(self, reply):
        m, size, far = len(self.S), size_q(self.n + BLINDS), self.index >= self.new.T
        self.check("length", len(reply) == 32 * m + far * m * size)
        self.test_tags("dealt", reply[:32 * m], range(m), "dealt", self.rid)
        got = lambda j: read_q(reply[32 * m + size * j:][:size], self.n + BLINDS) - self.stream(j, "pad")
        self.point = sum(got(j) if far else self.stream(j, "point") for j in range(m)) % M6
        self.bytes = self.coins("weights", 0, self.rid).read(64)
        return self.bytes

    def step5(self, reply):
        self.check("length", len(reply) == 64 * len(self.new.keys))
        self.check("own bytes", split(reply, 64)[self.index - 1] == self.bytes)
        self.view, self.weights = Hash("reshare-view", self.rid, reply), self.read(self.rid, reply, self.n)
        return b"".join(self.tag(o, "weights", self.view) for o in self.others)

    def step6(self, reply):
        self.test_tags("weights", reply, self.others, "weights", self.view)
        self.list = pack_q((weighed(self.loaded, self.weights, self.point[:, :self.n]) + self.point[:, self.n:]) % M6)
        return self.list

    def step7(self, reply, cut=False):
        """Stores the record and the tags, and gives the own tags. With cut=True the write fails."""
        T, N = self.new.T, len(self.new.keys)
        self.check("length", len(reply) == N * size_q(BLINDS))
        parts = split(reply, size_q(BLINDS))
        self.check("R3", parts[self.index - 1] == self.list)
        lists = {i + 1: read_q(x, BLINDS) for i, x in enumerate(parts)}
        low = {i: lists[i] for i in range(1, T + 1)}
        self.check("R4", all((through(low, i) == lists[i]).all() for i in range(T + 1, N + 1)))
        self.check("R5", all(abs(x) < 2**85 for x in centred(crt(through(low, 0)), Q)))
        handle = Hash("reshare-handle", self.view, reply)
        named = self.view if "stored handle" in self.drop else handle
        stored = lambda j: PRF(self.keys[len(self.S) + j - 1], "stored", self.rid, min(j, self.index), max(j, self.index)).read(32)
        pair = [bytes(32) if j == self.index else stored(j) for j in range(1, N + 1)]
        share = pack_q(self.point[:, :self.n])
        hashed = [] if "record" in self.drop else [Hash("record", share, b"".join(pair))]
        self.record = dict(group=handle + bytes([T, N]) + self.group[66:], i=self.index, share=share, pair=pair,
                           ck=PRF(self.lasting, "coin-key", handle, *hashed).read(32), order=self.new.order,
                           committee=self.new.hash, origin=self.group[:64], mark=0)
        self.expected = b"".join(self.tag(o, "stored", named, o) for o in self.others)
        self.record, self.expected = (None, b"") if cut else (self.record, self.expected)
        self.check("durable", self.record)
        return b"".join(self.tag(o, "stored", named) for o in self.others)

    def finish(self, reply):
        self.check("stored", reply == self.expected and any(self.expected[-16:]))  # a cut record of tags ends in zeros
        self.record["mark"] = 1


class Relay:
    """The coordinator's steps. Messages come as lists, by place: the entries of S, then the new parties."""

    def __init__(self, group, old, new, S, n):
        self.request, self.S, self.m, self.T, self.N, self.n = request(group, old, new, S), list(S), len(S), new.T, len(new.keys), n
        self.tid, self.seen = Hash("reshare-task", self.request), {}

    def capsule(self, sent, a, b):
        """The capsule from place a to place b."""
        return sent[a][64 + CAPSULE * (b - self.m if a < self.m else b - (b > a)):][:CAPSULE]

    def after1(self, sent):
        self.seen[1], nonces, every = sent, b"".join(x[:64] for x in sent), range(self.m + self.N)
        self.rid = Hash("reshare-id", self.tid, bytes(self.S), nonces)
        return [nonces + b"".join(self.capsule(sent, a, b) for a in every if a != b and max(a, b) >= self.m) for b in every]

    @staticmethod
    def tags(sent, count):
        return [b"".join(x[32 * (b - (b > a)):][:32] for a, x in enumerate(sent) if a != b) for b in range(count)]

    def after2(self, sent):
        return self.tags(sent, self.m)

    def point(self, message, i):
        """The padded point for new party i in a dealer's message."""
        size = size_q(self.n + BLINDS)
        return message[32 * self.N + size * (i - self.T):][:size]

    def after3(self, sent):
        self.seen[3] = sent
        return [b"".join(x[32 * i - 32:32 * i] for x in sent) + b"".join(self.point(x, i) for x in sent if i >= self.T)
                for i in range(1, self.N + 1)]

    def shifted(self, reply, by):
        """The reply of step 3 to a far party, with residues (6, n + 40) added to the first dealer's point."""
        at, size = 32 * self.m, size_q(self.n + BLINDS)
        return reply[:at] + pack_q((read_q(reply[at:at + size], self.n + BLINDS) + by) % M6) + reply[at + size:]

    def after5(self, sent):
        return self.tags(sent, self.N)


def greet(relay, olds, news):
    """Steps 1 to 3 of an honest relay. Gives the replies to the new parties."""
    every = olds + news
    replies = relay.after1([p.step1() for p in every])
    replies = relay.after2([p.step2(r) for p, r in zip(every, replies)])
    return relay.after3([p.step3(r) for p, r in zip(olds, replies)])


def to_lists(relay, news, replies):
    """Steps 4 to 6. Gives the list of fresh bytes and the lists."""
    fresh = b"".join(p.step4(r) for p, r in zip(news, replies))
    tags = relay.after5([p.step5(fresh) for p in news])
    return fresh, [p.step6(r) for p, r in zip(news, tags)]


def store(relay, news, lists):
    """Step 7 and the marks."""
    for p, r in zip(news, relay.after5([p.step7(b"".join(lists)) for p in news])):
        p.finish(r)
    return [p.record for p in news]


class Move:
    """Seeds and parties of a dealt key and of one target committee. Host k has its ML-KEM seed under the label."""

    def __init__(self, deal, T, N, label, order=1, first=None):
        self.deal, self.label, self.n = deal, label, deal.ring.n
        self.old_hosts = [seed(label + " host", 64, k) for k in range(deal.N)]
        self.new_hosts = [seed(label + " host", 64, (deal.N if first is None else first) + k) for k in range(N)]
        self.old, self.new = Committee(deal.T, 0, map(kem_key, self.old_hosts)), Committee(T, order, map(kem_key, self.new_hosts))
        register(deal, self.old)

    def start(self, S, run=0, drop=(), told=True, olds=None, **options):
        """A relay, and the parties after admission. options maps new<i> to further arguments of that party."""
        relay = Relay(self.deal.group, self.old, self.new, S, self.n)
        word = lambda: {relay.request} if told else set()
        olds = [Old(self.deal.records[j], self.old_hosts[j - 1], self.n, self.old, self.new, relay.request,
                    seed(f"{self.label}/reshare/{j - 1}", 48, run), word(), drop) for j in (S if olds is None else olds)]
        news = []
        for i, host in enumerate(self.new_hosts, 1):
            k, more = self.deal.N + i - 1, dict(loaded=self.deal.loaded, drop=drop) | options.get(f"new{i}", {})
            news.append(New(host, seed(f"{self.label}/lasting/{k}", 32), i, self.deal.group, more.pop("loaded"), self.old, self.new,
                            relay.request, seed(f"{self.label}/reshare/{k}", 48, run), word(), **more))
        return relay, olds, news


def loaded_from(deal, rows):
    """Loads these bytes in place of the deal's seed and rows under ok, beside the same rows under sk."""
    rest = deal.secret["file"][len(deal.table):]  # the stand-in's part of the table, which is only hashed here
    return Loaded(deal.ring, rows, table.table_hash(rows + rest), deal.loaded.ev, deal.half)


# Section 9.
class Signer(Party):
    """A party of signing that also takes a request for the key file. It ignores the M' that the coordinator offers."""

    def __init__(self, record, loaded, **options):
        super().__init__(record, loaded, **options)
        self.record = record

    def formed(self, offered):
        return file_message(report_of(self.record))

    def key_file(self, req, offered):
        """R1 on the file's M', with the mark in place of C7. The formatting of messages is replaced for this one call."""
        if not self.record["mark"]:
            raise Refuse("mark")
        formed, approvals, self.application = self.formed(offered), self.application, Application(everything=True)
        keep, mldsa.format_message = mldsa.format_message, lambda msg, ctx: formed
        try:
            return self.R1(req, b"", b"")
        finally:
            mldsa.format_message, self.application = keep, approvals


file_message = lambda report: b"\xff" + Hash("report", report)


def sign_file(records, loaded, label, kind=Signer, report=None):
    """A coordinator asks these records for their key file. Gives (report, signature), or None after 14 attempts."""
    parties = {r["i"]: kind(r, loaded, source=Source(f"{label} {r['i']}")) for r in records}
    co, report = Coordinator(records[0]["group"]), report or report_of(records[0])
    prepare(co, parties, 2)
    req = co.request(range(14), b"", b"")
    co.formatted = file_message(report)
    co.mu = mldsa.mu_of(co.g["pk"], co.formatted)
    v = co.after_R2(each(parties, "R2", co.after_R1(each(parties, "key_file", req, co.formatted))))
    sent = each(parties, "R3", co.values(v))
    return next(((report, s) for s in (co.finish(j, sent) for j in v) if s), None)


def file_holds(pk, file):
    """The stock verifier, on the mu of the file's message."""
    try:
        MLDSA65PublicKey.from_public_bytes(pk).verify_mu(file[1], mldsa.mu_of(pk, file_message(file[0])))
        return True
    except InvalidSignature:
        return False


def take_file(places, file):
    """Step 3 at a host, whose places map names to records: a valid file erases the places of its key at lower orders."""
    report = file[0]
    order, key = int.from_bytes(report[:8], "little"), report[72 + 66:72 + 2082]
    if file_holds(key[:1952], file):
        for name in [k for k, r in places.items() if r["group"][66:] == key and r["order"] < order]:
            del places[name]


def signs(records, loaded, label):
    """Whether these records sign a message for the stock verifier within 14 attempts."""
    parties, co = {r["i"]: Party(r, loaded, source=Source(f"{label} {r['i']}")) for r in records}, Coordinator(records[0]["group"])
    try:
        prepare(co, parties, 2)
        v, sent = session(co, parties, range(14), b"a message")
    except Refuse:
        return False
    return any(s and stock_accepts(co.g["pk"], b"a message", s) for s in (co.finish(j, sent) for j in v))


def opened(records, n):
    """The value at 0 through these shares, by coefficient and centred at the first prime, if all primes agree on it."""
    x = through({r["i"]: read_q(r["share"], n) for r in records}, 0)
    small = centred(x[0], QS[0])
    return small.reshape(-1, 256) if ((x - small) % M6 == 0).all() else None


# Equations on the opening key.
def rows_on(loaded, weights, prime=0, halves=None):
    """The matrix that gives <wt_k, (ct1 x)> over the zero rows from x in evaluation form, at one prime."""
    R = loaded.ring
    p, zetas, f, _, m7, _, m11 = R.at[prime]
    halves, out = halves or [c1[prime] for _, c1 in loaded.rows["zero"]], 0
    for z, c1 in enumerate(halves):
        w = weights[:, z * R.n:(z + 1) * R.n].reshape(-1, 256).astype(np.int64)
        x = np.ascontiguousarray(np.hstack([w[:, :1], -w[:, :0:-1]]) % p)
        _ntt(x, p, zetas)
        _mix(x, m11, len(weights) * R.b7, 1, p)
        for k in range(len(weights)):
            _mix(x[k * R.c:(k + 1) * R.c], m7, 1, R.b11, p)
        out = (out + x.reshape(len(weights), -1) * f % p * c1.ravel()) % p
    return out


@njit(cache=True)
def _invert(a, p):
    """Row operations that bring the first columns of a to the unit matrix. Gives the order of rows, with -1 first on a failure."""
    rows, n = np.arange(a.shape[0]), a.shape[1] // 2
    for c in range(n):
        r = c
        while r < a.shape[0] and a[r, c] == 0:
            r += 1
        if r == a.shape[0]:
            rows[0] = -1
            return rows
        rows[c], rows[r] = rows[r], rows[c]
        for t in range(n):
            a[c, t], a[r, t] = a[r, t], a[c, t]
        for t in range(n, n + c):
            a[c, t], a[r, t] = a[r, t], a[c, t]
        a[c, n + c] = 1
        f, e, base = 1, p - 2, a[c, c]
        while e:
            if e & 1:
                f = f * base % p
            base, e = base * base % p, e >> 1
        for t in range(c, n + c + 1):
            a[c, t] = a[c, t] * f % p
        for r in range(a.shape[0]):
            f = a[r, c]
            if r != c and f:
                for t in range(c, n + c + 1):
                    a[r, t] = (a[r, t] + (p - f) * a[c, t]) % p
    return rows


@njit(cache=True, nogil=True)
def _join(target, high, low, p, keep):
    inv = 1.0 / p
    for i in range(target.shape[0]):
        for j in range(target.shape[1]):
            h = high[i, j] - np.floor(high[i, j] * inv) * p
            x = h * 16384.0 + low[i, j]
            x = keep * target[i, j] - x
            x -= np.floor(x * inv) * p
            target[i, j] = np.int32(x + p if x < 0 else x - p if x >= p else x)


def solve_large(a, p, width=256, threads=4):
    """Solves the system whose rows are (coefficients, value) modulo a prime p < 2^28, in place on an int32 array.
    Gives (solution, whether the spare rows agree), or None if the rows do not fix it."""
    from concurrent.futures import ThreadPoolExecutor
    n = a.shape[1] - 1

    def less(target, left, right, keep):  # target = keep * target - left * right
        left = left.astype(np.int64)
        _join(target, (left >> 14).astype(np.float64) @ right, (left & 16383).astype(np.float64) @ right, p, keep)

    if a.shape[0] < n:
        return None
    with ThreadPoolExecutor(threads) as pool:
        for k in range(0, n, width):
            e = min(k + width, n)
            work = np.zeros((min(a.shape[0] - k, e - k + 64), 2 * (e - k)), dtype=np.int64)
            work[:, :e - k] = a[k:k + len(work), k:e]
            rows = _invert(work, p)
            if rows[0] < 0:
                return None
            a[k:k + len(work)] = a[k + rows]
            less(a[k:e, e:], (p - work[:e - k, e - k:]) % p, a[k:e, e:].astype(np.float64), 0)
            right = a[k:e, e:].astype(np.float64)
            list(pool.map(lambda r: less(a[r:r + 384, e:], a[r:r + 384, k:e], right, 1), range(e, a.shape[0], 384)))
    x = a[:n, n].astype(np.int64)
    for k in range((n - 1) // width * width, -1, -width):
        e = min(k + width, n)
        x[k:e] = (x[k:e] - ((a[k:e, e:n].astype(np.int64) * x[e:]) % p).sum(axis=1)) % p
    return x, not a[n:, n].any()


def key_from_rows(loaded, rows, values, prime=0):
    """The opening key by coefficient, from equations on its evaluation form. None if they do not fix it."""
    found = solve_large(np.hstack([rows, np.asarray(values).reshape(-1, 1)]).astype(np.int32), QS[prime])
    return found and centred(loaded.ring.co1(found[0], prime), QS[prime])
