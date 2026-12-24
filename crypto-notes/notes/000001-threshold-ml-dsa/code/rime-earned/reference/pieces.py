"""Rime with earned responses: keys on replicated pieces (section 6 of specs/rime-earned.md). A set is a rising tuple."""
from copy import copy

from earned import *

SIG, CONTEXT = 4627, b"rime-wider/keygen"


def HW(tag, parts, size=64): return cSHAKE256.new(b"".join(parts), b"rime-wider/" + tag).read(size)
def sets(P, size): return list(combinations(P.parties, size))
def groups(P): return [G for k in sorted(P.sizes) for G in sets(P, k)]
def held(P, i): return [m for m, U in enumerate(sets(P, P.g)) if i in U]
def dealt(P, i): return [m for m, U in enumerate(sets(P, P.g)) if i == U[0]]
def meet(A, B): return len(set(A) & set(B))
def Whole(p): return p + 512 >> 10


def Vector(P, v, tag, parts):
    """Sample(v X1 / 2^8, v X2 / 2^8) on the stream HW(tag, parts)."""
    x = sample_from(Record(n1=P.N1, n2=P.N2), HW(tag, parts, (P.N1 + P.N2) // 512 * 64 * 136), (v * P.X1, 2**8), (v * P.X2, 2**8))
    require(x is not None, "a draw failed")
    return x


def Piece(P, seed, salt, m): return Vector(P, P.gam, b"piece", [seed, salt, le(m, 8)])


def Shares(g, i, seeds):
    """Line 3 of Load: pieces, estimates and keys of party i, from the joined seeds of the pieces that it holds."""
    P, seeds = g.P, dict(zip(held(g.P, i), split(seeds, 32)))
    U = sets(P, P.g)
    def Common(G): return b"".join(seed for m, seed in seeds.items() if set(G) <= set(U[m]))
    p = {U[m]: Piece(P, seed, g.salt, m) for m, seed in seeds.items()}
    noise = {G: Vector(P, P.sizes[len(G)][0], b"noise", [HW(b"group-key", [code(P, G), Common(G)], 32), g.salt, le(m, 8)])
             for m, G in enumerate(groups(P)) if i in G}
    est = {G: x + sum(p[V] for V in p if set(G) <= set(V)) for G, x in noise.items()}
    pair = {l: H(b"pair", [g.gid, le(min(i, l), 2), le(max(i, l), 2), Common([i, l])], 32) for l in P.parties if l != i}
    key = Record(g=g, i=i, p=p, noise=noise, est=est, pair=pair.get, Common=Common, kappa=H(b"own", [g.gid, le(i, 2), Common([i])], 32))
    key.form = lambda S: Formed(key, S)
    return key


def Drawn(seed, key):
    return H(b"drawn", [seed, le(key.i, 2), key.g.gid, b"".join(H(b"vector", [pack(x, 32)], 32) for x in [*key.p.values(), *key.noise.values()])])


def Rest(key, S):
    P = key.g.P
    return (sum(P.den // meet(U, S) * p for U, p in key.p.items())
            - P.odd * sum(P.sizes[len(G)][meet(G, S)] * est for G, est in key.est.items()))


def Formed(key, S):
    """The digest held, which finds faults in memory and never leaves the process, is left out."""
    P, X = key.g.P, Rest(key, S)
    require(P.nc or InRange(P, X), "E2")
    return X, sum((Whole(p[:P.N1]) for U, p in key.p.items() if min(set(U) & set(S)) == key.i), np.zeros(P.N1, np.int64))


def KeyCheck(key):
    P = key.g.P
    xh = np.array([Rest(key, S) for S in sets(P, P.T) if key.i in S])
    xt, one, two = (xh + P.den // 2) // P.den, slice(P.N1), slice(P.N1, None)
    return (all(-2**nb <= xt[:, part].min() and xt[:, part].max() < 2**nb for part, nb in ((one, P.nb1), (two, P.nb2)))
            and all(P.a1 * (P.R2 - 1) * dot(x[one], x[one]) + P.a2 * (P.R1 - 1) * dot(x[two], x[two]) <= P.nr * (P.R1 - 1) * (P.R2 - 1) * P.den**2 for x in xh)
            and bool((Hits(P, key.kappa, H(b"check", [key.g.gid, le(key.i, 2)]), xt, range(P.nc)) <= P.counts).all()))


def identity(seed): return require(any(seed), "a seed of zeros") or fips.keygen(87, HW(b"sub-seed", [seed, b"identity"], 32))
def kem_keys(seed): return fips.kem_keygen(*split(HW(b"sub-seed-64", [seed, b"kem"]), 32))
def enrolment(seed): return identity(seed)[0] + kem_keys(seed)[0]
def Signed(did, view, r, j, body): return HW(b"entry", [did, view, le(r, 1), le(j, 2), body])
def blame(test, failed): require(not failed, test, min(failed, default=0))  # It names the least party that failed.
def record_size(P): return 68 + 32 + (10 + 13) * P.N2 // 8 + 128 + 64 * P.N


def describe(P, enrolments):
    require(all(len(x) == 2592 + 1568 for x in enrolments), "V1")
    return bytes([5, P.T, P.N, P.number]) + digest_of(P) + b"".join(enrolments)


def read_description(b, seed=None):
    """(V1). It tests the own enrolment if it gets a seed."""
    r = Reader(b)
    form, T, N, number = r.take(4)
    P = row(number)
    require(form == 5 and P and P.kind == PIECES and (P.T, P.N) == (T, N) and r.take(64) == digest_of(P), "V1")
    listed = split(r.take(4160 * N), 4160)
    r.done()
    keys, eks = [x[:2592] for x in listed], [x[2592:] for x in listed]
    blame("V1", [j for j, x in enumerate(eks, 1) if not fips.kem_key_valid(x)])
    require(len(set(keys)) == len(set(eks)) == N, "V1")
    require(seed is None or any(seed) and enrolment(seed) in listed, "V1")
    return Record(P=P, keys=dict(enumerate(keys, 1)), eks=dict(enumerate(eks, 1)), head=b[:68], did=HW(b"description", [b]),
                  i=seed and listed.index(enrolment(seed)) + 1)


def read_record(g, record, view_1):
    """Adds the values of a record to those of its description."""
    r = Reader(record[68:])
    g.pk, low, g.salt, g.origin = r.take(32 + 10 * g.P.N2 // 8), r.take(13 * g.P.N2 // 8), r.take(64), r.take(64)
    g.rho, g.t1, g.t0, g.gid = g.pk[:32], unpack(g.pk[32:], 10), 4096 - unpack(low, 13), HW(b"group", [record])
    g.kid = HW(b"key-identifier", [g.did, view_1, g.rho, g.gid])
    return g


def sealed(P, j): return [(l, m) for l in P.parties if l != j for m, U in enumerate(sets(P, P.g)) if j == U[0] and l in U]
def body_size(P, r, j): return {1: 64 + 1568 * (P.N - 1), 2: 32 * len(sealed(P, j)), 3: 64 * len(held(P, j)), 4: 32, 5: 64, 7: 23 * P.N2 // 8 + 32}.get(r, 0)
def false_coins(did, first, coins): return [j for j, x in coins.items() if first[j][:64] != HW(b"coin-commitment", [did, le(j, 2), first[j][64:], x])]


def salted(g, view_1, coins):
    both = HW(b"salt", [g.did, view_1, *coins.values()], 96)
    return both[:64], bytes([1] * 32) if g.P.stored else both[64:]


def false_openings(P, did, view_4, bound, openings):
    return [j for j, x in openings.items() if bound[j] != HW(b"contribution", [did, view_4, le(j, 2), x]) or (unpack(x[:-32], 23) >= q).any()]


def recorded(g, salt, rho, openings):
    t1, t0 = fips.power2round(sum(unpack(x[:-32], 23) for x in openings.values()) % q)
    return g.head + fips.pk_encode(rho, t1) + pack(4096 - t0, 13) + salt + g.did + b"".join(HW(b"opening", [x]) for x in openings.values())


def Run(description, seed, fresh, disk, lie=lambda name, body: body):
    """One party's run. It yields each entry and is sent the entries of all, and it yields None for a reply that fails (V2). disk is a dict that holds a list of marks, and a test names a lie."""
    g = read_description(description, seed)
    require(any(fresh), "bytes")
    P, i, did, all_ = g.P, g.i, g.did, g.P.parties
    U, views, others, run, bodies = sets(P, P.g), [did], [j for j in all_ if j != i], HW(b"run", [seed, did, fresh]), []
    def Draw(name, x, size): return HW(b"draw", [run, name, le(x, 8)], size)
    def entry(view, body): return body + fips.sign(identity(seed)[1], CONTEXT, Signed(did, view, len(views), i, body), Draw(b"sig", len(views), 32))
    def seal(x, l, m): return xor(x, HW(b"seal", [k[l], le(m, 8)], 32))

    def mark(r):
        require(H(b"mark", [bodies[0][:64], le(r, 1)]) not in disk["marks"], "S8")
        disk["marks"].append(H(b"mark", [bodies[0][:64], le(r, 1)]))

    def heard(reply, body):  # (V2)
        if len(reply) != sum(body_size(P, len(views), j) + SIG for j in all_):
            return None
        r = Reader(reply)
        got = {j: (r.take(body_size(P, len(views), j)), r.take(SIG)) for j in all_}
        signed = all(fips.verify_listed(g.keys[j], CONTEXT, Signed(did, views[-1], len(views), j, x), sig) for j, (x, sig) in got.items())
        return got if got[i][0] == body and signed else None

    def exchange(body):
        body = lie(len(views), body)
        sent = entry(views[-1], body)
        bodies.append(body)
        mark(len(views))
        reply = yield sent
        while (got := heard(reply, body)) is None:
            reply = yield None  # The reply is not taken, nothing leaves, and the run waits for another one.
        views.append(HW(b"view", [views[-1], le(len(views), 1), reply]))
        return {j: x for j, (x, _) in got.items()}

    coin, seeds = Draw(b"coin", 0, 32), {m: Draw(b"seed", m, 32) for m in dealt(P, i)}
    sent = {j: fips.kem_encaps(g.eks[j], Draw(b"kem-coins", j, 32)) for j in others}
    cts = b"".join(ct for _, ct in sent.values())
    first = yield from exchange(HW(b"coin-commitment", [did, le(i, 2), cts, coin]) + cts)
    k = {}
    for j in others:
        ss = {i: sent[j][0], j: fips.kem_decaps(kem_keys(seed)[1], split(first[j][64:], 1568)[i - 1 - (j < i)])}
        k[j] = HW(b"pair", [did, views[1], le(min(i, j), 2), le(max(i, j), 2), ss[min(i, j)], ss[max(i, j)]], 32)
    deals = yield from exchange(b"".join(seal(seeds[m], l, m) for l, m in sealed(P, i)))
    seeds |= {m: seal(x, j, m) for j in others for (l, m), x in zip(sealed(P, j), split(deals[j], 32)) if l == i}
    lists = yield from exchange(b"".join(HW(b"seed-digest", [did, views[1], le(m, 8), seeds[m]]) for m in held(P, i)))
    lists = {j: dict(zip(held(P, j), split(x, 64))) for j, x in lists.items()}
    require(all(lists[j][m] == lists[i][m] for m in held(P, i) for j in U[m]), "V3")
    coins = yield from exchange(coin)
    blame("V4", false_coins(did, first, coins))
    salt, rho = salted(g, views[1], coins)
    img = image(P, rho, sum((Whole(Piece(P, seeds[m], salt, m)) for m in dealt(P, i)), np.zeros(P.N1 + P.N2, np.int64)))
    for j in others:
        mk = np.array([num(x) % q for x in split(HW(b"keygen-mask", [k[j], salt], 10 * P.N2), 10)])
        img = (img + mk if i < j else img - mk) % q
    opening = lie("opening", pack(img, 23) + Draw(b"commit-fresh", 0, 32))
    bound = yield from exchange(HW(b"contribution", [did, views[4], le(i, 2), opening]))
    yield from exchange(b"")
    openings = yield from exchange(opening)
    blame("V5", false_openings(P, did, views[4], bound, openings))
    record, own = recorded(g, salt, rho, openings), b"".join(seeds[m] for m in held(P, i))
    key = Shares(read_record(g, record, views[1]), i, own)
    require(not P.nc or KeyCheck(key), "V7")
    mac = H(b"mac", [seed, le(i, 2), did, g.gid, views[1], own])
    mark(8)
    disk["store"] = record + views[1] + xor(own, H(b"box", [seed, mac], len(own))) + mac + Drawn(seed, key)
    yield entry(g.kid, b"")


class Relay:
    """The tests of the coordinator on the entries of each round. A refusal changes nothing."""

    def __init__(self, description):
        self.g = read_description(description)
        self.views, self.bodies = [self.g.did], [None]

    def takes(self, j, entry):
        """Whether an entry has the length and the signature of party j in the open round."""
        g, r = self.g, len(self.views)
        return j in g.keys and len(entry) == body_size(g.P, r, j) + SIG and fips.verify_listed(
            g.keys[j], CONTEXT, Signed(g.did, g.kid if r == 8 else self.views[-1], r, j, entry[:-SIG]), entry[-SIG:])

    def join(self, entries):
        """The reply to one entry of each party, in their order. It names a party only for a signed coin or opening that fails."""
        g, r, views, bodies = self.g, len(self.views), self.views, self.bodies
        require(r <= 8 and len(entries) == g.P.N and all(self.takes(j, x) for j, x in enumerate(entries, 1)), "not taken")
        got, reply = {j: x[:-SIG] for j, x in enumerate(entries, 1)}, b"".join(entries)
        if r == 4:
            blame("V4 at the coordinator", false_coins(g.did, bodies[1], got))
        if r == 7:
            blame("V5 at the coordinator", false_openings(g.P, g.did, views[4], bodies[5], got))
            self.record = recorded(g, *salted(g, views[1], bodies[4]), got)
            read_record(g, self.record, views[1])
        views.append(HW(b"view", [views[-1], le(r, 1), reply]))
        bodies.append(got)
        return reply


def CheckRecord(description, record, view_1, signatures, seed=None):
    g = read_description(description, seed)
    require(len(record) == record_size(g.P) and record[:68] == g.head and len(view_1) == 64 and len(signatures) == SIG * g.P.N, "V8")
    read_record(g, record, view_1)
    require(g.origin == g.did and all(fips.verify_listed(g.keys[j], CONTEXT, Signed(g.did, g.kid, 8, j, b""), sig)
                                      for j, sig in enumerate(split(signatures, SIG), 1)), "certificate")
    return g


def Load(seed, description, store, signatures):
    g = read_description(description, seed)
    size = record_size(g.P)
    require(len(store) == size + 64 + 32 * len(held(g.P, g.i)) + 128, "V8")
    view_1, hidden, mac = store[size:size + 64], store[size + 64:-128], store[-128:-64]
    g = CheckRecord(description, store[:size], view_1, signatures, seed)
    own = xor(hidden, H(b"box", [seed, mac], len(hidden)))
    require(mac == H(b"mac", [seed, le(g.i, 2), g.did, g.gid, view_1, own]), "V9")
    key = Shares(g, g.i, own)
    require(Drawn(seed, key) == store[-64:], "V10")
    return key


def make(P, seed, log, first=lambda reply, last: [], lies={}, ahead=lambda sent: [], tests=True):
    """Key generation through an honest coordinator, and Load for all parties. A test names replies that party 2 gets before the true one,
    lies of parties, or entries that come before the true one of party 2. With no such entries it can switch the coordinator's tests off."""
    seeds, reply = {i: seed("seed", i - 1, 0, 64) for i in P.parties}, b""
    last = reply
    description, disks = describe(P, [enrolment(x) for x in seeds.values()]), {i: {"marks": []} for i in seeds}
    runs = {i: Run(description, seeds[i], seed("run", i - 1, 0, 32), disks[i], *[lies[i]] if i in lies else []) for i in seeds}
    relay, sent = Relay(description), []

    def refused(entries):
        try:
            relay.join(entries)
        except Abort as why:
            return str(why), why.party

    for r in range(8):
        log(f"Keygen {r} to", [reply] * P.N)
        require(not r or all(runs[2].send(x) is None for x in first(reply, last)), "taken")
        entries = [run.send(reply or None) for run in runs.values()]
        require(None not in entries, "V2")
        log(f"Keygen {r} from", entries)
        sent.append(entries[1])
        require(all(refused([entries[0], x, *entries[2:]]) == ("not taken", 0) for x in ahead(sent)), "taken")
        reply, last = relay.join(entries) if tests else b"".join(entries), reply
    log("Keygen 8 to", [reply] * P.N)
    if tests:
        CheckRecord(description, relay.record, relay.views[1], reply)
    return {i: Load(seeds[i], description, disks[i]["store"], reply) for i in seeds}, [x["store"] + b"".join(x["marks"]) for x in disks.values()]


def probes(description, rounds, ends):
    """How the coordinator ends on changed lists of the entries of an honest run, and CheckRecord on changed data, each beside what it must give."""
    def off(b, at): return b[:at] + bytes([b[at] ^ 1]) + b[at + 1:]
    relay, out = Relay(description), []
    for x in rounds:
        changed = [x[:-1], x + x[:1], x[::-1], *[[*x[:j], off(x[j], len(x[j]) - 1), *x[j + 1:]] for j in range(len(x))]]
        out += [(ends(lambda: relay.join(y)), "not taken") for y in changed] + [(relay.takes(j, x[0]), j == 1) for j in (0, 1, len(x) + 1)]
        reply = relay.join(x)
    record, view = relay.record, relay.views[1]
    out += [(ends(lambda: CheckRecord(description, *y) and None), test) for test, y in (
        (None, (record, view, reply)), ("V8", (off(record, 0), view, reply)), ("V8", (record[:-1], view, reply)), ("V8", (record, view[1:], reply)),
        ("V8", (record, view, reply[:-SIG])), ("certificate", (off(record, 68), view, reply)), ("certificate", (record, off(view, 0), reply)),
        ("certificate", (record, view, off(reply, len(reply) - 1))))]
    at = 68 + 4160 * 2 + 2592  # The encapsulation key of party 3.
    return out + [(ends(lambda: Relay(description[:at] + bytes([255, 255]) + description[at + 2:]) and None), "V1, party 3")]


def lines(P, digest, words, text):
    """The weight of a piece in the rest of party 1, summed over the groups inside its holder set, and one piece."""
    def weight(u, U=range(1, P.g + 1)):  # The first u members of U sign.
        inside = ((1, *x) for k in P.sizes for x in combinations(U[1:], k - 1))
        return P.den // u - P.odd * sum(P.sizes[len(G)][meet(G, U[:u])] for G in inside)
    yield "weights", text(weight(u) for u in range(1, min(P.T, P.g) + 1))
    yield "piece", digest(words(Piece(P, bytes([3] * 32), bytes([4] * 64), 5)))


def shares(salt=bytes([4] * 64)):
    """The values of vectors/shares.txt. The place of the party itself among the pair keys, which no step reads, is filled alike."""
    for number, i, S in (5, 4, (2, 4, 5, 6, 7, 9, 10)), (203, 2, (2, 4, 5)), (204, 5, (1, 2, 5)):
        P, gid = row(number), bytes([3] * 64)
        key = Shares(Record(P=P, gid=gid, salt=salt), i, b"".join(H(b"test", [le(m, 8)], 32) for m in held(P, i)))
        X, Z = Formed(key, S)
        yield f"row {number} own", key.kappa
        yield f"row {number} pairs", b"".join(key.pair(l) or H(b"pair", [gid, le(i, 2), le(i, 2), key.Common([i])], 32) for l in P.parties)
        yield f"row {number} group keys", b"".join(HW(b"group-key", [code(P, G), key.Common(G)], 32) for G in key.noise)
        yield from ((f"row {number} drawn", Drawn(bytes([5] * 64), key)), (f"row {number} rest", X.astype("<i8").tobytes()), (f"row {number} answer", pack(Z, 32)))
        if P.nc:
            xt = (np.array([Rest(key, S) for S in sets(P, P.T) if i in S]) + P.den // 2) // P.den
            yield f"row {number} hits", pack(Hits(copy(P).set(lv=2 * P.lv // 3), key.kappa, H(b"check", [gid, le(i, 2)]), xt, range(70)).ravel(), 32)
    yield from streamed(row(12), 7, tuple(l for l in range(1, 20) if 0x6f5ea >> l - 1 & 1), salt)


def streamed(P, i, S, salt):
    """The same at 13 of 19, where each vector is drawn once and dropped. A piece takes the weights of all groups inside its holder set."""
    gid, seeds = bytes([3] * 64), {U: (m, H(b"test", [le(m, 8)], 32)) for m, U in enumerate(sets(P, P.g)) if i in U}
    def Common(G): return b"".join(seeds[tuple(sorted({*G, *x}))][1] for x in combinations([l for l in P.parties if l not in G], P.g - len({*G})))
    keys = {G: (m, HW(b"group-key", [code(P, G), Common(G)], 32)) for m, G in enumerate(groups(P)) if i in G}
    yield "row 12 own", H(b"own", [gid, le(i, 2), Common([i])], 32)
    yield "row 12 pairs", b"".join(H(b"pair", [gid, le(min(i, l), 2), le(max(i, l), 2), Common([i, l])], 32) for l in P.parties)
    yield "row 12 group keys", b"".join(key for _, key in keys.values())
    X, Z, drawn, weight = 0, 0, [], {}
    for U, (m, seed) in seeds.items():
        if (u := meet(U, S)) not in weight:
            weight[u] = P.den // u - P.odd * sum(P.sizes[k][meet(G, S)] for k in P.sizes for G in combinations(U, k) if i in G)
        x = Piece(P, seed, salt, m)
        X, Z = X + weight[u] * x, Z + (min(set(U) & set(S)) == i) * Whole(x[:P.N1])
        drawn.append(H(b"vector", [pack(x, 32)], 32))
    for G, (m, key) in keys.items():
        x = Vector(P, P.sizes[len(G)][0], b"noise", [key, salt, le(m, 8)])
        X = X - P.odd * P.sizes[len(G)][meet(G, S)] * x
        drawn.append(H(b"vector", [pack(x, 32)], 32))
    require(InRange(P, X), "E2")
    yield "row 12 drawn", H(b"drawn", [bytes([5] * 64), le(i, 2), gid, b"".join(drawn)])
    yield from (("row 12 rest", X.astype("<i8").tobytes()), ("row 12 answer", pack(Z, 32)))
