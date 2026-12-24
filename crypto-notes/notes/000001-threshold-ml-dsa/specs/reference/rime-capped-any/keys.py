"""Rime under two counts for any signer set: sections 2 and 4 to 6 of specs/rime-capped-any.md, by their letters.
It branches on secrets, takes no care for time and erases nothing. The reference for a fixed set gives the first file's functions."""
import sys
from copy import copy
from itertools import combinations
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[1] / "rime-capped"))
import capped
from capped import *
from core import Abort, Reader, big, dot, sample_from, xor
from rows import row


# 2. Conventions

def H(tag, parts, size=64): return cSHAKE256.new(b"".join(le(len(x), 8) + x for x in parts), b"rime-capped-any/" + tag).read(size)
def HW(tag, parts, size=64): return cSHAKE256.new(b"".join(parts), b"rime-wider/" + tag).read(size)
def code(S): return le(sum(1 << i - 1 for i in S), 8)


capped.H = H  # The functions of the first file read this H, so it is set before its second module is loaded.
import party as fixed


def Sample(V1, V2, tag, parts):
    """Sample(V1 / 2^8, V2 / 2^8) on the stream HW(tag, parts)."""
    x = sample_from(Record(n1=N1, n2=N2), HW(tag, parts, 320 * 136), (V1, 2**8), (V2, 2**8))
    require(x is not None, "a draw failed")
    return x


# 4. Pieces, rests and keys. A set is a rising tuple.

def sets(P, size): return list(combinations(range(1, P.N + 1), size))
def groups(P): return [G for k in sorted(P.sizes) for G in sets(P, k)]
def held(P, i): return [m for m, U in enumerate(sets(P, P.g)) if i in U]
def dealt(P, i): return [m for m, U in enumerate(sets(P, P.g)) if i == U[0]]
def meet(A, B): return len(set(A) & set(B))
def Whole(p): return p + 512 >> 10


def Piece(P, seed, salt, m):
    if P.gam:
        return Sample(P.gam * P.X1, P.gam * P.X2, b"piece", [seed, salt, le(m, 8)])
    return 2**10 * (4 - Digits(HW(b"piece", [seed, salt, le(m, 8)], room(9, N1 + N2)), 9, N1 + N2))


def Shares(g, i, seeds):
    """Line 3 of Load: pieces, estimates and keys of party i, from the joined seeds of the pieces that it holds."""
    P, seeds = g.P, dict(zip(held(g.P, i), split(seeds, 32)))
    U = sets(P, P.g)
    def Common(G): return b"".join(seed for m, seed in seeds.items() if set(G) <= set(U[m]))
    def Noise(G, m): return Sample(P.sizes[len(G)][0] * P.X1, P.sizes[len(G)][0] * P.X2, b"noise",
                                   [HW(b"group-key", [code(G), Common(G)], 32), g.salt, le(m, 8)])
    p = {U[m]: Piece(P, seed, g.salt, m) for m, seed in seeds.items()}
    noise = {G: Noise(G, m) for m, G in enumerate(groups(P)) if i in G}
    est = {G: x + sum(p[V] for V in p if set(G) <= set(V)) for G, x in noise.items()}
    pair = {l: H(b"pair", [g.gid, le(min(i, l), 2), le(max(i, l), 2), Common([i, l])], 32) for l in range(1, P.N + 1) if l != i}
    return Record(g=g, i=i, p=p, noise=noise, est=est, pair=pair, kappa=H(b"own", [g.gid, le(i, 2), Common([i])], 32))


def Drawn(seed, key): return H(b"drawn", [seed, le(key.i, 2), key.g.gid, b"".join(pack(x, 32) for x in [*key.p.values(), *key.noise.values()])])


def mark(disk, pledge, r):
    require(H(b"mark", [pledge, le(r, 1)]) not in disk["marks"], "S8")
    disk["marks"].append(H(b"mark", [pledge, le(r, 1)]))


def Rest(key, S):
    P = key.g.P
    return (sum(P.den // meet(U, S) * p for U, p in key.p.items())
            - P.odd * sum(P.sizes[len(G)][meet(G, S)] * est for G, est in key.est.items()))


def Answer(key, S): return sum((Whole(p[:N1]) for U, p in key.p.items() if min(set(U) & set(S)) == key.i), np.zeros(N1, np.int64))


# 5. The test and the key check

def changed(x, /, **values):
    x = copy(x)
    x.__dict__.update(values)
    return x


def widths(P): return changed(P, X1=P.R1, X2=P.R2)  # The row as Admit reads it.


def exponent(P, I, W, y, n):
    """e', in integers of any size. Energy is the first file's E."""
    W = big(W)
    return 2**21 * P.den * (P.f1 * P.b1 * dot(y, W[:N1]) + P.f2 * weighted(P, I, big(n), W[N1:])) + E(P, I, W) + 2**65 * P.lm * P.den**2


def rounded(P, xh): return (xh + P.den // 2) // P.den


def Good(P, xh):
    """Line 2 of KeyCheck, for one rest."""
    xt = rounded(P, xh)
    return (all(-2**nb <= part.min() and part.max() < 2**nb for part, nb in ((xt[:N1], P.nb1), (xt[N1:], P.nb2)))
            and P.a1 * (P.R2 - 1) * dot(xh[:N1], xh[:N1]) + P.a2 * (P.R1 - 1) * dot(xh[N1:], xh[N1:]) <= P.nr * (P.R1 - 1) * (P.R2 - 1) * P.den**2)


def Hits(key, xt, samples, first=0):
    """Lines 3 to 6 of KeyCheck, for all rounded rests at once, from sample first on. The bounds of line 2 keep each sum of squares below 2^63."""
    P = key.g.P
    label, hits = H(b"check", [key.g.gid, le(key.i, 2)]), np.zeros((len(xt), len(P.counts)), np.int64)
    levels = big([2**56 * (P.lv + z * P.dl) for z in range(len(P.counts))])
    for s in range(first, first + samples):
        try:
            I, c = fixed.Pair(P, b"".join(F(key.kappa, CHECK, 3 * s + x, label) for x in range(3)))
        except StopIteration:
            hits += 1
            continue
        if passes(c):
            W = times(c, xt).reshape(xt.shape)**2
            W1, W2, WI = (big(part.sum(1)) for part in (W[:, :N1], W[:, N1:], W[:, N1:][:, I]))
            hits += (P.f1**2 * P.b1 * W1 + P.f2**2 * (P.bA * W2 + (P.bB - P.bA) * WI))[:, None] > levels
    return hits


def KeyCheck(key):
    P = key.g.P
    xh = np.array([Rest(key, S) for S in sets(P, P.T) if key.i in S])
    return all(Good(P, x) for x in xh) and bool((Hits(key, rounded(P, xh), P.nc) <= P.counts).all())


# 6. Key generation and Load

SIG, CONTEXT = 4627, b"rime-wider/keygen"


def identity(seed): return fips.keygen(87, HW(b"sub-seed", [seed, b"identity"], 32))
def kem_keys(seed): return fips.kem_keygen(*split(HW(b"sub-seed-64", [seed, b"kem"]), 32))
def enrolment(seed): return identity(seed)[0] + kem_keys(seed)[0]
def row_digest(P): return H(b"row", [b"".join(le(v % 2**64, 8) for v in P.entries())])
def Signed(did, view, r, j, body): return HW(b"entry", [did, view, le(r, 1), le(j, 2), body])
def record_size(P): return 5 + 64 + 1952 + 2496 + 64 + 64 + 64 * P.N


def describe(P, enrolments, dates=()):
    require(len(enrolments) == P.N and all(len(x) == 2592 + 1568 for x in enrolments), "V1")
    return bytes([4, P.T, P.N, P.number, bool(dates)]) + row_digest(P) + b"".join(le(x, 8) for x in dates) + b"".join(enrolments)


def read_description(b, seed=None, clock=None):
    """(V1). It tests the own enrolment if it gets a seed, and the clock if it gets one."""
    r = Reader(b)
    form, T, N, number, way = r.take(5)
    P = row(number)
    require(form == 4 and P and (P.T, P.N) == (T, N) and way < 2 and r.take(64) == row_digest(P), "V1")
    start, end = (r.number(8), r.number(8)) if way else (0, 1)
    require(start < end <= start + 2**32 and (clock is None or not way or start <= clock <= end), "V1")
    listed = split(r.take(4160 * N), 4160)
    r.done()
    keys, eks = [x[:2592] for x in listed], [x[2592:] for x in listed]
    require(len(set(keys)) == len(set(eks)) == N and all(map(fips.kem_key_valid, eks)), "V1")
    require(seed is None or enrolment(seed) in listed, "V1")
    return Record(P=P, way=way, start=start, end=end, keys=dict(enumerate(keys, 1)), eks=dict(enumerate(eks, 1)),
                  head=b[:69], did=HW(b"description", [b]), i=seed and listed.index(enrolment(seed)) + 1)


def read_record(g, record, view_1):
    """Adds the values of a record to those of its description."""
    r = Reader(record[69:])
    g.pk, _, g.salt, g.origin = r.take(1952), r.take(2496), r.take(64), r.take(64)
    g.rho, g.t1, g.gid = g.pk[:32], unpack(g.pk[32:], 10), HW(b"group", [record])
    g.kid = HW(b"key-identifier", [g.did, view_1, g.rho, g.gid])
    return g


def sealed(P, j): return [(l, m) for l in range(1, P.N + 1) if l != j for m in dealt(P, j) if l in sets(P, P.g)[m]]
def body_size(P, r, j): return {1: 64 + 1568 * (P.N - 1), 2: 32 * len(sealed(P, j)), 3: 64 * len(held(P, j)), 4: 32, 5: 64, 7: 4416 + 32}.get(r, 0)


def false_coins(did, first, coins):
    """The parties whose coins fail (V4)."""
    return [j for j, x in coins.items() if first[j][:64] != HW(b"coin-commitment", [did, le(j, 2), first[j][64:], x])]


def false_openings(did, view_4, bound, openings):
    """The parties whose openings fail (V5)."""
    return [j for j, x in openings.items() if bound[j] != HW(b"contribution", [did, view_4, le(j, 2), x]) or (unpack(x[:4416], 23) >= q).any()]


def blame(test, failed): require(not failed, test, min(failed, default=0))  # It names the least party that failed.


def salted(did, view_1, coins):
    both = HW(b"salt", [did, view_1, *coins.values()], 96)
    return both[:64], both[64:]


def recorded(g, salt, rho, openings):
    """Steps 21 and 22, up to the record."""
    t1, t0 = fips.power2round(sum(unpack(x[:4416], 23) for x in openings.values()) % q)
    return g.head + fips.pk_encode(rho, t1) + pack(4096 - t0, 13) + salt + g.did + b"".join(HW(b"opening", [x]) for x in openings.values())


def honest(name, i, value): return value  # A test puts another function in its place, which changes a value that party i sends or gets.


def Run(description, seed, fresh, clock, disk, change=honest):
    """One party's run. It yields each entry and is sent the entries of all. On a reply that fails (V2) it yields the Abort and waits for
    another reply. disk is a dict that holds a list of marks."""
    g = read_description(description, seed, clock)
    require(fresh != bytes(32), "fresh")
    P, i, did, all_ = g.P, g.i, g.did, range(1, g.P.N + 1)
    U, views, others, run = sets(P, P.g), [did], [j for j in all_ if j != i], HW(b"run", [seed, did, fresh])
    def Draw(name, x, size): return HW(b"draw", [run, name, le(x, 8)], size)
    def entry(view, body): return body + fips.sign(identity(seed)[1], CONTEXT, Signed(did, view, len(views), i, body), Draw(b"sig", len(views), 32))
    def seal(x, l, m): return xor(x, HW(b"seal", [k[l], le(m, 8)], 32))

    bodies = []

    def heard(reply, body):
        r = Reader(reply)
        got = {j: (r.take(body_size(P, len(views), j)), r.take(SIG)) for j in all_}
        r.done()
        require(got[i][0] == body and all(fips.verify_listed(g.keys[j], CONTEXT, Signed(did, views[-1], len(views), j, x), sig)
                                          for j, (x, sig) in got.items()), "V2")
        return got

    def exchange(body):
        body = change(f"entry {len(views)}", i, body)
        sent = entry(views[-1], body)
        bodies.append(body)
        mark(disk, bodies[0][:64], len(views))
        reply = yield sent
        while True:
            try:
                got = heard(reply, body)
                break
            except Abort as why:
                reply = yield why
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
    salt, rho = salted(did, views[1], coins)
    img = image(rho, sum((Whole(Piece(P, seeds[m], salt, m)) for m in dealt(P, i)), np.zeros(N1 + N2, np.int64)))
    for j in others:
        mk = np.array([num(x) % q for x in split(HW(b"keygen-mask", [k[j], salt], 15360), 10)])
        img = (img + mk if i < j else img - mk) % q
    opening = change("opening", i, pack(img, 23) + Draw(b"commit-fresh", 0, 32))
    bound = yield from exchange(HW(b"contribution", [did, views[4], le(i, 2), opening]))
    yield from exchange(b"")
    openings = yield from exchange(opening)

    blame("V5", false_openings(did, views[4], bound, openings))
    record, own = recorded(g, salt, rho, openings), b"".join(seeds[m] for m in held(P, i))
    key = Shares(read_record(g, record, views[1]), i, own)
    require(KeyCheck(change("key", i, key)), "V7")
    mac = H(b"mac", [seed, le(i, 2), did, g.gid, views[1], own])
    mark(disk, bodies[0][:64], 8)
    disk.update(description=description, store=record + views[1] + xor(own, H(b"box", [seed, mac], len(own))) + mac + Drawn(seed, key))
    if not g.way:
        disk.update(head=fixed.Counts(g, i).head(), matrices=b"")
    yield entry(g.kid, b"")


class Relay:
    """The tests of the coordinator on the entries of each round. A refusal changes nothing."""

    def __init__(self, description):
        self.g = read_description(description)
        self.views, self.bodies = [self.g.did], [None]

    def takes(self, j, entry):
        """Whether an entry has the length and the signature of party j in the open round."""
        g, r = self.g, len(self.views)
        return len(entry) == body_size(g.P, r, j) + SIG and fips.verify_listed(
            g.keys[j], CONTEXT, Signed(g.did, g.kid if r == 8 else self.views[-1], r, j, entry[:-SIG]), entry[-SIG:])

    def join(self, entries):
        """The reply to one entry of each party, in their order. It names a party only for a signed coin or opening that fails."""
        g, r, views, bodies = self.g, len(self.views), self.views, self.bodies
        require(r <= 8 and list(entries) == list(g.keys) and all(self.takes(j, x) for j, x in entries.items()), "not taken")
        got, reply = {j: x[:-SIG] for j, x in entries.items()}, b"".join(entries.values())
        if r == 4:
            blame("V4 at the coordinator", false_coins(g.did, bodies[1], got))
        if r == 7:
            blame("V5 at the coordinator", false_openings(g.did, views[4], bodies[5], got))
            read_record(g, recorded(g, *salted(g.did, views[1], bodies[4]), got), views[1])
        views.append(HW(b"view", [views[-1], le(r, 1), reply]))
        bodies.append(got)
        return reply


def KeyGen(description, runs, log=lambda name, value: None, change=honest):
    """An honest coordinator between the runs of all parties. It returns the N signatures of round 8."""
    relay, sent = Relay(description), {i: [] for i in runs}

    def refused(entries):
        try:
            relay.join(entries)
        except Abort:
            return True

    def join(r, entries):
        for i, entry in entries.items():
            sent[i].append(entry)
            for other in change(f"ahead of entry {r}", i, []):  # A test makes each from the entries of party i so far.
                require(refused(entries | {i: other(sent[i])}), "taken")
        entries = {i: change(f"entry {r} on its way", i, x) for i, x in entries.items() if change(f"entry {r} comes", i, True)}
        if all(change("tests of the coordinator", i, True) for i in runs):  # A test switches them off, to reach those of the parties.
            return relay.join(entries)  # At a refusal no other entry comes.
        return b"".join(entries.values())

    def hand(r, i):
        for other in change(f"ahead of reply {r}", i, []):  # A test makes each from the replies so far.
            require(isinstance(runs[i].send(other(replies)), Abort), "taken")
        out = runs[i].send(change(f"reply {r}", i, replies[r]) or None)
        if isinstance(out, Abort):
            raise out  # The run waits, and no other reply comes.
        return out

    replies = [b""]
    for r in range(9):
        for i in runs:
            log(f"Keygen {r} to {i}", replies[r])
        if r < 8:
            entries = {i: hand(r, i) for i in runs}
            for i in runs:
                log(f"Keygen {r} from {i}", entries[i])
            replies.append(join(r + 1, entries))
    return replies[8]


def CheckRecord(description, record, view_1, signatures):
    g = read_description(description)
    require(len(record) == record_size(g.P) and record[:69] == g.head and len(view_1) == 64 and len(signatures) == SIG * g.P.N, "record")
    read_record(g, record, view_1)
    require(g.origin == g.did and all(fips.verify_listed(g.keys[j], CONTEXT, Signed(g.did, g.kid, 8, j, b""), sig)
                                      for j, sig in enumerate(split(signatures, SIG), 1)), "certificate")
    return g


def Load(seed, description, store, signatures):
    d = read_description(description, seed)
    size = record_size(d.P)
    require(len(store) == size + 64 + 32 * len(held(d.P, d.i)) + 128, "V8")
    view_1, hidden, mac = store[size:size + 64], store[size + 64:-128], store[-128:-64]
    g, own = CheckRecord(description, store[:size], view_1, signatures), xor(hidden, H(b"box", [seed, mac], len(hidden)))
    require(mac == H(b"mac", [seed, le(d.i, 2), g.did, g.gid, view_1, own]), "V9")
    key = Shares(g, d.i, own)
    require(Drawn(seed, key) == store[-64:], "V10")
    return key
