"""Rime with earned responses: keys on small groups, from a dealer or from five rounds (section 7 of specs/rime-earned.md).
Windows, H_x, Root, Copy, Part, Sum and Drawn come from the second program of Glaze's keys on groups."""
from math import comb, gcd, lcm

from earned import *

sys.path.append(str(Path(__file__).resolve().parents[3] / "specs" / "reference"))
import glaze_groups as K
from glaze_groups import exact, lagrange, name

SIG, RUNS, DEAL, LINK = 4627, 1, 2, b"rime-earned/deal"


def Hk(label, *parts, size=64): return cSHAKE256.new(b"".join(parts), b"glaze/key-" + label).read(size)
def Hx(label, *parts, size=64): return K.H(label, *parts).read(size)


class Class(K.Class):
    """K2 for one row of this file."""

    def __init__(c, P):
        c.P, c.T, c.N, c.h, c.m, c.D, c.g0 = P, P.T, P.N, P.h, P.g, P.den, min(P.h, 3)
        (alpha, *gamma), m = K.CLASSES[c.T, c.N, c.h], c.m
        kappa = {z: 1 if z <= c.h else c.h // gcd(z, c.h) for z in range(1, m + 1)}
        c.kb, c.steps, c.W = lcm(*kappa.values()), {z: [-(-1024 * a * w * w // 10**6) for w in (P.X1, P.X2)] for z, a in enumerate(alpha, 1)}, {}
        for size, g in zip((c.T, c.N), gamma):
            W = c.W[size] = {z: [0, 0, 0, 0] for z in range(1, m + 1)}
            W[2][2], W[3][2], W[3][3] = (x * c.D * c.kb for x in g)
            left = {t: exact(2**24 * c.D * c.kb, t) - sum(W[z][j] * comb(t - 1, j - 1) * comb(m - t, z - j) for z in range(2, c.g0 + 1) for j in range(2, z + 1))
                    for t in range(size - c.T + 1, m + 1)}
            for z in range(1, c.N - size + 2):
                W[z][1] = exact(left[m - z + 1], kappa[z])
                for t in left:
                    left[t] -= W[z][1] * kappa[z] * comb(m - t, z - 1)
            assert not any(left.values())
        numbers = [c.h, PP] + [x for z in range(1, m + 1) for x in c.steps[z] + c.W[c.T][z][1:] + c.W[c.N][z][1:]]
        c.cd, c.seeds = Hx("class", P.record(), b"", b"".join(le(x, 8) for x in numbers)), comb(c.N - 1, c.h - 1)


def identity(seed): return require(any(seed), "a seed of zeros") or fips.keygen(87, cSHAKE256.new(seed, b"glaze/enrol-identity").read(32))
def kem_keys(seed): return fips.kem_keygen(*split(cSHAKE256.new(seed, b"glaze/enrol-kem").read(64), 32))
def enrolment(seed): return identity(seed)[0] + kem_keys(seed)[0]
def Keyed(host_key, kind, x): return x + H(b"sealed", [host_key, le(kind, 1), x], 32)


def describe(P, use, serial, dealer, enrolments):
    require(all(len(x) == 4160 for x in enrolments) and len(dealer) == 2592 * (use == DEAL), "a key of another length")
    return bytes([5, use, P.number, P.T, P.N]) + le(serial, 8) + Class(P).cd + dealer + b"".join(enrolments)


def read_description(b, use, seed=None):
    """(G0), the use, and the place of the own keys if it gets a seed."""
    r = Reader(b)
    version, byte, number, T, N = r.take(5)
    P = row(number)
    require(version == 5 and byte == use and P and P.kind == GROUPS and (P.T, P.N) == (T, N), "G0")
    c, _, cd = Class(P), r.take(8), r.take(64)
    dealer, listed = r.take(2592 * (use == DEAL)), split(r.take(4160 * N), 4160)
    r.done()
    keys, eks = [x[:2592] for x in listed], [x[2592:] for x in listed]
    require(cd == c.cd and len({dealer, *keys}) == N + 1 and len(set(eks)) == N and all(map(fips.kem_key_valid, eks)), "G0")
    require(seed is None or any(seed) and enrolment(seed) in listed, "G1")
    return Record(P=P, c=c, use=use, dealer=dealer, keys=keys, eks=eks, did=Hk(b"description", b), i=seed and listed.index(enrolment(seed)))


def make_record(d, sid, salt, rho, t):
    t1, t0 = fips.power2round(t)
    return bytes([1, d.P.number, 0, 0, 0, 0]) + d.c.cd + d.did + sid + salt + rho + pack(2**13 * t1 + 4096 - t0, 23)


def read_record(d, record):
    """The tests of a reader."""
    require(len(record) == 6182 and record[:134] == bytes([1, d.P.number, 0, 0, 0, 0]) + d.c.cd + d.did, "record")
    x = unpack(record[294:], 23)
    g = Record(**d.__dict__, sid=record[134:198], salt=record[198:262], rho=record[262:294], t1=x >> 13, t0=4096 - x % 8192)
    t = 2**13 * g.t1 + g.t0
    require(0 <= t.min() and t.max() < q and all(len(set(p)) >= 128 for p in split(g.t1.tolist(), 256)), "record")
    g.name, g.pk = Hx("id" if d.use == DEAL else "run-id", record), fips.pk_encode(g.rho, g.t1)
    return g


def store_size(c): return 32 * (c.N + c.seeds) + 4480 + 112
def tag(g, i, body): return Hx("store", g.name, le(i, 2), body, size=32)


def make_store(g, i, pairs, p, share):
    body = b"".join(pairs) + p.own + b"".join(p.seeds.values()) + pack(share, 20) + p.drawn()
    return body + tag(g, i, body) + g.name[:14] + le(i, 2)


def read_store(g, i, store):
    """The tests of a store."""
    c = g.c
    require(i < c.N and len(store) == store_size(c) and store[-16:] == g.name[:14] + le(i, 2) and store[-48:-16] == tag(g, i, store[:-48]), "store")
    keys, share = split(store[:32 * (c.N + c.seeds)], 32), unpack(store[-4592:-112], 20)
    require(share.max() < PP and share.reshape(-1, 256).any(1).all() and len({bytes(32), *keys[:c.N - 1]}) == c.N, "store")
    return dict(zip((l for l in range(c.N) if l != i), keys)), K.Party(c, i, g.sid, g.salt, keys[c.N - 1], keys[c.N:]), share


def Rest(p, S): return (sum(w * p.copy(Z, W) for w, Z, W in p.terms(S) if w) + 2**18 * p.c.kb) // (2**19 * p.c.kb)


def load_store(g, gid, i, store):
    pairs, p, share = read_store(g, i, store)
    require(p.drawn() == store[-112:-48], "Drawn")
    g.gid = gid

    def form(S):
        X = Rest(p, S)
        require(InRange(g.P, X), "E2")
        return X, K.centred(lagrange(i, S) * share)

    return Record(g=g, i=i, kappa=H(b"own", [gid, le(i, 2), b"".join(pairs.values())], 32), form=form,
                  pair=lambda l: H(b"pair", [gid, le(min(i, l), 2), le(max(i, l), 2), pairs[l]], 32))


# The deal

def Ask(seed, description, fresh):
    d = read_description(description, DEAL, seed)
    require(any(fresh) and fresh != seed, "bytes")
    b = H(b"link", [d.did, le(d.i, 2), seed, fresh], 96)
    ek, dk = fips.kem_keygen(b[:32], b[32:64])
    return (ek, dk), ek + fips.sign(identity(seed)[1], LINK, H(b"ask", [d.did, le(d.i, 2), ek]), b[64:])


def Deal(seed, description, fresh, asks):
    d = read_description(description, DEAL)
    P, c = d.P, d.c
    require(any(seed) and d.dealer == identity(seed)[0] and any(fresh) and fresh != seed and len(asks) == c.N, "deal")
    for i, x in enumerate(asks):
        require(len(x) == 1568 + SIG and fips.kem_key_valid(x[:1568]) and fips.verify_listed(d.keys[i], LINK, H(b"ask", [d.did, le(i, 2), x[:1568]]), x[1568:]), "ask")
    key = Hx("deal", d.did, c.cd, H(b"deal-bytes", [d.did, seed, fresh]))
    def Draw(a, G, n): return Hx("deal-draw", key, le(a, 1), le(K.mask(G), 4), size=n)
    sid, salt, rho = split(Draw(0, (), 160), 64)
    rho, parties = bytes([1] * 32) if P.stored else rho, [K.Party(c, i, sid, salt, Draw(1, (i,), 32), [Draw(1, G, 32) for G in c.held((i,))]) for i in range(c.N)]
    s, stream = sum(p.part(Draw(3, (p.i,), 64)) for p in parties), K.H("deal-shares", key)
    f, shares = [np.array([stream.below(PP) for _ in range(P.N1)]) for _ in range(c.T - 1)] + [s[:P.N1] % PP], []
    for i in range(c.N):
        shares.append(0)
        for a in f:
            shares[i] = (shares[i] * (i + 1) + a) % PP
    def through(n, x): return sum(lagrange(i, range(n), x) * shares[i] for i in range(n)) % PP
    require(all((through(c.T, x) == y).all() for x, y in [(0, f[-1]), *((i + 1, shares[i]) for i in range(c.T, c.N))])
            and (through(c.T - 1, 0) != f[-1]).reshape(-1, 256).any(1).all() and np.array(shares).reshape(-1, 256).any(1).all(), "shares")
    record = make_record(d, sid, salt, rho, image(P, rho, s))
    g, parcels = read_record(d, record), []
    for i, p in enumerate(parties):
        store = make_store(g, i, [Draw(2, (i, j), 32) for j in range(c.N) if j != i], p, shares[i])
        ss, ct = fips.kem_encaps(asks[i][:1568], Draw(4, (i,), 32))
        y = ct + record + xor(store, H(b"parcel-pad", [d.did, le(i, 2), ct, ss], len(store)))
        parcels.append(y + fips.sign(identity(seed)[1], LINK, H(b"parcel", [d.did, le(i, 2), asks[i][:1568], y]), Draw(5, (i,), 32)))
    return g.name, parcels


def Take(seed, description, link, parcel, host_key):
    d = read_description(description, DEAL, seed)
    y, size = parcel[:-SIG], store_size(d.c)
    require(len(y) == 1568 + 6182 + size and fips.verify_listed(d.dealer, LINK, H(b"parcel", [d.did, le(d.i, 2), link[0], y]), parcel[-SIG:]), "parcel")
    store = xor(y[-size:], H(b"parcel-pad", [d.did, le(d.i, 2), y[:1568], fips.kem_decaps(link[1], y[:1568])], size))
    require(read_store(read_record(d, y[1568:-size]), d.i, store)[1].drawn() == store[-112:-48], "Drawn")
    return Keyed(host_key, DEAL, y[1568:-size] + store)


def LoadDeal(description, kid, i, string, host_key):
    d = read_description(description, DEAL)
    require(len(string) == 6182 + store_size(d.c) + 32 and any(host_key) and string == Keyed(host_key, DEAL, string[:-32]), "string")
    g = read_record(d, string[:6182])
    require(g.name == kid, "kid")
    return load_store(g, kid, i, string[6182:-32])


def make_by_deal(P, seed, log):
    seeds, dealer = [seed("seed", i, 0, 64) for i in P.parties], seed("dealer", 0, 0, 64)
    description = describe(P, DEAL, 1, identity(dealer)[0], [enrolment(x) for x in seeds])
    links, asks = zip(*(Ask(seeds[i], description, seed("link", i, 0, 64)) for i in P.parties))
    log("Keygen 0 to", [b""] * P.N)
    log("Keygen 0 from", asks)
    kid, parcels = Deal(dealer, description, seed("deal", 0, 0, 64), asks)
    log("Keygen 1 to", parcels)
    strings = [Take(seeds[i], description, links[i], parcels[i], seed("guard", i, 0, 32)) for i in P.parties]
    return {i: LoadDeal(description, kid, i, strings[i], seed("guard", i, 0, 32)) for i in P.parties}, strings


# The five rounds

def below(stream, n, bits, bound):
    """n values below the bound, from the low bits of 3 bytes a try."""
    out = []
    while len(out) < n:
        x = unpack(stream.read(3 * (n - len(out))), 24) % 2**bits
        out += x[x < bound].tolist()
    return np.array(out)


def Run(seed, description, count, fresh, host_key, disk):
    """One party's run. It yields the value for all with a part for each other party, and is sent all values with the parts for it."""
    d = read_description(description, RUNS, seed)
    require(1 <= count <= 2**20 and any(fresh) and fresh != seed, "G1")
    P, c, i, did = d.P, d.c, d.i, d.did
    all_, n2, run = range(c.N), lambda x: le(x, 2), Hk(b"run", seed, did, le(i, 2), le(count, 4), fresh)
    others, holders = [j for j in all_ if j != i], list(combinations(all_, c.h))
    dealer = {U: U[x % c.h] for x, U in enumerate(holders)}
    def Draw(kind, x, size): return Hk(b"draw", run, le(kind, 1), le(x, 4), size=size)
    def dealt(j, l): return [U for U in holders if dealer[U] == j and l in U]
    def stream(label, *parts): return cSHAKE256.new(b"".join(parts), b"glaze/key-" + label)

    def whole(values, size, got, senders): require(len(values) == c.N and all(len(x) == size for x in values) and set(got) == set(senders), "length")

    coin, seeds, own = Draw(0, 0, 64), {U: Draw(1, x, 32) for x, U in enumerate(c.held((i,))) if dealer[U] == i}, Draw(6, 0, 32)
    cm, sent, parts = Hk(b"coin", did, n2(i), coin), {j: fips.kem_encaps(d.eks[j], Draw(2, j, 32)) for j in others}, {}
    for j, (ss, ct) in sent.items():
        y, box = [did, n2(i), n2(j), cm, ct, ss], b"".join(seeds[U] for U in dealt(i, j))
        box = xor(box, Hk(b"pad", *y, size=len(box)))
        parts[j] = ct + box + Hk(b"tag", *y, box, size=32)
    cms, got = yield cm, parts

    whole(cms, 64, got, others)
    require(cms[i] == cm, "G2")
    heard = {}
    for j, x in got.items():
        require(len(x) == 1600 + 32 * len(dealt(j, i)), "G2")
        ct, box = x[:1568], x[1568:-32]
        heard[j] = ct + fips.kem_decaps(kem_keys(seed)[1], ct)
        require(x[-32:] == Hk(b"tag", did, n2(j), n2(i), cms[j], heard[j], box, size=32), "G2")
        seeds |= zip(dealt(j, i), split(xor(box, Hk(b"pad", did, n2(j), n2(i), cms[j], heard[j], size=len(box))), 32))
    sid = Hk(b"view", did, *cms)
    p = K.Party(c, i, sid, None, own, [seeds[U] for U in c.held((i,))])
    root = {j: p.root(tuple(sorted((i, j)))) for j in others}
    coins, got = yield coin, {j: Hk(b"same", sid, n2(i), n2(j), heard[j], root[j], size=32) for j in others}

    whole(coins, 64, got, others)
    require(all(cms[l] == Hk(b"coin", did, n2(l), coins[l]) for l in all_), "G3")
    require(all(got[j] == Hk(b"same", sid, n2(j), n2(i), sent[j][1], sent[j][0], root[j], size=32) for j in others), "G4")
    both = Hk(b"toss", sid, *coins, size=96)
    rho, salt = bytes([1] * 32) if P.stored else both[:32], both[32:]
    p.salt = salt
    a = p.part(Draw(5, 0, 64))
    def derives(j, l): return (j - l) % c.N < c.T  # j derives from l
    def point(l, j): return below(stream(b"point" if derives(j, l) else b"cover", salt, n2(l), n2(j), root[l if j == i else j]), P.N1, 20, PP)
    def Sum(j): return pack(sum(p.copy(*x) for z in range(2, c.m + 1) for x in p.first(j, z)), 32)
    def agree(l, j, e): return Hk(b"agree", salt, n2(l), n2(j), root[l if j == i else j], Sum(l if j == i else j), pack(point(l, j), 20), e, size=32)
    known = {-1: a[:P.N1] % PP} | {j: point(i, j) for j in others if derives(j, i)}
    def f(j): return sum(lagrange(l, known, j + 1) * y for l, y in known.items()) % PP  # f_i(j + 1)
    e = {j: b"" if derives(j, i) else pack((f(j) + point(i, j)) % PP, 20) for j in others}
    v = image(P, rho, a)
    for j in others:
        v = (v + (1 if j > i else -1) * below(stream(b"mask", salt, name((i, j)), root[j]), P.N2, 23, q)) % q
    op = pack(v, 23) + Draw(3, 0, 32)
    coms, got = yield Hk(b"commit", sid, n2(i), op), {j: e[j] + agree(i, j, e[j]) for j in others}

    whole(coms, 64, got, others)
    require(coms[i] == Hk(b"commit", sid, n2(i), op), "G6")
    share = f(i)
    for j, x in got.items():
        require(len(x) == 32 + 4480 * (not derives(i, j)) and x[-32:] == agree(j, i, x[:-32]) and (unpack(x[:-32], 20) < PP).all(), "G6")
        share = (share + (point(j, i) if derives(i, j) else unpack(x[:-32], 20) - point(j, i))) % PP
    ops, got = yield op, {}

    whole(ops, len(op), got, [])
    require(all(coms[l] == Hk(b"commit", sid, n2(l), ops[l]) and (unpack(ops[l][:-32], 23) < q).all() for l in all_), "G7")
    t = sum(unpack(x[:-32], 23) for x in ops) % q
    record = did + sid + Hk(b"list", sid, *coms) + salt + rho + pack(t, 23)
    kid = Hk(b"id", record)
    body = make_store(read_record(d, make_record(d, sid, salt, rho, t)), i, [Hk(b"pair", kid, name((i, j)), root[j], size=32) for j in others], p, share)
    disk[i] = kid, Keyed(host_key, RUNS, n2(i) + record + body + Hk(b"store", kid, n2(i), body, size=32))
    yield fips.sign(identity(seed)[1], b"glaze/certify", kid + n2(i), Draw(4, 0, 32)), {}


def LoadRun(description, kid, i, string, certificate, host_key):
    d = read_description(description, RUNS)
    size = 288 + 5888
    require(len(string) == 2 + size + store_size(d.c) + 64 and any(host_key) and string == Keyed(host_key, RUNS, string[:-32]) and string[:2] == le(i, 2), "string")
    record, body = string[2:2 + size], string[2 + size:-64]
    t = unpack(record[288:], 23)
    require(Hk(b"id", record) == kid and record[:64] == d.did and t.max() < q and len(certificate) == SIG * d.c.N, "G8")
    require(all(fips.verify_listed(d.keys[l], b"glaze/certify", kid + le(l, 2), x) for l, x in enumerate(split(certificate, SIG))), "G8")
    g = read_record(d, make_record(d, record[64:128], record[192:256], record[256:288], t))
    require(string[-64:-32] == Hk(b"store", kid, le(i, 2), body, size=32), "G9")
    return load_store(g, kid, i, body)


def make_by_rounds(P, seed, log):
    seeds, disk = [seed("party", i, 0, 64) for i in P.parties], {}
    description = describe(P, RUNS, 0, b"", [enrolment(x) for x in seeds])
    runs, replies = [Run(seeds[i], description, 1, seed("run", i, 0, 64), seed("guard", i, 0, 32), disk) for i in P.parties], [None] * P.N
    log("Keygen 0 to", [b""] * P.N)
    for r in range(5):
        sent = [run.send(x) for run, x in zip(runs, replies)]
        replies = [([x[0] for x in sent], {j: x[1][i] for j, x in enumerate(sent) if i in x[1]}) for i in P.parties]
        log(f"Keygen {r} from", [x + b"".join(parts.values()) for x, parts in sent])
        log(f"Keygen {r + 1} to", [b"".join([*values, *parts.values()]) for values, parts in replies])
    certificate = b"".join(replies[0][0])
    return {i: LoadRun(description, disk[i][0], i, disk[i][1], certificate, seed("guard", i, 0, 32)) for i in P.parties}, [disk[i][1] for i in P.parties]


def lines(P, digest, words, text):
    """The class, and a rest on seeds from a formula."""
    c = Class(P)
    yield "class", c.cd.hex()
    p = K.Party(c, 1, bytes([1] * 64), bytes([2] * 64), bytes([255] * 32), [bytes([x % 251] * 32) for x in range(c.seeds)])
    S = (0, 1, *range(c.N + 2 - c.T, c.N))
    X = Rest(p, S)
    yield f"rest {K.mask(S)}", f"{digest(words(X, kind='<i8'))} {int(InRange(P, X))} {lagrange(1, S)}"
