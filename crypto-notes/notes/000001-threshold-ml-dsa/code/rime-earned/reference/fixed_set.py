"""Rime with earned responses: keys of a fixed set (section 5 of specs/rime-earned.md)."""
from earned import *
from core import ID, PIECE, pair_number, sample
from keygen import SIG, identity as key_pair, identity_sign, identity_verifies, make_box, open_box


def identity(seed): return require(any(seed), "a seed of zeros") or key_pair(seed)
def others(P, i): return le(2**P.T - 1 - 2**(i - 1), ceil(P.T, 8))
def suite(P): return {65: 21, 87: 22}[P.format]
def KeyId(P, key, sid, i, l): return F(key, ID, pair_number(i, l), HR(P, b"id", [sid]))[:64]


def Norms(P, x):
    """Line 1 of KeyCheck."""
    x1, x2 = x[:P.N1], x[P.N1:]
    return (all(-2**nb <= part.min() and part.max() < 2**nb for part, nb in ((x1, P.nb1), (x2, P.nb2)))
            and P.a1 * P.R2 * dot(x1, x1) + P.a2 * P.R1 * dot(x2, x2) <= P.nr * P.R1 * P.R2)


def Draw(P, key, sid, U, r):
    x = sample(Record(n1=P.N1, n2=P.N2), key, PIECE, HR(P, b"piece", [sid, U, le(r, 1)]), (P.R1, 1), (P.R2, 1))
    require(x is not None, "no piece")
    return x


def Piece(P, seed, sid, U):
    key = HR(P, b"piece/key", [seed, sid, U], 32)
    for r in range(64):
        x = Draw(P, key, sid, U, r)
        if Norms(P, x) and (Hits(P, key, HR(P, b"check", [sid, U, le(r, 1)]), x[None], range(P.nc))[0] <= P.counts).all():
            return x, r
    require(False, "no draw passes the key check")  # (V5)


def describe(P, name, keys):
    require(all(len(k) == 2592 for k in keys) and len(name) < 256, "a key or name of another length")
    return bytes([1, suite(P), P.T, len(keys), len(name), P.number]) + digest_of(P) + name + b"".join(keys)


def read_description(b):
    r = Reader(b)
    version, byte, T, N, size, number = r.take(6)
    P = row(number)
    require(P and P.kind == FIXED and (version, byte, T, N) == (1, suite(P), P.T, P.T) and r.take(64) == digest_of(P), "V1")
    name, keys = r.take(size), {l: r.take(2592) for l in P.parties}
    r.done()
    require(len(set(keys.values())) == T, "V1")
    return Record(P=P, keys=keys, did=HK(b"description", [b]))


def KeyGen(description, seeds, fresh, log=lambda name, messages: None):
    """An honest run of all parties at once, so without the tests on received values. It returns the recovery data."""
    d = read_description(description)
    P, pid, all_ = d.P, d.did, d.P.parties
    require(all(d.keys[i] == identity(seeds[i])[0] for i in all_), "V1")
    require(all(any(fresh[i]) and fresh[i] != seeds[i] for i in all_), "bytes")
    views, run = [pid], {i: HK(b"run", [seeds[i], pid, fresh[i]]) for i in all_}
    def draw(i, *name): return HK(b"draw", [run[i], views[-1], *name])
    role = {i: draw(i, b"role") for i in all_}
    def deal(i, name, x=bytes(2), size=32): return HR(P, b"dkg/draw", [role[i], name, x], size)

    def close(entries, sigs={}, private={}):
        log(f"Keygen {len(views) - 1} from", [entries[i] + sigs.get(i, b"") + b"".join(private.get((i, l), b"") for l in all_) for i in all_])
        log(f"Keygen {len(views)} to", [b"".join([entries[l] + sigs.get(l, b"") for l in all_] + [private.get((l, i), b"") for l in all_]) for i in all_])
        views.append(HK(b"view", [views[-1], le(len(views), 2), b"".join(HK(b"entry", [entries[i]]) for i in all_), b""]))

    log("Keygen 0 to", [b""] * P.T)
    coin = {i: deal(i, b"coin") for i in all_}
    close({i: draw(i, b"nonce")[:32] + HR(P, b"dkg/coin", [pid, le(i, 2), coin[i]])
           + b"".join(HR(P, b"dkg/deal", [pid, le(i, 2), le(l, 2), b""]) for l in all_ if l > i) for i in all_})
    ek = {i: fips.kem_keygen(*split(draw(i, b"kem"), 32))[0] for i in all_}
    close({i: ek[i] + coin[i] for i in all_}, {i: identity_sign(seeds[i], b"round", HK(b"round", [
        views[1], le(2, 2), le(i, 2), HK(b"entry", [ek[i] + coin[i]])]), draw(i, b"sig")[:32]) for i in all_})
    both = HR(P, b"dkg/rho", [views[1], b"".join(coin.values())], 96)
    rho, sid, kappa, ids, entries, private, op, t, secret = bytes([1] * 32) if P.stored else both[:32], both[32:], {}, {}, {}, {}, {}, {}, {}
    for i in all_:
        tags = b""
        for l in range(i + 1, P.T + 1):
            key, ct = fips.kem_encaps(ek[l], draw(i, b"m", le(l, 2), ek[l])[:32])
            ps = HK(b"pair", [key, views[2], le(i, 2), le(l, 2), ct])
            tags, private[i, l] = tags + HK(b"tag", [ps, b""]), ct
            kappa[i, l] = kappa[l, i] = HR(P, b"dkg/pairkey", [HK(b"give", [ps])], 32)
        root, seed = deal(i, b"root"), deal(i, b"seed", others(P, i))
        kappa[i, i], (x, r) = HR(P, b"root/key", [root])[:32], Piece(P, seed, sid, others(P, i))
        t[i], op[i] = pack(image(P, rho, x >> 10), 23), deal(i, b"opening", views[2], 48)
        ids[i] = b"".join(KeyId(P, kappa[i, l], sid, i, l) for l in range(i, P.T + 1))
        entries[i] = tags + ids[i] + xor(bytes(64) + t[i], HR(P, b"dkg/image", [views[2], le(i, 2), op[i]], 64 + len(t[i])))
        secret[i] = root + b"".join(kappa[i, l] for l in all_ if l != i) + seed + le(r, 1)
    close(entries, {}, private)
    close(op)
    public = rho + sid + b"".join(ids.values()) + b"".join(t[i] for i in reversed(all_))
    gid, boxes = HK(b"group", [pid, views[4], HK(b"public", [public])]), []
    for i in all_:
        box = make_box(seeds[i], gid, i, secret[i])
        boxes.append(box + identity_sign(seeds[i], b"certify", HK(b"certify", [gid, le(i, 2), box]), draw(i, b"sig")[:32]))
    data = le(len(description), 4) + description + views[4] + public + b"".join(boxes)
    log("Keygen 4 from", boxes)
    log("Keygen 5 to", [data] * P.T)
    return data


def Check(description, data):
    r = Reader(data)
    require(r.take(r.number(4)) == description, "another description")
    g = read_description(description)
    P, view = g.P, r.take(64)
    public = r.take(96 + 32 * P.T * (P.T + 1) + 23 * P.N2 // 8 * P.T)
    g.gid, p, g.boxes = HK(b"group", [g.did, view, HK(b"public", [public])]), Reader(public), {}
    g.rho, g.sid = p.take(32), p.take(64)
    g.ids, g.images = {l: split(p.take(64 * (P.T - l + 1)), 64) for l in g.keys}, {l: p.mod_q(P.N2) for l in reversed(g.keys)}
    for l in g.keys:
        g.boxes[l], sig = r.take(32 * P.T + 97), r.take(SIG)
        require(identity_verifies(g.keys[l], b"certify", HK(b"certify", [g.gid, le(l, 2), g.boxes[l]]), sig), "certification")
    r.done()
    g.t1, g.t0 = fips.power2round(sum(g.images.values()) % q)
    g.pk = fips.pk_encode(g.rho, g.t1)
    return g


def Recover(seed, description, data):
    g = Check(description, data)
    P, i = g.P, {key: l for l, key in g.keys.items()}.get(identity(seed)[0])
    require(any(seed) and i, "no place")
    r = Reader(open_box(seed, g.gid, i, g.boxes[i]))
    keys = {i: HR(P, b"root/key", [r.take(32)])[:32]} | {l: r.take(32) for l in g.keys if l != i}
    seed_U, number = r.take(32), r.number(1)
    require(all(KeyId(P, keys[l], g.sid, i, l) == g.ids[min(i, l)][abs(i - l)] for l in keys) and number < 64, "V8")
    x = Draw(P, HR(P, b"piece/key", [seed_U, g.sid, others(P, i)], 32), g.sid, others(P, i), number)
    require((image(P, g.rho, x >> 10) == g.images[i]).all(), "V8")
    return Record(g=g, i=i, kappa=keys[i], form=lambda S: (x, x[:P.N1] >> 10))


def make(P, seed, log):
    """Key generation and Recover for all parties, where seed(purpose, party from 0, counter, size) gives bytes. It also gives what is stored."""
    seeds = {i: seed("seed", i - 1, 0, 32) for i in P.parties}
    description = describe(P, b"demo", [identity(x)[0] for x in seeds.values()])
    data = KeyGen(description, seeds, {i: seed("run", i - 1, 0, 32) for i in seeds}, log)
    return {i: Recover(seeds[i], description, data) for i in seeds}, [data]
