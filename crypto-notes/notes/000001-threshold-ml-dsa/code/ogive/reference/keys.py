"""Key generation, Check and Recover: section 4 of specs/ogive.md, on section 5 of specs/rime.md and, for three signers,
on section 4 of specs/rime-variants.md. Identity keys, boxes and the key check of two pairs come from Rime's reference."""
from itertools import combinations

from group import ROWS, Group, code, fips, members, row, w2, wt
from core import F, HK, ID, Reader, Record, conj, dot, image, key_check, le, pack_mod_q, pair_number, q, require, scale, split, times, unpack, xor
from keygen import SIG, certified, identity, identity_sign, identity_verifies, make_box, open_box

IMAGE = 4416  # the bytes of pack_q(t_U)


def describe(form, number, T, team, name, keys):
    require(all(len(k) == 2592 for k in keys) and len(name) < 256 and len(keys) < 256, "a key or a name of another length")
    return bytes([3, form, number, T, len(keys), len(name)]) + w2(team) + name + b"".join(keys)


class Description(Group):
    """(V1), and the lengths that a description fixes. The values of a key join it as a run goes on."""

    def __init__(d, b):
        r = Reader(b)
        version, form, number, T, N, size = r.take(6)
        team = r.number(2)
        require(version == 3 and form < 3 and number in ROWS and (number <= 12) == (form == 0), "V1")
        if form == 0:
            require(N == row(number).N and 2 <= T <= 3 and team == 0, "V1")
        else:
            require(4 <= N <= 16 and 2 <= T <= 4 and team < 2**N and team & 1 and 2 <= len(members(team)) <= N - 2, "V1")
        super().__init__(form, number, T, N, team, None, None, None)
        d.name, d.keys, d.all = r.take(size), {j: r.take(2592) for j in range(1, N + 1)}, range(1, N + 1)
        r.done()
        require(len(set(d.keys.values())) == N, "V1")
        d.bytes, d.did, d.coin_size = b, HK(b"description", [b]), 96 if d.three else 64

    def above(d, i): return range(i + 1, d.N + 1)
    def dealer(d, U): return members(2**d.N - 1 - U)[0]
    def dealt(d, i): return [U for U in d.blocks if d.dealer(U) == i]
    def sent(d, i, l): return [U for U in d.dealt(i) if U in d.held(l)]
    def ids_size(d, j): return 64 * (len(d.dealt(j)) if d.three else d.N - j + 1)
    def secret_size(d): return 32 * (d.N - 1 if d.three else d.N + 1)
    def seed_id(d, seed, U): return d.H(b"piece/key", [seed, d.sid, w2(U)], 96)[32:]
    def key_id(d, key, i, l): return F(key, ID, pair_number(i, l), d.H(b"id", [d.sid]))[:64]

    def place(d, seed):
        require(any(seed), "a seed of zeros")
        found = [j for j in d.all if d.keys[j] == identity(seed)[0]]
        require(found, "V1")
        return found[0]

    def entry_size(d, k, j):
        m = len(d.dealt(j))
        return [32 + d.coin_size + 64 * (d.N - j), 1600, 64 * (d.N - j) + d.ids_size(j) + (64 + IMAGE * m) * (m > 0), 48 * (m > 0)][k - 1]

    def complete(d, view, public):
        """The values of the key, from view_4 and public."""
        r = Reader(public)
        d.rho, d.sid = r.take(32), r.take(64)
        d.ids, d.images = {j: split(r.take(d.ids_size(j)), 64) for j in d.all}, {U: r.mod_q(1536) for U in d.blocks}
        d.gid = HK(b"group", [d.did, view, HK(b"public", [public])])
        d.publish(sum(d.images.values()))
        return d


class Run:
    """What parties and the coordinator both keep: the open round k, the entries so far and the views."""

    def __init__(s, description):
        s.d = Description(description)
        s.k, s.views, s.entries = 1, [s.d.did], {}

    def signed(s, j, entry): return HK(b"round", [s.views[-1], w2(s.k), w2(j), HK(b"entry", [entry])])
    def coin_digest(s, j, coin): return s.d.H(b"dkg/coin", [s.d.did, w2(j), coin], s.d.coin_size)
    def deal_digest(s, i, l, x): return s.d.H(b"dkg/deal", [s.d.did, w2(i), w2(l), x])
    def hide(s, j, op, x): return xor(x, s.d.H(b"dkg/image", [s.views[2], w2(j), op], len(x)))
    def listed_deal(s, entry, i, l): return split(entry[32 + s.d.coin_size:], 64)[l - i - 1]
    def read(s, r, j): return r.take(s.d.entry_size(s.k, j)), r.take(SIG * (s.k == 2))
    def read_private(s, r, i, l): return r.take(1568 + 32 * len(s.d.sent(i, l)))

    def close(s, listed):
        """The tests on the public part of each entry, and the next view."""
        d, k, images = s.d, s.k, {}
        for j, (entry, sig) in listed.items():
            if k == 1:
                require(all(d.sent(j, m) or s.listed_deal(entry, j, m) == s.deal_digest(j, m, b"") for m in d.above(j)), "V2")
            if k == 2:
                require(identity_verifies(d.keys[j], b"round", s.signed(j, entry), sig), "V3")
                require(fips.kem_key_valid(entry[:1568]) and s.coin_digest(j, entry[1568:]) == s.entries[1][j][32:32 + d.coin_size], "V4")
            if k == 4 and d.dealt(j):
                clear = s.hide(j, entry, s.entries[3][j][64 * (d.N - j) + d.ids_size(j):])
                require(clear[:64] == bytes(64) and (unpack(clear[64:], 23) < q).all(), "V7")
                images.update(zip(d.dealt(j), split(clear[64:], IMAGE)))
        e = s.entries[k] = {j: entry for j, (entry, _) in listed.items()}
        s.views.append(HK(b"view", [s.views[-1], w2(k), b"".join(HK(b"entry", [x]) for x in e.values()), b""]))
        s.k += 1
        if k == 2:
            both = d.H(b"dkg/rho", [s.views[1], b"".join(x[1568:] for x in e.values())], 96)
            d.rho, d.sid = both[:32], both[32:]
        if k == 4:
            ids = [x[64 * (d.N - j):][:d.ids_size(j)] for j, x in s.entries[3].items()]
            s.public = d.rho + d.sid + b"".join(ids + [images[U] for U in d.blocks])


class KeyGen(Run):
    """One party in one run. A failed test ends it."""

    def __init__(s, seed, description, fresh):
        super().__init__(description)
        require(any(fresh) and fresh != seed, "fresh bytes of zeros, or the seed")
        s.seed, s.i, s.ps, s.over = seed, s.d.place(seed), {}, False
        s.run = HK(b"run", [seed, s.d.did, fresh])
        s.role = s.draw(b"role")
        s.seeds = {U: s.deal(b"seed", w2(U)) for U in s.d.dealt(s.i)}

    def draw(s, *name): return HK(b"draw", [s.run, s.views[-1], *name])
    def deal(s, name, x=bytes(2), size=32): return s.d.H(b"dkg/draw", [s.role, name, x], size)
    def pair_key(s, l): return s.d.H(b"dkg/pairkey", [HK(b"give", [s.ps[l]])], 32)
    def payload(s, l): return b"".join(s.seeds[U] for U in s.d.sent(s.i, l))
    def sign(s, use, m): return identity_sign(s.seed, use, m, s.draw(b"sig")[:32])

    def message(s):
        d, i, sig, private = s.d, s.i, b"", b""
        if s.k == 1:
            entry = s.draw(b"nonce")[:32] + s.coin_digest(i, s.deal(b"coin")) + b"".join(s.deal_digest(i, l, s.payload(l)) for l in d.above(i))
        if s.k == 2:
            ek, s.dk = fips.kem_keygen(*split(s.draw(b"kem"), 32))
            entry = ek + s.deal(b"coin")
            sig = s.sign(b"round", s.signed(i, entry))
        if s.k == 3:
            entry = b""
            for l in d.above(i):
                ek = s.entries[2][l][:1568]
                key, ct = fips.kem_encaps(ek, s.draw(b"m", w2(l), ek)[:32])
                ps = s.ps[l] = HK(b"pair", [key, s.views[2], w2(i), w2(l), ct])
                x = xor(s.payload(l), HK(b"pad", [ps], len(s.payload(l))))
                entry, private = entry + HK(b"tag", [ps, x]), private + ct + x
            if d.three:
                entry += b"".join(d.seed_id(s.seeds[U], U) for U in d.dealt(i))
            else:
                entry += d.key_id(d.H(b"root/key", [s.deal(b"root")])[:32], i, i) + b"".join(d.key_id(s.pair_key(l), i, l) for l in d.above(i))
            pieces = [d.piece(s.seeds[U], U) for U in d.dealt(i)]
            require(all(x is not None for x in pieces), "V5")
            s.op = s.deal(b"opening", s.views[2], 48) * bool(pieces)
            entry += s.hide(i, s.op, bytes(64) + b"".join(pack_mod_q(image(d.P, d.rho, x)) for x in pieces)) * bool(pieces)
        if s.k == 4:
            entry = s.op
        s.mine = entry, sig
        return entry + sig + private

    def step(s, reply):
        """The next message, or the certification."""
        d, i, r = s.d, s.i, Reader(reply)
        require(not s.over, "the run is over")
        s.over = True
        listed = {j: s.read(r, j) for j in d.all}
        private = {l: s.read_private(r, l, i) for l in range(1, i) if s.k == 3}
        r.done()
        require(listed[i] == s.mine, "V2")
        for l, m in private.items():
            ct, x = m[:1568], m[1568:]
            ps = s.ps[l] = HK(b"pair", [fips.kem_decaps(s.dk, ct), s.views[2], w2(l), w2(i), ct])
            deal = xor(x, HK(b"pad", [ps], len(x)))
            require(split(listed[l][0], 64)[i - l - 1] == HK(b"tag", [ps, x]), "V6")
            require(s.listed_deal(s.entries[1][l], l, i) == s.deal_digest(l, i, deal), "V6")
            s.seeds.update(zip(d.sent(l, i), split(deal, 32)))
        s.close(listed)
        if s.k <= 4:
            message, s.over = s.message(), False
            return message
        d.complete(s.views[4], s.public)
        secret = b"".join(s.seeds[U] for U in d.held(i))
        if not d.three:
            secret = s.deal(b"root") + b"".join(s.pair_key(l) for l in sorted(s.ps)) + secret
        box = make_box(s.seed, d.gid, i, secret)
        load(d, i, open_box(s.seed, d.gid, i, box))
        return box + s.sign(b"certify", certified(d, i, box))


class Relay(Run):
    """The coordinator of a run. Messages go by the number of the party."""

    def round(s, messages):
        listed, private = {}, {}
        for j, m in zip(s.d.all, messages, strict=True):
            r = Reader(m)
            listed[j] = s.read(r, j)
            private.update({(j, l): s.read_private(r, j, l) for l in s.d.above(j) if s.k == 3})
            r.done()
        s.close(listed)
        everyone = b"".join(entry + sig for entry, sig in listed.values())
        return [everyone + b"".join(private.get((j, i), b"") for j in range(1, i)) for i in s.d.all]

    def finish(s, certifications):
        data = le(len(s.d.bytes), 4) + s.d.bytes + s.views[4] + s.public + b"".join(certifications)
        check(s.d.bytes, data)
        return data


def check(description, data):
    """(V10), under the description that the caller trusts."""
    r, d = Reader(data), Description(description)
    require(r.take(r.number(4)) == description, "the data hold another description")
    d.complete(r.take(64), r.take(96 + sum(map(d.ids_size, d.all)) + IMAGE * len(d.blocks)))
    d.boxes = {j: (r.take(d.secret_size() + 64), r.take(SIG)) for j in d.all}
    r.done()
    require(all(identity_verifies(d.keys[j], b"certify", certified(d, j, box), sig) for j, (box, sig) in d.boxes.items()), "V10")
    return d


def passes(r, x):
    a = sum((32 if l >= 5 else 1) * times(conj(f), f) for l, f in enumerate(split(x, 256)))
    room = 288 * r.bnd**2 * (r.V - 1183**2) - 49 * 10**8 * wt(x, x)
    return room >= 0 and room**2 >= 4 * 1250 * 10**16 * dot(a[1:128], a[1:128])


def signer(g, i, seeds, keys):
    """A party's share: its held seeds by block, its pieces, and the keys of F by the number of the other party."""
    return Record(g=g, i=i, seeds=seeds, pieces={U: g.piece(x, U) for U, x in seeds.items()}, keys=keys)


def load(g, i, secret):
    held, parts = g.held(i), split(secret, 32)
    seeds = dict(zip(held, parts[-len(held):]))
    if g.three:
        keys = {l: g.H(b"pair", [g.sid, code({i, l})] + [seeds[U] for U in held if U in g.held(l)], 32) for l in g.all}
        require(all(g.seed_id(seeds[U], U) == g.ids[g.dealer(U)][g.dealt(g.dealer(U)).index(U)] for U in held), "V8")
    else:
        keys = {i: g.H(b"root/key", [parts[0]])[:32], **dict(zip([l for l in g.all if l != i], parts[1:]))}
        require(all(g.key_id(keys[l], i, l) == g.ids[min(i, l)][abs(i - l)] for l in g.all), "V8")
    a = signer(g, i, seeds, keys)
    require(all(x is not None and (image(g.P, g.rho, x) == g.images[U]).all() for U, x in a.pieces.items()), "V8")
    if g.three:
        sets = [S for S in combinations(g.all, 3) if i in S]
        require(all(passes(g.P, g.triple(a.pieces, sum(1 << l - 1 for l in S), m)) for S in sets for m in S if m != i), "V9")
    else:
        require(key_check(g.P, g.P, scale(g.P, a.pieces[held[0]])), "V9")
    return a


def recover(seed, description, data):
    g = check(description, data)
    i = g.place(seed)
    return load(g, i, open_box(seed, g.gid, i, g.boxes[i][0]))
