"""Helped Nilas, step by step, for toys, and its families of groups. Pair keys come from a dealer, and rounded normal draws stand for the sampler."""
from collections import Counter
from functools import cache
from itertools import combinations
from math import gcd, sqrt
from random import Random

import numpy as np
from cryptography.hazmat.primitives.asymmetric import mldsa

from _fips204 import G2, Q, centre, challenge, expand_a, high_bits, intt, mat, message_rep, ntt, pack, pk_encode, power2round, sample_in_ball
from _groups import A8, B9, G, finish_signature, mono, rng, times, turn, verifies, xor

EIGHT, NINE = (8, tuple(A8), (0, 1, 2, 4)), (9, tuple(tuple(p - 8 for p in g) for g in B9), (0, 1, 2, 3, 4))  # size, groups, witnesses
every = lambda size, m: (size, tuple(combinations(range(size), m)), tuple(range(size - m + 1)))


def loads(size, groups, wit, x):
    """Bytes of link and parts that each position sends if witnesses take parts from their own groups only, and groups led."""
    to = [{w for g, w in zip(groups, x) if p in g and w != p} for p in range(size)]
    return [32 * len(to[p]) + 64 * (p in wit) for p in range(size)], [x.count(w) for w in wit]


@cache
def choose(block, goal):
    """A witness for each group, by a seeded search: the fewest bytes of parts for the busiest party, or the fewest groups for one voice."""
    size, groups, wit = block
    can, r, top = [[w for w in wit if w in g] for g in groups], Random(size), None
    def cost(x):
        a, b = loads(size, groups, wit, x)
        return (max(a), a.count(max(a)), max(b), sum(a)) if goal == "parts" else (max(b), b.count(max(b)), max(a), sum(a))
    for start in range(12 if goal == "parts" else 1):
        sends = {(a, b): r.random() < .5 for a, b in combinations(wit, 2)}  # a first guess of who sends to whom
        x = [max(c, key=lambda w: sum(sends[min(w, v), max(w, v)] == (v < w) for v in c if v != w)) for c in can]
        now = cost(x)
        for _ in range(6 * len(groups)):
            g = r.randrange(len(groups))
            y = x[:g] + [r.choice(can[g])] + x[g + 1:]
            if cost(y) <= now:
                x, now = y, cost(y)
        top = min(top or (now, x), (now, x))
    return tuple(top[1])


class Family:
    """Groups of positions, witnesses X, the witness x[g] of each group, and the kind of shares."""
    def __init__(s, kind, nd, groups, wit, x, m=1, e=None, parts=None):
        s.kind, s.nd, s.groups, s.X, s.x, s.m, s.e, s.blocks, s.T = kind, nd, list(groups), tuple(wit), list(x), m, e, parts, len(wit)
        assert all(w in g and w in s.X for g, w in zip(s.groups, s.x)) and set().union(*s.groups) == set(range(nd))

    def without(s, g):
        return Family(s.kind, s.nd, s.groups[:g] + s.groups[g + 1:], s.X, s.x[:g] + s.x[g + 1:], s.m, s.e)

    def c1(s):
        """(C1): each set of nD - f positions holds a group. All such sets are tried up to 25 positions, and each block apart above."""
        if s.nd > 25:
            free = lambda size, groups, _: max(k for k in range(size + 1) if any(not any(set(g) <= set(h) for g in groups) for h in combinations(range(size), k)))
            return sum(free(*b) for b in s.blocks) < s.nd - s.T + 1
        left = sets(s.nd, s.nd - s.T + 1)
        for g in s.groups:
            b = np.uint32(sum(1 << p for p in g))
            left = left[left & b != b]
        return len(left) == 0


@cache
def sets(n, k):
    if k in (0, n):
        return np.array([(1 << k) - 1], np.uint32)
    return np.concatenate([sets(n - 1, k), sets(n - 1, k - 1) | np.uint32(1 << n - 1)])


def blocks(*parts, goal="parts"):
    groups, wit, x, e, at = [], [], [], [], 0
    for b in parts:
        groups += [tuple(at + p for p in g) for g in b[1]]
        wit, x, e, at = wit + [at + w for w in b[2]], x + [at + w for w in choose(b, goal)], e + list(range(b[0])), at + b[0]
    return Family("blocks", at, groups, wit, x, len(groups[0]), e, parts)


def path(t):
    pairs = [(p, p + 1) for p in range(2 * t - 2)]
    return Family("path", 2 * t - 1, pairs + [tuple(range(0, 2 * t - 1, 2))], range(0, 2 * t - 1, 2), [p + p % 2 for p, _ in pairs] + [0])


def pairs(t, helpers):  # signers 0 .. t - 1, and the last of them have a helper each
    return Family("pairs", t + helpers, [(p,) if p < t - helpers else (p, p + helpers) for p in range(t)], range(t), range(t))


FAMILIES = {"3 pairs": (every(3, 2),), "10 triples": (every(5, 3),), "30 fours": (NINE,), "126 fives": (every(9, 5),), "44 fours": (EIGHT, NINE),
            "182 fives": (every(8, 5), every(9, 5)), "58 fours": (EIGHT, EIGHT, NINE), "238 fives": (every(8, 5), every(8, 5), every(9, 5)),
            "95 triples": (every(6, 3),) * 3 + (every(7, 3),), "128 fours": (EIGHT,) * 7 + (NINE,)}


def inverse(a, mod):
    """The inverse of a matrix modulo an odd number, by its prime powers."""
    out, rest, p = 0, mod, 3
    while rest > 1:
        p = p if p * p <= rest else rest
        r = 1
        while rest % p == 0:
            r, rest = r * p, rest // p
        if r > 1:
            n = len(a)
            b = np.concatenate([a % r, np.eye(n, dtype=np.int64)], 1)
            for i in range(n):
                k = i + next(k for k, v in enumerate(b[i:, i]) if gcd(int(v), r) == 1)
                b[[i, k]] = b[[k, i]]
                b[i] = b[i] * pow(int(b[i, i]), -1, r) % r
                o = np.arange(n) != i
                b[o] = (b[o] - b[o, i:i + 1] * b[i]) % r
            out = out + b[:, n:] * (mod // r * pow(mod // r, -1, r) % mod)
        p += 2
    return out % mod


def rice(z, k):
    """A sign and k low bits for each value, then the rest of each value in unary."""
    z = z.ravel()
    ends = np.cumsum((np.abs(z) >> k) + 1) - 1
    tail = np.zeros(ends[-1] + 1, np.uint8)
    tail[ends] = 1
    return pack((np.abs(z) & (1 << k) - 1) << 1 | (z < 0), k + 1) + np.packbits(tail, bitorder="little").tobytes()


def unrice(b, k):
    bits = np.unpackbits(np.frombuffer(b, np.uint8), bitorder="little").astype(np.int64)
    head, ends = bits[:1280 * (k + 1)].reshape(1280, k + 1), np.flatnonzero(bits[1280 * (k + 1):])
    assert len(ends) == 1280, "code"
    size = (np.diff(ends, prepend=-1) - 1 << k) + head[:, 1:] @ (1 << np.arange(k))
    return (size * (1 - 2 * head[:, 0])).reshape(5, 256)


grid = lambda v: v.reshape(*v.shape[:-2], -1, 16, 16).swapaxes(-1, -2).reshape(*v.shape[:-2], -1, 16)  # polynomials -> elements of Z[Y]/(Y^16 + 1)
ungrid = lambda x: x.reshape(-1, 16, 16).swapaxes(-1, -2).reshape(-1, 256)
packer = cache(lambda es, mod: inverse(np.block([[mono(r * e) for e in es] for r in range(len(es))]), mod))


class Row:
    def __init__(s, form, fam, us, uy, bw, bz, budget, radius):
        s.form, s.fam, s.T, s.bw, s.bz, s.W, s.P, s.B, s.L, s.R = form, fam, fam.T, bw, bz, 1 << bw, (1 << bz) - 1, budget, budget // 49, radius
        s.ss, s.sy = (12.8 * sqrt(sum(x * x for x in u)) for u in (us, uy))
        s.rho = G("rho", n=32)
        s.A, s.memo = expand_a(s.rho), {}
        s.A1, s.cut = intt(s.A[:, 0]), dict(zip(fam.X, np.array_split(np.arange(96), s.T)))
        s.speak = [(w,) if form == "ahead" else g for g, w in zip(fam.groups, fam.x)]
        s.coded = all(len(z) == 1 for z in s.speak)  # one speaker for each group answers in the clear
        s.name = repr((form, fam.kind, fam.groups, fam.X, fam.x, us, uy, bw, bz, budget, radius))

    def size(s, p):  # elements in a share of six polynomials
        f = s.fam
        return -(-96 // f.m) if f.kind == "blocks" else len(s.cut[p]) if f.kind == "path" and p in f.X else 96 * (p not in f.X or (p,) in f.groups)

    sends = lambda s, g, p: s.size(p) == 96 or s.fam.kind == "blocks" or (s.fam.kind == "path" and s.fam.groups[g] == s.fam.X)  # Pack is not zero

    def pack(s, g, p, v, mod):
        f, x = s.fam, grid(v % mod)
        if f.kind != "blocks":
            return x if s.size(p) == 96 else x[..., s.cut[p], :]
        x = np.concatenate([x, np.zeros((*x.shape[:-2], -x.shape[-2] % f.m, 16), np.int64)], -2)
        k = f.groups[g].index(p)
        return x.reshape(*x.shape[:-2], -1, 16 * f.m) @ packer(tuple(f.e[i] for i in f.groups[g]), mod)[16 * k:16 * k + 16].T % mod

    def unpack(s, shares, k, mod):
        f, out = s.fam, np.zeros((16 * k + 16, 16), np.int64)
        for p, x in enumerate(shares):
            if f.kind == "blocks":
                y = np.stack([x @ mono(r * f.e[p]).T for r in range(f.m)], 1).reshape(-1, 16)
                out[:len(y)] += y
            elif s.size(p):
                out[s.cut[p] if s.size(p) < 96 else np.arange(96)] += x
        return ungrid(out[:16 * k] % mod)

    def takes(s, x, j, D, S, drop=()):
        """The places from which the witness at position x takes parts."""
        mates = {D[p] for g, w in enumerate(s.fam.x) if w == x for p in (s.speak[g] if j or "helper" in drop else s.fam.groups[g])}
        named = set(S) if j and s.form == "by request" and "signers" not in drop else set()
        return sorted((mates ^ named if "once" in drop else mates | named) - {D[x]})  # a part that counts twice cancels

    image = lambda s, y: (intt(mat(s.A, ntt(y[..., :5, :]))) + y[..., 5:, :]) % Q
    enc = lambda s, w: (2 * s.W * w + Q) // (2 * Q) % s.W
    dec = lambda s, x: (2 * Q * x + s.W) // (2 * s.W)
    piece = lambda s, seed, kid, g, j: np.rint(rng(G("piece", seed, kid, g, j)).normal(0, s.sy if j else s.ss, (11, 256))).astype(np.int64)
    pad = lambda s, kid, i, p, op: (G("share", kid, i, op), rng(G("pad", kid, i, op)).integers(0, Q, (s.size(p), 16)))

    def many(s, keys, make):  # equal inputs give equal values, so the toy computes each once, and the missing ones together
        new = [k for k in keys if k not in s.memo]
        if new:
            s.memo.update(zip(new, make(new)))
        return [s.memo[k] for k in keys]

    def images(s, seeds, kid, *js):
        return s.many([(seeds[g], kid, g, j) for j in js for g in seeds], lambda ks: s.image(np.stack([s.piece(*k) for k in ks])))

    def replies(s, seeds, kid, j, c):  # y + c s1 for each seed
        make = lambda ks: np.stack([s.piece(*k[:4])[:5] for k in ks]) + times(c, np.stack([s.piece(*k[:3], 0)[:5] for k in ks]))
        return s.many([(seeds[g], kid, g, j, c.tobytes()) for g in seeds], make)

    def reply(s, p, seeds, kid, j, c):
        z = s.replies(seeds, kid, j, c)
        return rice(sum(z), s.bz) if s.coded else sum(s.pack(g, p, v, s.P) for g, v in zip(seeds, z)) % s.P

    def pick(s, kid, j, v, links, total, mu):
        return s.many([(kid, j, v, *links)], lambda _: [s._pick(kid, j, v, links, total, mu)])[0]

    def _pick(s, kid, j, v, links, total, mu):
        delta = rng(G("shift", kid, j, v, *links)).integers(-4, 5, (5, 256))
        w = (s.dec(total) + intt(mat(s.A, ntt(delta)))) % Q
        low = lambda x: np.abs(centre(x - high_bits(x) * 2 * G2))
        k = int(np.argmin([(np.maximum(0, s.R + low((w + turn(s.A1, k)) % Q) - G2).astype(float) ** 2).sum() for k in range(16)]))
        w1 = high_bits((w + turn(s.A1, k)) % Q)
        delta[0, k] += 1
        ct = challenge(mu, w1)
        return delta, w1, ct, sample_in_ball(ct)


class List:
    """Places with identity keys and pair keys, for one row. drop names the rules that are switched off: S (in the view), fit (the form of S), signers (parts from all of S),
    outside (Approve refuses at a holder), once (one part from a place), helper (parts from all members at number 0), own (the own link in Links),
    voice (the row names the speakers), count (Answer compares it) and role (the count lies under link -1 in each role)."""
    def __init__(s, row, n, drop=()):
        s.row, s.n, s.drop, s.store = row, n, drop, {}  # store holds the durable counts of the hosts, which no return reaches
        s.ids = [mldsa.MLDSA65PrivateKey.from_seed_bytes(G("identity", i, n=32)) for i in range(n)]
        s.lid = G("list", row.name, *[k.public_key().public_bytes_raw() for k in s.ids])

    pair = lambda s, a, b: G("pair", s.lid, min(a, b), max(a, b), n=32)
    kid = lambda s, D, terms, us, dgs: G("key", s.lid, D, terms, *us, *dgs)
    view = lambda s, kid, j, S, mu, sd: G("view", kid, j, () if "S" in s.drop else S, mu, sd)
    part = lambda s, kid, j, a, x, v: G("part", s.pair(a, x), kid, j, a, x, v, n=32)
    rising = lambda s, S: "fit" in s.drop or (len(S) == s.row.T and all(a < b for a, b in zip(S, S[1:])) and 0 <= S[0] and S[-1] < s.n)

    def down(s, i, link, j, to):  # from link j of place i to link number to
        for k in range(j, to, -1):
            link = G("link", s.lid, i, k, link)
        return link

    def approve(s, i, D, terms, us, dgs, pk, j, S, sd, msg, app):
        assert s.row.form == "by request" and len(set(D)) == s.row.fam.nd and 1 <= j <= s.row.L and s.rising(S) and i in S, "request"
        assert i not in D or "outside" in s.drop, "holder"
        assert msg in app, "not approved"
        kid = s.kid(D, terms, us, dgs)
        return {D[x]: s.part(kid, j, i, D[x], s.view(kid, j, S, message_rep(pk, msg), sd)) for x in s.row.fam.X if D[x] != i}

    def certified(s, D, kid, pk, terms, vouches):
        try:
            assert len(set(D)) == len(D) == s.row.fam.nd and all(0 <= i < s.n for i in D)
            for x, v in zip(s.row.fam.X, vouches, strict=True):
                s.ids[D[x]].public_key().verify(v, s.lid + bytes(D) + kid + pk + terms, b"helped/vouch")
            return True
        except Exception:
            return False


class Run:
    """The memory of place i for one key, from Invite on."""
    def __init__(s, lst, i, D, terms, fresh):
        s.l, s.r, s.f, s.i, s.D, s.terms = lst, lst.row, lst.row.fam, i, D, terms
        assert len(set(D)) == len(D) == s.f.nd and i in D
        s.p, st = D.index(i), G("draw", fresh, lst.pair(i, i), lst.lid, i)
        s.link = [G("end", st)]
        for j in range(s.r.L, -1, -1) if s.p in s.f.X else ():
            s.link.insert(0, G("link", lst.lid, i, j, s.link[0]))  # link[j + 1] is the link of number j, and link[0] the anchor
        s.u, s.op, s.own = s.link[0], G("op", st, n=48), [g for g, x in enumerate(s.f.groups) if s.p in x]
        s.led = {g: G("seed", st, g, n=32) for g in s.own if s.f.x[g] == s.p}
        s.stage, s.speaks = "invited", [g for g in s.own if s.p in s.r.speak[g]]
        s.name, s.count = (i, s.u if s.p in s.f.X or "role" in lst.drop else lst.down(i, s.u, s.r.L, -1)), 1
        assert s.name not in lst.store, "count exists"
        lst.store[s.name] = 1

    def tick(s, up=1):  # compares the count in memory with the durable one, and raises both
        assert s.l.store[s.name] == s.count, "count"
        s.count = s.l.store[s.name] = s.count + up

    wrap = lambda s, a, l, u, g: G("wrap", s.l.pair(a, l), s.l.lid, a, l, u, g, n=32)

    def invite(s):
        return s.u, {g: (G("seed-id", s.l.lid, s.u, g, sd, n=32), {s.D[l]: xor(sd, s.wrap(s.i, s.D[l], s.u, g)) for l in s.f.groups[g] if l != s.p}) for g, sd in s.led.items()}

    def share(s, us, dgs, wraps):
        assert s.stage == "invited" and us[s.p] == s.u
        s.stage, s.kid, s.top, s.sd = "ended", s.l.kid(s.D, s.terms, us, dgs), {x: (-1, us[x]) for x in s.f.X}, {}
        for g in s.own:
            a = s.f.x[g]
            s.sd[g] = s.led[g] if a == s.p else xor(wraps[g], s.wrap(s.D[a], s.i, us[a], g))
            assert G("seed-id", s.l.lid, us[a], g, s.sd[g], n=32) == dgs[g]
        s.cm, pad = s.r.pad(s.kid, s.i, s.p, s.op)
        s.tick()
        s.stage = "shared"
        return s.cm, (s.image(0) + pad) % Q

    def image(s, j):
        mine = {g: s.sd[g] for g in s.own if s.r.sends(g, s.p)}
        return sum((s.r.pack(g, s.p, v, Q) for g, v in zip(mine, s.r.images(mine, s.kid, j))), np.zeros((s.r.size(s.p), 16), np.int64)) % Q

    def lock(s, j, S, v):
        out = {s.D[x]: s.l.part(s.kid, j, s.i, s.D[x], v) for x in s.f.X if s.i in s.r.takes(x, j, s.D, S, s.l.drop)}
        if s.p in s.f.X:
            parts = [s.l.part(s.kid, j, a, s.i, v) for a in s.r.takes(s.p, j, s.D, S, s.l.drop)]
            out["link"] = xor(s.link[j + 1], G("lock", s.kid, j, s.i, xor(*parts))) if parts else s.link[j + 1]
        return out

    def links_pass(s, j, links):
        if "own" in s.l.drop:
            links = [s.link[j + 1] if x == s.p else link for x, link in zip(s.f.X, links)]
        for x, link in zip(s.f.X, links, strict=True):
            at, top = s.top[x]
            for k in range(j, at, -1):
                link = G("link", s.l.lid, s.D[x], k, link)
            if link != top:
                return False
        s.top = {x: (j, link) for x, link in zip(s.f.X, links)}
        return True

    def open(s, cms, total):
        assert s.stage == "shared"
        s.stage = "ended"
        assert cms[s.p] == s.cm
        s.tick()
        s.stage, s.cms, s.total = "opened", cms, total
        return s.op, s.lock(0, (), G("view", s.kid, 0, *cms, total.tobytes()))

    def commit(s, j):
        assert s.stage in ("opened", "finished") and 1 <= j <= s.r.L
        return s.r.enc(s.image(j))

    def finish(s, ops, links):
        assert s.stage == "opened" and (s.speaks or s.p in s.f.X or "voice" in s.l.drop), "role"
        s.stage, pads = "ended", [s.r.pad(s.kid, i, p, op) for p, (i, op) in enumerate(zip(s.D, ops))]
        assert len(pads) == len(s.D) and [x[0] for x in pads] == s.cms and s.links_pass(0, links), "links"
        s.t1 = power2round((s.total - s.r.unpack([x[1] for x in pads], 6, Q)) % Q)[0]
        s.pk, s.stage, s.last, s.answered, s.bound, s.ledger = pk_encode(s.r.rho, s.t1), "finished", 0, 0, None, np.zeros(128)
        return s.l.ids[s.i].sign(s.l.lid + bytes(s.D) + s.kid + s.pk + s.terms, b"helped/vouch") if s.p in s.f.X else None

    def reveal(s, j, S, total, msg, mu, app):
        assert s.stage == "finished" and s.last < j <= s.r.L, "number"
        assert s.l.rising(S) if s.r.form == "by request" else S == tuple(s.D[x] for x in s.f.X), "signers"
        if s.i in S:
            assert msg in app, "not approved"
            mu = message_rep(s.pk, msg)
        s.tick()
        s.last, s.v = j, s.l.view(s.kid, j, S, mu, G("sum", s.kid, j, total.tobytes()))
        s.bound = (j, mu, total, s.v)
        return s.lock(j, S, s.v)

    def answer(s, j, links, asked=None):
        assert s.stage == "finished" and s.bound and s.bound[0] == j, "no request"
        (_, mu, total, v), s.bound = s.bound, None
        "count" in s.l.drop or s.tick(0)
        assert s.links_pass(j, links), "links"
        s.c = c = s.r.pick(s.kid, j, v, links, total, mu)[3]
        e = np.abs(np.fft.ifft(c * np.exp(1j * np.pi * np.arange(256) / 256))[:128] * 256) ** 2 + 0.01
        assert (s.ledger + 2402 * (j - 1 - s.answered) + e <= s.r.B).all(), "budget"
        s.ledger, s.answered = s.ledger + e, s.answered + 1
        return s.r.reply(s.p, {g: s.sd[g] for g in (asked if asked and "voice" in s.l.drop else s.speaks)}, s.kid, j, c)


class Key:
    """The coordinator of one key. It counts the bytes that each place sends, and plays the places in bad with all that they hold.
    The source of a place in same repeats from key to key, and tops holds links L that the coordinator has seen."""
    def __init__(s, lst, D, name, bad=(), cheat=None, same=(), tops={}):
        s.l, s.r, s.f, s.D, s.bad, s.sent, s.keyed, s.stock, s.tops = lst, lst.row, lst.row.fam, D, set(bad), Counter(), Counter(), {}, tops
        s.runs = {i: Run(lst, i, D, b"terms", G("fresh", "" if i in same else name, i)) for i in D}
        got = [s.runs[i].invite() for i in D]
        led = {g: x for _, d in got for g, x in d.items()}
        s.us, s.dgs = [u for u, _ in got], [led[g][0] for g in range(len(s.f.groups))]
        shared = [s.runs[i].share(s.us, s.dgs, {g: led[g][1].get(i) for g in s.runs[i].own}) for i in D]
        s.kid, cms, s.bodies = s.runs[D[0]].kid, [c for c, _ in shared], [b for _, b in shared]
        total = s.r.unpack(s.bodies, 6, Q)
        early = {i: s.runs[i].open(cms, total) for i in D if not cheat or i in cheat[0]}
        total = cheat[1](s, early) if cheat else total
        opened = {i: early.get(i) or s.runs[i].open(cms, total) for i in D}
        links = s.links(0, {i: x[1] for i, x in opened.items()}, {i: ((), G("view", s.kid, 0, *cms, total.tobytes())) for i in D})
        s.ops, s.first = [opened[i][0] for i in D], links
        s.live = [i for i in D if s.runs[i].speaks or s.runs[i].p in s.f.X]
        true = [s.runs[D[x]].link[1] for x in s.f.X]  # a corrupt place tests no link, so the toy hands it links that pass
        vouch = {i: s.runs[i].finish(s.ops, true if i in s.bad else links) for i in s.live}
        s.pk, s.t1, s.signers = s.runs[s.live[0]].pk, s.runs[s.live[0]].t1, tuple(D[x] for x in s.f.X)
        assert lst.certified(D, s.kid, s.pk, b"terms", [vouch[i] for i in s.signers])
        for i, (u, d), (cm, body) in zip(D, got, shared):
            s.keyed[i] = len(u + cm + pack(body, 23) + opened[i][0] + b"".join(opened[i][1].values()) + (vouch.get(i) or b"")) + sum(32 + 32 * len(w) for _, w in d.values())
        s.seeds = {g: sd for i in s.bad & set(D) for g, sd in s.runs[i].sd.items()}

    def links(s, j, locks, views):
        """Strips each lock with the parts that were sent. Corrupt places give any part and any link."""
        out = []
        for x in s.f.X:
            i = s.D[x]
            if i in s.tops:
                out.append(s.l.down(i, s.tops[i], s.r.L, j))
                continue
            if i in s.bad or "link" not in locks.get(i, {}):
                out.append(s.runs[i].link[j + 1] if i in s.bad else bytes(64))
                continue
            S, v = views[i]
            parts = [s.l.part(s.kid, j, a, i, v) if a in s.bad else locks.get(a, {}).get(i, bytes(32)) for a in s.r.takes(x, j, s.D, S, s.l.drop)]
            out.append(xor(locks[i]["link"], G("lock", s.kid, j, i, xor(*parts))) if parts else locks[i]["link"])
        return out

    def ahead(s, count):
        """The helpers send their commitments and erase their runs."""
        for i in set(s.D) - set(s.live):
            for j in range(1, count + 1):
                if j % 32 == 1:
                    s.r.memo.clear()
                    s.r.images(s.runs[i].sd, s.kid, *range(j, min(j + 32, count + 1)))
                s.stock[i, j] = s.runs[i].commit(j).astype(np.int16)
                s.sent[i] += len(pack(s.stock[i, j], s.r.bw))
            del s.runs[i]

    def total(s, j):
        s.r.memo.clear()
        s.r.images({g: sd for run in s.runs.values() for g, sd in run.sd.items() if s.r.sends(g, run.p)}, s.kid, j)  # one pass for all, to save time
        got = [s.stock[i, j].astype(np.int64) if (i, j) in s.stock else s.runs[i].commit(j) for i in s.D]
        s.sent.update({i: len(pack(x, s.r.bw)) for i, x in zip(s.D, got) if (i, j) not in s.stock})
        return s.r.unpack(got, 6, s.r.W)

    def session(s, j, msg, S=None, app=None, told=None, asked=None):
        """One number. app gives what each application approves, and told what a place is shown in place of (S, msg). A refusal is passed over,
        and the coordinator makes a missing reply from corrupt seeds if it can. Gives True if a stock verifier accepts a signature on msg."""
        S, total, locks, views = S or s.signers, s.total(j), {}, {}
        sd, s.approvals, s.answers, s.why = G("sum", s.kid, j, total.tobytes()), 0, {}, set()
        for i in sorted((set(s.live) | set(S)) - s.bad):
            Si, m = (told or {}).get(i, (S, msg))
            try:
                a = app[i] if app else {msg}
                locks[i] = s.runs[i].reveal(j, Si, total, m, message_rep(s.pk, m), a) if i in s.D else s.l.approve(i, s.D, b"terms", s.us, s.dgs, s.pk, j, Si, sd, m, a)
                views[i] = (Si, s.l.view(s.kid, j, Si, message_rep(s.pk, m), sd))
                s.approvals += i in Si and m == msg
                s.sent[i] += sum(map(len, locks[i].values()))
            except AssertionError as e:
                s.why.add(str(e))
        return s.close(j, msg, S, total, s.links(j, locks, views), asked)

    def close(s, j, msg, S, total, links, asked=None):
        mu = message_rep(s.pk, msg)
        delta, w1, ct, c = s.r.pick(s.kid, j, s.l.view(s.kid, j, S, mu, G("sum", s.kid, j, total.tobytes())), links, total, mu)
        got = {}
        s.r.replies({g: sd for run in s.runs.values() for g, sd in run.sd.items()}, s.kid, j, c)  # one pass for all, to save time
        for i in s.live:
            run = s.runs[i]
            try:
                if i not in s.bad:
                    s.answers[i] = run.answer(j, links, (asked or {}).get(i))
                    s.sent[i] += len(s.answers[i]) if s.r.coded else len(pack(s.answers[i], s.r.bz))
                    assert (run.c == c).all(), "another challenge"
                    got[i] = s.answers[i]
            except AssertionError as e:
                s.why.add(str(e))
            if i not in got and all(g in s.seeds for g in run.speaks):
                got[i] = s.r.reply(run.p, {g: s.seeds[g] for g in run.speaks}, s.kid, j, c)
        if len(got) < len(s.live):
            return False
        z = sum(unrice(b, s.r.bz) for b in got.values()) if s.r.coded else centre(s.r.unpack([got[i] for i in s.D], 5, s.r.P), s.r.P)
        sig = finish_signature(s.r, s.t1, z + delta, w1, ct, c)
        return bool(sig and verifies(s.pk, msg, sig))


def forge(row, pk, s1, msg=b"forged"):
    """Anyone who holds a short first part of the key signs alone."""
    t1, mu = (np.frombuffer(pk[32:], np.uint8)[:, None] >> np.arange(8) & 1).reshape(-1, 10) @ (1 << np.arange(10)), message_rep(pk, msg)
    for k in range(60):
        y = rng(G("y", k)).integers(-200000, 200000, (5, 256))
        w1 = high_bits(intt(mat(row.A, ntt(y))))
        c = sample_in_ball(ct := challenge(mu, w1))
        sig = finish_signature(row, t1.reshape(6, 256), y + times(c, s1), w1, ct, c)
        if sig and verifies(pk, msg, sig):
            return True
    return False
