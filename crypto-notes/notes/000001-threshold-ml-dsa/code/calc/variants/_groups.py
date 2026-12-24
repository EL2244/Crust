"""Nilas on groups, step by step, for toys. Pair keys come from a dealer, and rounded normal draws stand for the sampler.
There is one list and one order of signers, so the labels leave out lid and S."""
import hashlib
from itertools import combinations

import numpy as np
from cryptography.hazmat.primitives.asymmetric import mldsa

from _fips204 import G1, G2, BETA, Q, centre, challenge, expand_a, high_bits, intt, mat, message_rep, ntt, pk_encode, power2round, sample_in_ball, sig_encode

A8 = [g for g in combinations(range(8), 4) if g[0] ^ g[1] ^ g[2] ^ g[3] == 0]  # each 5 of 8 hold one
B9 = [tuple(8 + int(x) for x in w) for w in """0124 0135 0148 0158 0167 0236 0238 0257 0268 0278 0347 0368 0378 0456 0458
0678 1237 1248 1256 1346 1358 1457 1678 2345 2368 2467 2578 3478 3567 4568""".split()]  # each 5 of 9 hold one
FAMILY44 = A8 + B9  # the leader of group number g is its member number g mod 4


def G(label, *xs, n=64):
    return hashlib.shake_256(b"".join(len(x).to_bytes(4, "little") + x for x in (label.encode(), *[x if isinstance(x, bytes) else repr(x).encode() for x in xs]))).digest(n)


xor = lambda *a: bytes(np.bitwise_xor.reduce([np.frombuffer(x, np.uint8) for x in a]))
rng = lambda b: np.random.default_rng(int.from_bytes(b, "little"))
mono = lambda e: (np.roll(np.eye(16, dtype=np.int64), e % 16, 0) * np.where(np.arange(16)[None] + e % 16 >= 16, -1, 1) * (-1) ** (e // 16 % 2))
times = lambda c, v: centre(intt(ntt(c) * ntt(v) % Q))
turn = lambda v, k: np.concatenate([-v[..., 256 - k:], v[..., :256 - k]], -1)


def inverse(a, p):
    if p == 65535:  # 3 * 5 * 17 * 257
        return sum(inverse(a, r) * (p // r * pow(p // r, -1, r)) for r in (3, 5, 17, 257)) % p
    n = len(a)
    a = np.concatenate([a % p, np.eye(n, dtype=np.int64)], 1)
    for i in range(n):
        r = i + np.flatnonzero(a[i:, i])[0]
        a[[i, r]] = a[[r, i]]
        a[i] = a[i] * pow(int(a[i, i]), -1, p) % p
        rest = np.arange(n) != i
        a[rest] = (a[rest] - a[rest, i:i + 1] * a[i]) % p
    return a[:, n:]


class Row:
    """Family, witnesses, packing and widths. Slot r of a row gets Y^(r p) times the share of place p, with Y = X^16."""
    def __init__(s, t, f, m, fam, wit, sig_s, sig_y, w, p, budget, radius):
        s.t, s.f, s.m, s.fam, s.wit, s.ss, s.sy, s.W, s.P, s.B, s.L, s.R = t, f, m, fam, wit, sig_s, sig_y, w, p, budget, budget // 49, radius
        s.D = np.block([[mono(r * i) for i in range(t)] for r in range(m)])
        cols = lambda g: np.concatenate([np.arange(16 * i, 16 * i + 16) for i in g])
        s.E = {mod: [inverse(s.D[:, cols(g)], mod) for g in fam] for mod in (Q, p)}
        s.A = expand_a(rho := G("rho", n=32)); s.rho, s.A1, s.memo = rho, intt(s.A[:, 0]), {}

    def grid(s, v):  # polynomials -> rows of m ring elements
        x = v.reshape(-1, 16, 16).transpose(0, 2, 1).reshape(-1, 16)
        return np.concatenate([x, np.zeros((-len(x) % s.m, 16), np.int64)]).reshape(-1, 16 * s.m)

    def pack(s, g, i, v, mod):
        k = s.fam[g].index(i)
        return (s.grid(v % mod)[:, None, :] * s.E[mod][g][None, 16 * k:16 * k + 16] % mod).sum(-1) % mod

    def unpack(s, shares, k, mod):
        x = (np.concatenate(shares, 1) @ s.D.T % mod).reshape(-1, 16)[:16 * k]
        return x.reshape(k, 16, 16).transpose(0, 2, 1).reshape(k, 256)

    image = lambda s, y: (intt(mat(s.A, ntt(y[:5]))) + y[5:]) % Q
    enc = lambda s, w: (2 * s.W * w + Q) // (2 * Q) % s.W
    dec = lambda s, x: (2 * Q * x + s.W) // (2 * s.W)
    draw = lambda s, b, sig: np.rint(rng(b).normal(0, sig, (11, 256))).astype(np.int64)
    pad = lambda s, kid, i, op: (G("share", kid, i, op), rng(G("pad", kid, i, op)).integers(0, Q, (-(-96 // s.m), 16)))

    lead = lambda s, g: s.fam[g][g % s.m]
    wrap = lambda s, key, a, l, u, g, drop: G("wrap", key, a, l, u, *[g] * ("wrap" not in drop), n=32)
    piece = lambda s, sd, kid, g, j, drop: s.draw(G("piece", sd, b"" if "kid" in drop else kid, g, j), s.sy if j else s.ss)

    def once(s, key, make):  # equal inputs give equal values, so the toy computes them once
        if key not in s.memo:
            s.memo[key] = make()
        return s.memo[key]

    def pick(s, kid, j, view, links, total, mu):
        return s.once((kid, j, view, *links), lambda: s._pick(kid, j, view, links, total, mu))

    def _pick(s, kid, j, view, links, total, mu):
        delta = rng(G("shift", kid, j, view, *links)).integers(-4, 5, (5, 256))
        w = (s.dec(total) + intt(mat(s.A, ntt(delta)))) % Q
        low = lambda x: np.abs(centre(x - high_bits(x) * 2 * G2))
        k = int(np.argmin([(np.maximum(0, s.R + low((w + turn(s.A1, k)) % Q) - G2).astype(float) ** 2).sum() for k in range(16)]))
        w1 = high_bits((w + turn(s.A1, k)) % Q)
        ct = challenge(mu, w1)
        delta[0, k] += 1
        return delta, w1, ct, sample_in_ball(ct)


class Run:
    """One party's memory for one key. drop names the rules that are switched off:
    pads (on key shares), wrap (it names the group), kid (in the label piece), lock (the pad on a link), hidden (links leave only at Open and Reveal),
    count (one link for each witness), links (each leads to the kept one), rise (its number is above the kept one), once (last < j in Reveal),
    burn (a Reveal drops the earlier request), witness (only witnesses vouch) and cache (Commit computes once for each number)."""
    def __init__(s, row, i, keys, ident, fresh, drop=()):
        s.r, s.i, s.K, s.id, s.drop, st = row, i, keys, ident, drop, G("draw", fresh, i)
        s.link = [G("end", st)]
        for j in range(row.L, -1, -1):
            s.link.insert(0, G("link", i, j, s.link[0]))  # link[j + 1] is the link of number j, link[0] the anchor
        s.u, s.op, s.own = s.link[0], G("op", st, n=48), [g for g, x in enumerate(row.fam) if i in x]
        s.led = {g: G("seed", st, g, n=32) for g in s.own if row.lead(g) == i}
        s.stage, s.last, s.answered, s.bound, s.ledger, s.made = "invited", 0, 0, {}, np.zeros(128), {}

    def invite(s):
        led = {g: (G("seed-id", s.u, g, sd, n=32), {l: xor(sd, s.r.wrap(s.K[l], s.i, l, s.u, g, s.drop)) for l in s.r.fam[g] if l != s.i}) for g, sd in s.led.items()}
        return s.u, led, s.link[-1] if "hidden" in s.drop else None

    def commit_key(s, terms, us, dgs, wraps):
        assert s.stage == "invited" and us[s.i] == s.u, "anchor"
        s.kid, s.terms, s.top, s.sd = G("key", terms, *us, *dgs), terms, {x: (-1, us[x]) for x in s.r.wit}, {}
        for g in s.own:
            lead = s.r.lead(g)
            s.sd[g] = s.led[g] if lead == s.i else xor(wraps[g], s.r.wrap(s.K[lead], lead, s.i, us[lead], g, s.drop))
            assert G("seed-id", us[lead], g, s.sd[g], n=32) == dgs[g], "seed"
        s.s = {g: s.r.piece(s.sd[g], s.kid, g, 0, s.drop) for g in s.own}
        s.cm, pad = s.r.pad(s.kid, s.i, s.op)
        s.stage = "committed"
        return s.cm, (sum(s.r.pack(g, s.i, s.r.image(s.s[g]), Q) for g in s.own) + pad * ("pads" not in s.drop)) % Q

    def lock(s, j, view):
        part = lambda a, x: G("part", s.K[a + x - s.i], s.kid, j, a, x, view, n=32)
        out = {x: part(s.i, x) for x in s.r.wit if x != s.i}
        if s.i in s.r.wit:
            pad = G("lock", s.kid, j, s.i, xor(*[part(a, s.i) for a in range(s.r.t) if a != s.i]))
            out["sealed"] = s.link[j + 1] if "lock" in s.drop else xor(s.link[j + 1], pad)
        return out

    def links_pass(s, j, links):
        if len(links) != len(s.r.wit) and "count" not in s.drop:
            return False
        for x, link in zip(s.r.wit, links):
            at, top = s.top[x]
            if j <= at and "rise" not in s.drop:
                return False
            for k in range(j, at, -1):
                link = G("link", x, k, link)
            if link != top and "links" not in s.drop:
                return False
        s.top = {x: (j, link) for x, link in zip(s.r.wit, links)}
        return True

    def open(s, cms, total):
        assert s.stage == "committed" and cms[s.i] == s.cm
        s.stage, s.cms, s.total = "opened", cms, total
        return s.op, s.lock(0, G("view", s.kid, 0, *cms, total.tobytes()))

    def finish(s, ops, links):
        pads = [s.r.pad(s.kid, i, op) for i, op in enumerate(ops)]
        assert s.stage == "opened" and [p[0] for p in pads] == s.cms and s.links_pass(0, links), "finish"
        t = (s.total - s.r.unpack([p[1] * ("pads" not in s.drop) for p in pads], 6, Q)) % Q
        s.t1, s.stage = power2round(t)[0], "finished"
        s.pk = pk_encode(s.r.rho, s.t1)
        return s.id.sign(bytes(range(s.r.t)) + s.kid + s.pk + s.terms, b"groups/vouch") if s.i in s.r.wit or "witness" in s.drop else None

    nonce = lambda s, g, j: s.r.piece(s.sd[g], s.kid, g, j, s.drop)

    def commit(s, j, fault=None):  # a fault (g, k) loses coefficient k of the nonce of group g in this computation
        assert s.stage in ("opened", "finished") and 1 <= j <= s.r.L
        if j not in s.made or "cache" in s.drop:
            image = {g: s.r.once((s.sd[g], s.kid, j, s.drop), lambda: s.r.image(s.nonce(g, j))) for g in s.own}
            if fault:
                y = s.nonce(fault[0], j)
                y.flat[fault[1]] = 0
                image[fault[0]] = s.r.image(y)
            s.made = {**s.made, j: s.r.enc(sum(s.r.pack(g, s.i, image[g], Q) for g in s.own) % Q)}
        return s.made[j]

    def reveal(s, j, total, msg):
        assert s.stage == "finished" and (j > s.last or "once" in s.drop) and 1 <= j <= s.r.L, "number"
        mu = message_rep(s.pk, msg)
        view = G("view", s.kid, j, mu, total.tobytes())
        s.bound = {**s.bound, j: (mu, total, view)} if "burn" in s.drop else {j: (mu, total, view)}
        s.last = j
        return s.lock(j, view)

    def answer(s, j, links):
        assert j in s.bound, "burnt"
        mu, total, view = s.bound.pop(j)
        assert s.links_pass(j, links), "links"
        s.c = c = s.r.pick(s.kid, j, view, links, total, mu)[3]
        e = np.abs(np.fft.ifft(c * np.exp(1j * np.pi * np.arange(256) / 256))[:128] * 256) ** 2 + 0.01
        assert (s.ledger + 2402 * (j - 1 - s.answered) + e <= s.r.B).all(), "budget"
        s.ledger, s.answered = s.ledger + e, s.answered + 1
        return sum(s.r.pack(g, s.i, s.r.once((s.sd[g], s.kid, j, s.drop, c.tobytes()), lambda: s.nonce(g, j)[:5] + times(c, s.s[g][:5])), s.r.P) for g in s.own) % s.r.P


def unseal(row, kid, j, locks, drop=()):
    if "lock" in drop:
        return [locks[x]["sealed"] for x in row.wit]
    return [xor(locks[x]["sealed"], G("lock", kid, j, x, xor(*[locks[a][x] for a in range(row.t) if a != x]))) for x in row.wit]


def combine(row, run, j, msg, total, links, shares):
    mu = message_rep(run.pk, msg)
    delta, w1, ct, c = row.pick(run.kid, j, G("view", run.kid, j, mu, total.tobytes()), links, total, mu)
    return finish_signature(row, run.t1, centre(row.unpack(shares, 5, row.P), row.P) + delta, w1, ct, c)


def finish_signature(row, t1, z, w1, ct, c):
    w = (intt(mat(row.A, ntt(z))) - times(c, t1 << 13)) % Q
    h = (high_bits(w) != w1).astype(np.int64)
    return sig_encode(ct, z, h) if np.abs(z).max() < G1 - BETA and h.sum() <= 55 else None


def certified(row, ids, places, stmt, vouches, drop=()):
    """The verifier's test of a certificate. ids holds the identity keys of the list, and vouches maps positions to signatures.
    drop may name distinct (places), length, and witness (the vouches are those of the witnesses, where else any f + 1 positions count)."""
    if "distinct" not in drop and len(set(places)) != row.t or "length" not in drop and len(places) != row.t:
        return False
    if not all(0 <= p < len(ids) for p in places) or not all(0 <= x < len(places) for x in vouches) or len(vouches) != row.f + 1 or "witness" not in drop and set(vouches) != set(row.wit):
        return False
    try:
        for x, v in vouches.items():
            ids[places[x]].public_key().verify(v, bytes(places) + stmt, b"groups/vouch")
        return True
    except Exception:
        return False


def verifies(pk, msg, sig):
    try:
        mldsa.MLDSA65PublicKey.from_public_bytes(pk).verify(sig, msg)
        return True
    except Exception:
        return False
