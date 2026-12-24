#!/usr/bin/env python3
"""Graupel under cloning: keys of 32 bytes on one input, and keys of 64 bytes. Figures and a toy for proofs/graupel-long-keys.md.

Run: python3 code/calc/security/graupel-long-keys.py
Part 1 gives chances, bytes and constants. Part 2 evaluates the quantum bounds with long keys, by the formulas of resets-lift-graupel.py.
Part 3 plays four searches on a toy of resharing and signing: a ring of degree 16, one prime for the shares, an ideal KEM, an ideal
evaluator, one attempt a batch and no ranked pick. The inputs that carry the searches hold the specified fields. Keys are cut to 20 bits
(40 for long keys), and in the last play the seeds of encapsulations to 20. Each play has controls that must not give the key.
"""
import copy
import hashlib
import importlib.util
import os
import random
from decimal import Decimal as Dc
from fractions import Fraction as Fr
from math import cosh, log, log2, sinh, sqrt

spec = importlib.util.spec_from_file_location("lift", os.path.join(os.path.dirname(os.path.abspath(__file__)), "resets-lift-graupel.py"))
lift = importlib.util.module_from_spec(spec); spec.loader.exec_module(lift)
two, lg, T, below = lift.two, lift.lg, lift.T, lift.below


def part1():
    print("== chances, bytes and constants")
    for name, m in (("no clone", 0), ("2^64 clones", 64), ("2^38 ciphertexts to one key", 38)):
        print("0.63 m t 2^-256 at t = 2^180, %s: 2^%.1f" % (name, log2(0.63) + m + 180 - 256))
    print("the same at 17 of 25, where a start makes nine honest ciphertexts: 2^%.1f" % (log2(0.63 / 9) + 38 + 180 - 256))
    print("eight searches at 17 of 25, with 2^180 calls in all and 2^64 clones: 2^%.1f" % (8 * (log2(0.63) + 64 + 177 - 256)))
    refuse = (two(0.115 - 60).exp() + two(-60)) * (1 - Dc("0.504802") * (-Dc("6.117467e-5")).exp() * (1 - two(-30))) ** (Dc(449) / 450) + two(-190)
    assert refuse < Dc("0.497")
    print("one attempt is refused with chance at most %.5f, so accepted with 0.503 or more" % refuse)
    both = (Dc("0.479") * Dc("0.503")) ** 2
    below("two challenges on one nonce both pass with chance %.4f or more; none of 512 blocks" % both, (1 - both) ** 512, -44)
    assert 128 * 2 * 49 * 4 < 8380417 // 2
    print("the product of a weight up to 128, a difference of challenges and s1 has size at most %d, under q/2" % (128 * 2 * 49 * 4))
    P = Dc(769)
    below("128 times the error on v, in units of the message", 128 * 256 * P ** 4 * two(-101.49), -48)
    below("the same on the lock", 128 * 2048 * (1 + P + P ** 2 + P ** 3 + 1) * 384 * Dc(960).sqrt() * (27 * two(-101.49) + 960 * two(-122.55) + two(-110.09)), -36)
    below("the same on z", 128 * 256 * 8380417 * two(-145.82), -107)
    for n in (5, 25, 128):
        old = 2082 + 1 + 322560 + 32 * n + 32 + 136 + 1 + 32
        print("a record at N = %d: %d bytes, and %d more (%.2f%%)" % (n, old, 32 * (n + 1), 3200 * (n + 1) / old))
    print("a key in KMAC's padded block of 136 bytes: %d bytes at 32, %d at 64" % (2 + 3 + 32, 2 + 3 + 64))
    longs = two(72) + 400 * two(64) + 8256 * two(64)
    below("long keys at Q_ct = 2^72, Q_run = 2^64 and 2^64 dealings", longs, 78)
    below("one call meets a long key in one of five steps, or a string of 64 bytes of a commitment", (5 * two(78) + two(64) + 1) * two(-512), -430)
    below("a noise of deviation 4.26 passes 64, on 2^24 coordinates; two of deviation 2.01 differ by 128", two(25) * (-Dc(63) ** 2 / (2 * Dc("4.26") ** 2)).exp() + two(25) * (-Dc(126) ** 2 / (4 * Dc("2.01") ** 2)).exp(), -130)
    for q in (128, 180):
        print("5 PRF priced by a search at Q_h = 2^%d: as specified 2^%.1f at 2^64 keys on one input, with long keys 2^%.1f"
              % (q, lg(5 * (two(q + 64) + two(127)) * two(-256)), lg(5 * (two(q - 256) + (two(q) * longs + longs ** 2 / 2) * two(-512)))))
    print("classical, under adaptive corruption, Q_h = 2^128: (b + 2) Q_h 2^-256 at b = 2^64 is 2^%.1f, and Q_h (2^-256 + 2^-430) is 2^%.1f"
          % (lg((two(64) + 2) * two(-128)), lg(two(128) * (two(-256) + two(-430)))))


def weak(d):
    """The factor on the root of the KEM term at depth 2^d."""
    ln = d * log(2)
    return 1 + min(j * sinh(ln / (2 * j)) / sqrt(cosh(ln / (2 * j))) for j in range(1, 200))


def keys(t, copies, ms, sh, rec, kem=False, kg=1):
    """falls_keys of the lift at T = 17, with ML-KEM priced at 4 u^2 for each slot if kem is set, and kg key generations."""
    mu, Kem = two(-256) / (1 - t.n * two(-256)), t.ct * 4 * t.u ** 2 if kem else Dc(0)
    A = 2 * t.Q * mu * (1 + Kem) / (1 - 8 * t.D * t.Q * mu)
    xk, E = Dc(weak(t.d)) * Kem.sqrt() + 4 * (t.D * A).sqrt(), (2 * (t.D * A).sqrt() + (2 * t.n * mu * (1 + Kem + 4 * t.D * A)).sqrt()) ** 2
    y = (t.run * two(-76.4)).exp() * 17 * kg * (two(-130.7) + two(-77.1).exp() * (two(-161.7) + two(-130.16) + t.hints(two(-130.9) + t.W())))
    if copies:
        n64 = t.ct + 8 * t.run
        x0, e0 = 2 * t.u * rec.sqrt() + 6 * t.r * (n64 * two(-512)).sqrt(), t.n * rec * two(-255) + 6 * t.n * n64 * two(-512)
    else:
        x0, e0 = Dc("2.01") * t.r * ((t.Qb + t.run) * two(-384)).sqrt(), Dc("2.01") * t.n * (t.Qb + t.run) * two(-384)
    e0 += Kem + E + t.ct * two(-174.7) + t.ct ** 2 * two(-255.9) + two(-375)
    x2 = xk + 2 * t.u * (ms.sqrt() + sh.sqrt() + 1) + t.open + t.sr
    e2 = (ms + sh + 1) * t.n * two(-255) + t.eopen + t.Qb ** 2 * two(-378.9) + two(-182.4) + (t.new + t.N(t.run * two(-512)) if copies else 0)
    return t.col + ((((y + e2).sqrt() + x2) ** 2 + e0).sqrt() + x0) ** 2


def part2():
    show = lambda x: "%6.1f" % lg(x) if x < 1 else "  void"
    rows, rs, s, one = ((64, 40), (64, 64), (96, 64), (128, 40), (128, 64)), two(22), two(-256), Dc(1)
    print("one use of the PRF under quantum queries, with long keys: %s" % ", ".join(show(T(Q, D).N(two(-256) + two(78 - 512)) + two(156 - 513)).strip() for Q, D in rows))
    print("== log2 of the quantum bounds under adaptive corruption, at the counts of Table 3 of the lift, T = 17, part (a); short, long")
    print("   Q    D | cloning, 2^64 keys under a name | the same with ML-KEM priced | 2^22 resharings among 25, no clone | priced at Q_ct = 2^32.9 | a dealer, cloning | long at Q_kg = 2^20")
    for Q, D in rows:
        t, r = T(Q, D), T(Q, D, ct=32.9)
        short, long_, moves = (True, two(64), one, two(64)), (True, two(64) * s, two(65) * s, two(65) * s), (2 * rs + 2, rs + 1, one)
        assert abs(lg(keys(t, *short) / t.falls_keys(17, True, ms=two(64), rec=two(64)))) < 1e-9 and lg(keys(t, *long_) / keys(t, True, s, s, s)) < 0.001
        e = t.n * (two(-255) + two(-511)) + t.eopen + two(-250.8) + t.new
        dealer = t.col + two(-130.9) + ((t.W() + e).sqrt() + 2 * t.u + 2 * t.r * s + t.open + t.sr) ** 2
        cells = [keys(t, *short), keys(t, *long_), keys(t, *short, kem=True), keys(t, *long_, kem=True), keys(t, False, *moves), keys(t, False, *(x * s for x in moves)),
                 keys(r, False, *moves, kem=True), keys(r, False, *(x * s for x in moves), kem=True), t.falls(True), dealer]
        print("%4d %4d | %s | %s" % (Q, D, " | ".join("%s %s" % (show(a), show(b)) for a, b in zip(cells[::2], cells[1::2])), show(keys(t, *long_, kg=two(20)))))
    print("with long keys, m_s, Q_sh and n_rec at their caps move no figure by 0.001 bit")


n, Q, q, P4 = 16, 2 ** 127 - 1, 8380417, 769 ** 4


class Refused(Exception):
    pass


def need(x):
    if not x:
        raise Refused


def xof(size, *parts):
    h = hashlib.shake_256()
    for p in parts:
        b = p if isinstance(p, bytes) else repr(p).encode()
        h.update(len(b).to_bytes(4, "little") + b)
    return h.digest(size)


def vals(count, M, *parts):
    s = xof(24 * count, *parts)
    return [int.from_bytes(s[24 * i:24 * i + 24], "little") % M for i in range(count)]


def mul(a, b, M):
    out = [0] * n
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[(i + j) % n] += x * y if i + j < n else -x * y
    return [x % M for x in out]


def weight(i, S, at=0):
    w = 1
    for j in S:
        if j != i:
            w = w * (at - j) * pow(i - j, -1, Q) % Q
    return w


def through(points, at):
    """The value at a point of the polynomials through the given points."""
    S = list(points)
    return [sum(weight(i, S, at) * points[i][k] for i in S) % Q for k in range(len(points[S[0]]))]


near = lambda y, M: (2 * y * M + Q) // (2 * Q)
noise = lambda bits, count, *parts: [bin(x).count("1") - bits // 2 for x in vals(count, 2 ** bits, *parts)]
centred = lambda x, M: (x + M // 2) % M - M // 2


class World:
    """The table, an ideal evaluator and an ideal KEM. Keys of pairs and of coins have the given number of bits."""
    def __init__(w, seed, bits, short=False):
        w.r, w.bits, w.kem, w.seed, w.short = random.Random(seed), bits, {}, seed, short
        w.ok, w.s = [w.r.randrange(-1, 2) for _ in range(n)], [w.r.randrange(-4, 5) for _ in range(n)]
        w.row, w.zero, w.A = w.enc([(Q // q) * x for x in w.s], "row"), w.enc([0] * n, "zero"), vals(n, q, "A", seed)

    def enc(w, phase, *name):
        c1 = vals(n, Q, "half", w.seed, *name)
        return [(p + e - x) % Q for p, e, x in zip(phase, noise(16, n, "error", w.seed, *name), mul(c1, w.ok, Q))], c1

    def key(w, *parts):
        return (int.from_bytes(xof(8, *parts), "little") % 2 ** w.bits).to_bytes(8, "little")

    def fresh(w, size=48):
        return w.r.randbytes(size)

    def encaps(w, ek, m):
        if w.short:
            m = (int.from_bytes(m, "little") % 2 ** 20).to_bytes(8, "little")
        w.kem[ek, xof(32, "ct", ek, m)] = xof(32, "ss", ek, m)
        return xof(32, "ct", ek, m), xof(32, "ss", ek, m)

    def decaps(w, dk, ct):
        return w.kem.get((xof(32, "ek", dk), ct)) or xof(32, "reject", dk, ct)

    def pair(w, a, b, tid, ab, ba, sab, sba):
        cts = (ab, ba) if a < b else (ba, ab)
        return bytes(x ^ y for x, y in zip(w.key(sab, "pair", a, b, tid, *cts), w.key(sba, "pair", b, a, tid, *cts)))

    def clear(w, coin, c):
        x = [v - 2 ** 17 for v in vals(n, 2 ** 18, "nonce", w.seed, coin)]
        E, r = vals(2, P4, "noise", w.seed, coin)
        return x, r, (E + r - 40 * sum(a * b for a, b in zip(x, mul(c, w.s, 2 ** 40)))) % P4

    def ct_x(w, coin):
        return w.enc([Q * v // q for v in w.clear(coin, [0] * n)[0]], "x", coin)

    def ct_v(w, coin, c):
        return w.enc([Q * w.clear(coin, c)[2] // P4] + [0] * (n - 1), "v", coin, c)

    def ct_lock(w, coin, c, v, owner):
        _, r, true = w.clear(coin, c)
        return w.enc([0] * n if v == true and (v - r) % P4 < P4 // 2 else vals(n, Q, "lock", w.seed, coin, c, v, owner), "lock", coin, c, v, owner)

    def ct_z(w, c):
        return mul(c, w.row[0], Q), mul(c, w.row[1], Q)


class Place:
    def __init__(p, w, i):
        p.i, p.dk, p.hk = i, w.fresh(), w.key(w.fresh())
        p.ek = xof(32, "ek", p.dk)


def deal(w, T, N):
    places = {i: Place(w, i) for i in range(1, N + 1)}
    pts = {0: [x % Q for x in w.ok], **{-d: vals(n, Q, w.fresh()) for d in range(1, T)}}
    keys = {(i, j): w.key(w.fresh()) for i in places for j in places if i < j}
    return places, {i: dict(i=i, T=T, kid=b"dealt", share=through(pts, i), ck=w.key(w.fresh()), keys={j: keys[min(i, j), max(i, j)] for j in places if j != i}) for i in places}


tag = lambda k, rid, a, b, name, sender, view: xof(32, k, "echo", rid, min(a, b), max(a, b), name, sender, view)


class Run:
    """One party in a resharing. Old parties keep their numbers, and new party i has the number 128 + i."""
    WEIGHTS = 4

    def __init__(r, w, request, place, fresh, record=None):
        r.w, r.req, r.p, r.rec, r.fresh = w, request, place, record, fresh
        S, r.T, new = request
        r.S, r.new, r.num = S, [128 + i for i in new], place.i if record else 128 + place.i
        r.eks = {**{j: S[j] for j in S}, **{128 + i: new[i] for i in new}}
        r.tid, r.secret = xof(64, "task", request), record["ck"] if record else place.hk
        r.peers = [x for x in (r.new if record else list(S) + r.new) if x != r.num]
        r.nonce = r.draw("nonce", 0, r.tid, 64)
        r.sent = {x: w.encaps(r.eks[x], r.draw("capsule", x, r.tid, 32)) for x in r.peers}

    def clone(r):
        return copy.deepcopy(r, {id(r.w): r.w})

    def draw(r, use, k, view, size):
        return xof(size, r.secret, "reshare-draw", r.num, r.fresh, use, k, view)

    def step2(r, nonces, cts):
        need(nonces[r.num] == r.nonce)
        r.rid = xof(64, "rid", r.tid, sorted(nonces.items()))
        r.k = {x: r.w.pair(r.num, x, r.tid, r.sent[x][0], cts[x], r.sent[x][1], r.w.decaps(r.p.dk, cts[x])) for x in r.peers}
        if r.rec:
            r.k.update({j: r.rec["keys"][j] for j in r.S if j != r.num})
        return {j: tag(r.k[j], r.rid, r.num, j, "joined", r.num, r.rid) for j in r.S if j != r.num}

    def stream(r, name, j, i):
        return vals(n + r.WEIGHTS, Q, r.k[i if r.rec else j], name, r.rid, j, i)

    def step3(r, tags):
        need(all(tags[x] == tag(r.k[x], r.rid, r.num, x, "joined", x, r.rid) for x in r.k))
        blinds = [int.from_bytes(r.draw("blinds", k, r.rid, 6), "little") for k in range(r.WEIGHTS)]
        pts = {0: [weight(r.num, r.S) * x % Q for x in r.rec["share"]] + blinds, **{i: r.stream("point", r.num, 128 + i) for i in range(1, r.T)}}
        return {x: (tag(r.k[x], r.rid, r.num, x, "dealt", r.num, r.rid),
                    None if x - 128 < r.T else [(a + b) % Q for a, b in zip(through(pts, x - 128), r.stream("pad", r.num, x))]) for x in r.new}

    def point(r, j, y):
        return r.stream("point", j, r.num) if y is None else [(a - b) % Q for a, b in zip(y, r.stream("pad", j, r.num))]

    def step4(r, dealt):
        need(all(dealt[j][0] == tag(r.k[j], r.rid, j, r.num, "dealt", j, r.rid) for j in r.S))
        r.sum = [sum(c) % Q for c in zip(*(r.point(j, dealt[j][1]) for j in r.S))]
        r.bytes = r.draw("weights", 0, r.rid, 64)
        return r.bytes

    def step5(r, listed):
        need(listed[r.num] == r.bytes)
        r.view = xof(64, "view", r.rid, sorted(listed.items()))
        return {x: tag(r.k[x], r.rid, r.num, x, "weights", r.num, r.view) for x in r.new if x != r.num}

    def step6(r, tags):
        need(all(tags[x] == tag(r.k[x], r.rid, r.num, x, "weights", x, r.view) for x in r.new if x != r.num))
        phase = [(a + b) % Q for a, b in zip(r.w.zero[0], mul(r.w.zero[1], r.sum[:n], Q))]
        r.listed = [(sum(a * b for a, b in zip(vals(n, 256, "weights", r.view, k), phase)) + r.sum[n + k]) % Q for k in range(r.WEIGHTS)]
        return r.listed

    def step7(r, lists):
        need(lists[r.num] == r.listed)
        first = {x - 128: lists[x] for x in r.new[:r.T]}
        need(all(through(first, x - 128) == lists[x] for x in r.new) and all(abs(centred(v, Q)) < 2 ** 56 for v in through(first, 0)))
        handle = xof(64, "handle", r.view, sorted(lists.items()))
        keys = {x - 128: r.w.key(r.k[x], "stored", r.rid, min(x, r.num), max(x, r.num)) for x in r.new if x != r.num}
        return dict(i=r.p.i, T=r.T, kid=handle, share=r.sum[:n], keys=keys, ck=r.w.key(r.p.hk, "coin-key", handle, xof(64, "record", r.sum[:n], sorted(keys.items()))))


def reshare(w, old, records, S, T, N):
    """A true run. Gives the new places, their records, each run as it stood after its first message, and all replies."""
    new = {i: Place(w, i) for i in range(1, N + 1)}
    req = ({j: old[j].ek for j in S}, T, {i: new[i].ek for i in new})
    runs = {**{j: Run(w, req, old[j], w.fresh(), records[j]) for j in S}, **{128 + i: Run(w, req, new[i], w.fresh()) for i in new}}
    early, turn = {x: r.clone() for x, r in runs.items()}, lambda out, x: {y: out[y][x] for y in out if x in out[y]}
    fresh = [x for x in runs if x > 128]
    log = dict(nonces={x: r.nonce for x, r in runs.items()}, cts={x: {y: runs[y].sent[x][0] for y in r.peers} for x, r in runs.items()})
    joined = {x: r.step2(log["nonces"], log["cts"][x]) for x, r in runs.items()}
    dealt = {j: runs[j].step3(turn(joined, j)) for j in S}
    log["dealt"] = {x: turn(dealt, x) for x in fresh}
    log["bytes"] = {x: runs[x].step4(log["dealt"][x]) for x in fresh}
    tags = {x: runs[x].step5(log["bytes"]) for x in fresh}
    log["tags"] = {x: turn(tags, x) for x in fresh}
    log["lists"] = {x: runs[x].step6(log["tags"][x]) for x in fresh}
    return new, {x - 128: runs[x].step7(log["lists"]) for x in fresh}, early, log


class Signer:
    """One batch with one attempt, from P1 to R3."""
    def __init__(s, w, rec, S, fresh):
        s.w, s.rec, s.S, s.fresh, s.i = w, rec, S, fresh, rec["i"]
        s.tid = xof(64, "task", rec["kid"], S)
        s.op = s.draw("coin", s.tid, 48)
        s.cm = xof(64, "commit-coin", s.tid, s.i, s.op)

    clone = Run.clone

    def draw(s, use, view, size):
        return xof(size, s.rec["ck"], "draw", s.i, s.fresh, use, view)

    def share(s, ct):
        mine = mul(ct[1], s.rec["share"], Q)
        return [(weight(s.i, s.S) * x + (a if s.i == min(s.S) else 0)) % Q for a, x in zip(ct[0], mine)]

    def p3(s, cms, ops):
        need(cms[s.i] == s.cm and all(xof(64, "commit-coin", s.tid, j, ops[j]) == cms[j] for j in s.S))
        s.coin = xof(64, "coin", s.tid, sorted(cms.items()), sorted(ops.items()))
        s.bid = xof(64, "batch", s.coin)
        s.y = [(near(x, q) + d - 8000) % q for x, d in zip(s.share(s.w.ct_x(s.coin)), vals(n, 16000, s.draw("y", s.bid, 32)))]
        s.opw = s.draw("opener", s.bid, 48)
        body = [(a + b) % q for a, b in zip(mul(s.w.A, s.y, q), pad(s.rec, s.S, "pad-w", s.bid, q, n))]
        return xof(64, "commit-w", s.bid, s.i, s.opw), [(near(x * Q // q, 2 ** 14) + u) % 2 ** 14 for x, u in zip(body, vals(n, 2 ** 14, "hide-w", s.bid, s.i, s.opw))]

    def r1(s, cms, bodies, mu):
        s.cms, s.bodies, s.mu = cms, bodies, mu
        s.view = xof(64, "opening-view", s.bid, sorted(cms.items()), bodies, mu)
        return bytes(a ^ b for a, b in zip(s.opw, gate(s.rec, s.S, s.view)))

    def r2(s, ops):
        need(ops[s.i] == s.opw and all(xof(64, "commit-w", s.bid, j, ops[j]) == s.cms[j] for j in s.S))
        s.view, s.c = xof(64, "view-openers", s.view, sorted(ops.items())), challenge(s.mu, s.bodies, s.bid, ops)
        ct, M = s.w.ct_v(s.coin, s.c), 256 * P4
        return (near(s.share(ct)[0], M) + noise(16, 1, s.draw("v", s.view, 32))[0] + pad(s.rec, s.S, "pad-v", s.view, M, 1)[0]) % M

    def r3(s, v):
        s.view = xof(64, "view-values", s.view, v)
        uk, M = [x % 16 for x in s.draw("unlock", s.view, n)], 256 * q
        lock = [(near(x, 2048) + e + 128 * u + p) % 2048 for x, e, u, p in zip(s.share(s.w.ct_lock(s.coin, s.c, v, s.i)),
                noise(72, n, s.draw("lock", s.view, 32)), uk, pad(s.rec, s.S, "pad-lock", s.view, 2048, n))]
        z = [(256 * y + near(x, M) + e + p + m) % M for y, x, e, p, m in zip(s.y, s.share(s.w.ct_z(s.c)), noise(16, n, s.draw("z", s.view, 32)),
             pad(s.rec, s.S, "pad-z", s.view, M, n), vals(n, M, "mask-z", s.bid, s.i, uk))]
        return lock, z


def pad(rec, S, label, view, M, count):
    i, out = rec["i"], [0] * count
    for j in S:
        if j != i:
            out = [(a + (b if i < j else -b)) % M for a, b in zip(out, vals(count, M, rec["keys"][j], label, min(i, j), max(i, j), view))]
    return out


def gate(rec, S, view):
    key = bytes(32)
    for j in S:
        if j != rec["i"]:
            key = bytes(a ^ b for a, b in zip(key, xof(32, rec["keys"][j], "view-key", min(j, rec["i"]), max(j, rec["i"]), view, rec["i"])))
    return xof(48, "view-mask", view, rec["i"], key)


def challenge(mu, bodies, bid, ops):
    w = [(b - sum(u)) % 2 ** 14 for b, u in zip(bodies, zip(*(vals(n, 2 ** 14, "hide-w", bid, j, ops[j]) for j in ops)))]
    r, c = random.Random(xof(32, "H", mu, [x >> 10 for x in w])), [0] * n
    for k in r.sample(range(n), 5):
        c[k] = r.choice((-1, 1))
    return c


def search(w, seen, t, at, bits=None):
    """Evaluates one input under t keys. seen maps a value to the clone that showed it."""
    for k in w.r.sample(range(2 ** (bits or w.bits)), t):
        k = k.to_bytes(8, "little")
        value = at(k)
        if value in seen:
            return seen[value], k
    return None


def solve(d, y):
    rows = [[Fr(x) for x in col] for col in zip(*(mul(d, [int(k == j) for k in range(n)], Q) for j in range(n)))]
    rows = [[Fr(centred(int(x), Q)) for x in row] + [Fr(b)] for row, b in zip(rows, y)]
    for k in range(n):
        p = next(i for i in range(k, n) if rows[i][k])
        rows[k], rows[p] = rows[p], rows[k]
        rows[k] = [x / rows[k][k] for x in rows[k]]
        rows = [row if i == k else [a - row[k] * b for a, b in zip(row, rows[k])] for i, row in enumerate(rows)]
    return [row[n] for row in rows]


def from_ok(w, ok):
    return [centred(near((a + b) % Q, q), q) for a, b in zip(w.row[0], mul(w.row[1], ok, Q))]


def neighbour(seed, bits, m, t, g=3, h=4):
    """Clones of the new party g take foreign ciphertexts at the place of h. The committee is 3 of 5 with two corrupt parties."""
    w = World(seed, bits)
    old, recs = deal(w, 2, 3)
    new, true, early, log = reshare(w, old, recs, [1, 2], 3, 5)
    C, G, H = [i for i in new if i not in (g, h)][:2], 128 + g, 128 + h
    clones = {}
    for _ in range(m):
        c = early[G].clone()
        c.step2(log["nonces"], {**log["cts"][G], H: w.encaps(new[g].ek, w.fresh(32))[0]})
        c.step4(log["dealt"][G])
        clones[c.step5(log["bytes"])[H]] = c
    hit = search(w, clones, t, lambda k: tag(k, c.rid, G, H, "weights", G, c.view))
    if not hit:
        return False
    c, k = hit
    c.step6({**log["tags"][G], H: tag(k, c.rid, G, H, "weights", H, c.view)})
    rec = c.step7(log["lists"])                                   # from here the play reads rec only through the steps of the signer
    S = sorted(C + [g, h])
    known = dict(i=g, keys={**{j: true[j]["keys"][g] for j in C}, h: w.key(k, "stored", c.rid, min(G, H), max(G, H))})
    rest, mu = through({0: [0] * n, **{j: true[j]["share"] for j in C}}, g), h // (h - g)
    kn = lambda ct: [(weight(g, S) * x + ((g == min(S)) - mu) * a) % Q for a, x in zip(ct[0], mul(ct[1], rest, Q))]
    for _ in range(40):
        s = Signer(w, rec, S, w.fresh())
        ops = {j: s.op if j == g else w.fresh() for j in S}
        cm, body = s.p3({j: xof(64, "commit-coin", s.tid, j, ops[j]) for j in S}, ops)
        mine = {j: w.fresh() for j in S if j != g}
        cms, got = {g: cm, **{j: xof(64, "commit-w", s.bid, j, mine[j]) for j in mine}}, []
        for _ in range(2):
            a, bodies = s.clone(), vals(n, 2 ** 14, w.fresh())
            masked = a.r1(cms, bodies, b"one message")
            ops = {**mine, g: bytes(x ^ y for x, y in zip(masked, gate(known, S, a.view)))}
            try:
                sent = a.r2(ops)
            except Refused:
                return False
            ch, M = challenge(b"one message", bodies, s.bid, ops), 256 * P4
            v = (sent - pad(known, S, "pad-v", a.view, M, 1)[0] - near(kn(w.ct_v(s.coin, ch))[0], M) + 128) % M // 256 * pow(mu, -1, P4) % P4
            lock, z = a.r3(v)
            uk = [(x - p - near(y, 2048) + 64) % 2048 // 128 for x, p, y in zip(lock, pad(known, S, "pad-lock", a.view, 2048, n), kn(w.ct_lock(s.coin, ch, v, g)))]
            M = 256 * q
            got.append((ch, [(x - p - u - near(y, M)) % M for x, p, u, y in zip(z, pad(known, S, "pad-z", a.view, M, n), vals(n, M, "mask-z", s.bid, g, uk), kn(w.ct_z(ch)))]))
        (c0, z0), (c1, z1) = got
        if c0 != c1:
            guess = solve([mu * (a - b) % Q for a, b in zip(c0, c1)], [centred(((a - b) % M + 128) // 256, q) for a, b in zip(z0, z1)])
            if all(x.denominator == 1 and abs(x) <= 4 for x in guess):
                return guess == w.s
    return False


def finish(w, run, S, shares, keys, cts, honest=()):
    """Plays parties toward an old party under the given keys, lets the honest new parties take steps 1 and 2, and reads the points."""
    nonces = {**{x: w.fresh(64) for x in list(S) + run.new}, run.num: run.nonce, **{h.num: h.nonce for h in honest}}
    run.step2(nonces, {**cts, **{h.num: h.sent[run.num][0] for h in honest}})
    tags = {x: tag(keys[x], run.rid, run.num, x, "joined", x, run.rid) for x in keys}
    for h in honest:
        tags[h.num] = h.step2(nonces, {x: run.sent[h.num][0] if x == run.num else w.encaps(h.p.ek, w.fresh(32))[0] for x in h.peers})[run.num]
    try:
        dealt = run.step3(tags)
    except Refused:
        return False
    read = lambda name, x: vals(n + run.WEIGHTS, Q, keys[x], name, run.rid, run.num, x)
    pts = {x - 128: read("point", x) if y is None else [(a - b) % Q for a, b in zip(y, read("pad", x))] for x, (_, y) in dealt.items() if x in keys}
    ok = [(a + sum(weight(j, S) * shares[j][k] for j in shares)) % Q for k, a in enumerate(through(dict(list(pts.items())[:run.T]), 0)[:n])]
    return from_ok(w, ok) == w.s


def records(seed, bits, m, t, known=True):
    """Clones of the new party 3 of 3 store one share with other keys toward the corrupt party 1, and start batches on one string."""
    w = World(seed, bits)
    old, recs = deal(w, 2, 3)
    new, true, early, log = reshare(w, old, recs, [1, 2], 3, 3)
    G, D, string, seen = 131, 129, w.fresh(), {}
    guess = string if known else w.fresh()
    for _ in range(m):
        c = early[G].clone()
        ct, ss = w.encaps(new[3].ek, w.fresh(32))
        c.step2(log["nonces"], {**log["cts"][G], D: ct})
        c.step4(log["dealt"][G]); c.step5(log["bytes"])
        k = w.pair(D, G, c.tid, ct, log["cts"][D][G], ss, w.decaps(new[1].dk, log["cts"][D][G]))
        c.step6({**log["tags"][G], D: tag(k, c.rid, G, D, "weights", D, c.view)})
        rec = c.step7(log["lists"])
        s = Signer(w, rec, [1, 2, 3], string)
        seen[s.op] = rec, w.key(k, "stored", c.rid, D, G)
    hit = search(w, seen, t, lambda k: xof(48, k, "draw", 3, guess, "coin", s.tid))
    if not hit:
        return False
    (rec, stored), ck = hit
    target = {i: Place(w, i) for i in (1, 2, 3)}                  # three honest places that never take a step
    run = Run(w, ({j: new[j].ek for j in (1, 2, 3)}, 2, {i: target[i].ek for i in target}), new[3], string, rec)
    keys, cts = {1: stored, 2: true[2]["keys"][3]}, {}
    for x in run.new:
        seed_x = xof(32, ck, "reshare-draw", 3, guess, "capsule", x, run.tid)
        cts[x], ss = w.encaps(new[3].ek, w.fresh(32))
        keys[x] = w.pair(3, x, run.tid, xof(32, "ct", run.eks[x], seed_x), cts[x], xof(32, "ss", run.eks[x], seed_x), ss)
    return finish(w, run, [1, 2, 3], {j: true[j]["share"] for j in (1, 2)}, keys, cts)


def true_ciphertexts(seed, bits, m, t, seeds=False):
    """m runs of the old party 2 of 2 toward a committee 2 of 3 with the corrupt party 1. Clones of the new party 2 take their ciphertexts
    on one list of nonces, or, with seeds, the search is on the seeds of these ciphertexts and party 2 takes no step."""
    w = World(seed, bits, short=seeds)
    old, recs = deal(w, 2, 2)
    new = {i: Place(w, i) for i in (1, 2, 3)}
    req = ({j: old[j].ek for j in old}, 2, {i: new[i].ek for i in new})
    g, seen = Run(w, req, new[2], w.fresh()), {}
    nonces, other = {x: g.nonce if x == 130 else w.fresh(64) for x in (1, 2, 129, 130, 131)}, w.encaps(new[2].ek, w.fresh(32))[0]
    for _ in range(m):
        run, c = Run(w, req, old[2], w.fresh(), recs[2]), g.clone()
        seen[run.sent[130][0] if seeds else c.step2(nonces, {1: other, 129: other, 131: other, 2: run.sent[130][0]})[2]] = run
    hit = search(w, seen, t, lambda k: xof(32, "ct", new[2].ek, k), 20) if seeds else search(w, seen, t, lambda k: tag(k, c.rid, 130, 2, "joined", 130, c.rid))
    if not hit:
        return False
    (run, k), (ct, ss), theirs = hit, w.encaps(old[2].ek, w.fresh(32)), g.sent[2][0]
    if seeds:
        theirs, mine = w.encaps(old[2].ek, w.fresh(32))
        k = w.pair(2, 130, run.tid, run.sent[130][0], theirs, xof(32, "ss", new[2].ek, k), mine)
    keys = {1: recs[1]["keys"][2], 130: k, 129: w.pair(2, 129, run.tid, run.sent[129][0], ct, w.decaps(new[1].dk, run.sent[129][0]), ss)}
    return finish(w, run, [1, 2], {1: recs[1]["share"]}, keys, {129: ct, 130: theirs}, [Run(w, req, new[3], w.fresh())])


def part3():
    print("== plays on a toy: runs that give s1, of 20, at t = 4,096 values tried")
    runs = lambda f, *a, **k: sum(f(seed, *a, **k) for seed in range(20))
    for name, f in (("a neighbour's key", neighbour), ("coin keys of records", records), ("keys on true ciphertexts", true_ciphertexts)):
        a, b, c = runs(f, 20, 256, 4096), runs(f, 20, 1, 4096), runs(f, 40, 256, 4096)
        print("%s: 256 processes, keys of 20 bits: %d; control, one process: %d; control, keys of 40 bits: %d" % (name, a, b, c))
        assert a >= 8 and b <= 1 and c == 0
    a, b = runs(true_ciphertexts, 40, 256, 4096, seeds=True), runs(true_ciphertexts, 40, 1, 4096, seeds=True)
    print("seeds of 20 bits beside keys of 40 bits: 256 processes: %d; control, one process: %d" % (a, b))
    assert a >= 8 and b <= 1
    a, b = runs(neighbour, 20, 256, 4096, g=4, h=3), runs(records, 20, 256, 4096, known=False)
    print("the neighbour below: %d; control, records on a string that repeats and is not known: %d" % (a, b))
    assert a >= 8 and b == 0
    w = World(0, 20)
    old, recs = deal(w, 2, 3)
    new, true, early, log = reshare(w, old, recs, [1, 2], 3, 5)
    sent = early[1].clone().step2(log["nonces"], log["cts"][1])
    print("an old party tags, before its test, toward: %s (old parties only)" % sorted(sent))
    assert all(x <= 128 for x in sent)


if __name__ == "__main__":
    part1(); part2(); part3()
