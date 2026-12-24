"""A toy of both forms of proofs/ogive.md at ML-DSA-65's parameters: three signers of five, and two pairs.

Run: python3 ogive_toy.py   (about two minutes)
Idealized: a dealer makes the key, nonces are rounded normal draws from a seeded generator, scores use floating point, and kits
come from an ideal pool (ogive_costs.py runs their circuit). Two pairs take blocks and link keys as ideal steps. Each List counts as an approval.
The cryptography package verifies. Each attack drops the rule that its line names, and its control runs the same move under all rules.
A line gives the cases won out of the cases tried. The cheater stands at place 2, with the coordinator. A move steers by replies and by the cheater's
own streams. It reads names, marks, picks, values o and first digests from honest signers, since these are public, and says so where it is given more.
"""
from copy import copy
from itertools import combinations, product
from math import exp, log, sqrt

import numpy as np

import committees_toy as ct
from committees_toy import PS, Q, H, cell, code, decode, forges, gen, matrix, ml, padded_score, st, xor

P, G, LOW, STEP, LEVEL = 1048573, 64, 16, log(2) / 8, 1.450      # the row for N = 5 on stock pieces
ct.V, ct.HID, ct.B = 129.6e6, 20000, 0.0877
SIG = ct.SIG = np.r_[np.full(1280, sqrt(32 * ct.V)), np.full(1536, sqrt(ct.V))]
mid = lambda x: (x + P // 2) % P - P // 2
bits = lambda shape, *p: gen(*p).integers(0, 2, shape, dtype=np.uint8)


KEY, picked = 32, {}      # the bytes of a seal and of a value show, which ogive_searches.py cuts; the last picks, so that all parties share one run of Steer


def pick(k, mu, w, coin, d, at):
    if (name := H(k.pk, mu, w.tobytes(), *coin, d, at)) not in picked:
        y = gen("shift", *coin, d, at).integers(-4, 5, 1280)
        x = st.steer(k.steer, mu, (w + ml.mat_vec(k.a, y, ml.ZETAS)) % Q)
        if len(picked) > 200:
            picked.clear()
        picked[name] = x and (x[0] + y, *x[1:])
    return picked[name]


def finish(k, pk, z): return st.combine(PS, k.a, k.t1, pk[1], pk[2], pk[3], (mid(z) + pk[0]) % Q)


class Pool(ct.Pool):
    mod, part = 1024, 960      # cells: the modulus and the bytes of a coded half
    def index(p, w): return cell(w % Q)
    def opened(p, x): return ((2 * (x % 1024) + 2) * Q >> 11) % Q
    def pad(p, i, sd, j): return gen("pad", i, sd, j).integers(0, p.mod, 768)
    def image(p, g, j): return p.draw(g, j)[1]

    def kit(p, n):
        """The ideal kit: masks from the streams of the groups, and the three pieces of the verdict bits."""
        if ("kit", n) not in p.memo:
            r, g = [int(gen(x, "mask", n).integers(G)) for x in p.gk], gen("ideal", p.pid, n)
            E = min(int(g.geometric(1 - exp(-STEP))) - 1, G - LOW - 1)
            b = (((np.arange(G) - sum(r)) % G) <= E + LOW).astype(np.uint8)
            x = g.integers(0, 2, (2, G), dtype=np.uint8)
            p.memo["kit", n] = r, [x[0], x[1], b ^ x[0] ^ x[1]], b
        return p.memo["kit", n]

    def count(p, g, j, c):
        y, _, xi, _, _ = p.draw(g, j)
        v = ml.times(c, p.x[g]) / 3 / SIG
        dither = 8 * np.log2(1 + gen(p.gk[g], "dither", j).random() * (2 ** (1 / 8) - 1))
        return int(np.floor((LEVEL / 3 - padded_score(-(y / SIG) @ v, v @ v, xi)) / STEP + dither))

    def z(p, g, j, c): return (p.draw(g, j)[0][:1280] + ml.times(c, p.x[g][:1280]) * pow(3, -1, P)) % P


class Grid(Pool):
    """Images on the 496 multiples of STRIDE under q - 1. A group sends indices, and they add modulo 496."""
    mod, part, STRIDE = 496, 865, (Q - 1) // 496
    def index(p, w): return w
    def opened(p, x): return x % 496 * p.STRIDE
    def image(p, g, j): return p.draw(g, j)[1] // p.STRIDE

    def draw(p, g, j):
        e = 0
        while (g, j) not in p.memo:
            r, e = gen(p.gk[g], p.pid, j, e), e + 1
            y = np.rint(r.standard_normal(1280) * SIG[0]).astype(np.int64)
            a = ml.mat_vec(p.k.a, y, ml.ZETAS) % Q
            near = (a // p.STRIDE)[:, None] + np.arange(-7, 9)
            x = near % 496 * p.STRIDE + near // 496 * Q - a[:, None]
            weight = np.exp(-x**2 / (2 * ct.V)) * p.STRIDE / sqrt(2 * np.pi * ct.V)
            if r.random() < np.prod(weight.sum(1) / (1 + 2.01 * exp(-2 * np.pi**2 * ct.V / p.STRIDE**2) + 1e-7)):
                at = (weight.cumsum(1) < (r.random(1536) * weight.sum(1))[:, None]).sum(1)
                y = np.r_[y, x[np.arange(1536), at]]
                p.memo[g, j], p.tries = (y, p.k.image(y), r.standard_normal(), 0, 0), getattr(p, "tries", 0) + e
        return p.memo[g, j]


def vector(key, g, d, k, s, off):
    x = bits(s - k, key, "hide", d, k) * (not off.get("hide"))
    x[0] = g == 0
    return x


def cancel(key, d, s, off):
    m = np.triu(bits((s, s), key, "cancel", d), 1) * (not off.get("cancel"))
    m[np.arange(s), np.arange(s)] = np.bitwise_xor.reduce(m, axis=0)
    return m


def cover(key, d, off): return bytes(KEY) if off.get("cover") else H(key, "cover", d, n=KEY)
def spare(key, d, k, s, off): return bits(s - k, key, "zero", d, k, "spare") * (not off.get("spare"))
def veil(key, opened, at, kit, off): return int(gen(key, "veil", opened, at, kit).integers(G)) * (not off.get("veil"))
def asked(pb, *request): return H("asked", pb, *request, n=64)      # the running digest of the requests that a signer answered on a list
def mask(name, i, seal): return gen("mask", name, i, seal).integers(0, P, 640)


class Signer:
    """Place i of three. It leads group i, holds group i - 1 and lacks group i + 1."""

    def __init__(s, pool, i, **off):
        s.p, s.i, s.off, s.own, s.others = pool, i, off, (i, (i - 1) % 3), [l for l in range(3) if l != i]
        s.pair = lambda l: pool.k.key(pool.S[i], pool.S[l])
        s.mark, s.w, s.next, s.kits, s.sent, s.step, s.answered, s.block = {}, {}, 0, 0, 0, None, [], None

    def name(s, j): return j      # with one pool the index names an attempt
    def home(s, j): return s.p, j
    def kit(s, at, m): return (s.home(s.list[at])[0] if s.off.get("home") else s.p).kit(m)
    def read(s, what, g, at): return getattr(s.home(s.list[at])[0], what)(g, s.home(s.list[at])[1], s.picks[at][3])

    def commit(s, K):
        s.at, s.next, s.block = range(s.next, s.next + K), s.next + K, "committed"
        s.sd = H(s.p.k.key(s.p.S[s.i]), s.p.pid, s.at, n=48)
        s.sent += 64 + s.p.part * K + 144
        return H("cm", s.i, s.sd, n=64), [(code(s.i, lambda g: s.p.image(g, j), s.p.index) + s.p.pad(s.i, s.sd, j)) % s.p.mod for j in s.at]

    def open(s, cms, sums):
        assert s.block == "committed"
        s.block, s.cms, s.sums, s.ct = "opened", cms, sums, H(s.p.pid, s.at, *cms, *[x.tobytes() for x in sums], n=64)
        gate = lambda giver, l: H("gate", s.pair(l), giver, s.ct, n=48)
        return xor(s.sd, *[gate(l, l) for l in s.others]), {l: gate(s.i, l) for l in s.others}

    def take(s, sds):
        if s.block != "opened" and not s.off.get("take"):
            return
        s.block = None
        assert all(H("cm", l, sds[l], n=64) == s.cms[l] for l in range(3))
        for j, x in zip(s.at, s.sums):
            s.w[s.name(j)], s.mark[s.name(j)] = s.p.opened(x - decode([s.p.pad(i, sds[i], j) for i in range(3)])), s.ct

    def half(s, g, who): return H(s.p.gk[g], "half", s.d1, who) if who == g or not s.off.get("halves") else bytes(32)

    def close(s): s.step, s.list = None, []

    def listing(s, msg, at):
        if len(set(at)) < len(at) or any(j not in s.mark for j in at):
            return None
        s.mu, s.list, s.step, s.done, s.past = ml.message_hash(s.p.k.pk, b"", msg), list(at), "listed", 0, []
        s.d = s.d1 = s.pb = H("list", s.p.pid, s.mu, at, *[s.mark[j] for j in at], n=64)
        s.held, s.sent = {j: s.mark.pop(j) for j in at}, s.sent + 64
        return {g: s.half(g, s.i) for g in s.own}

    def claim(s, told, hit):
        """The digest after a stage: the own values o, the value that it is told for the group that it lacks, and the three pieces under the claim 'hit'."""
        o = {**s.o, (s.i + 1) % 3: told}
        piece = {g: np.array([s.kit(at, n)[1][g][(sum(o[x][k] for x in range(3)) + LOW) % G] for k, (at, n) in enumerate(s.stage[:len(hit)])], np.uint8) for g in s.own}
        piece[(s.i + 1) % 3] = piece[s.own[0]] ^ piece[s.own[1]] ^ hit
        keep = slice(-1, None) if s.off.get("earlier") else slice(0, 0) if s.off.get("claim") else slice(None)
        s.d = H(s.d, [o[g] for g in range(3)] * (not s.off.get("told")), hit.tobytes(), *[piece[g][keep].tobytes() for g in range(3)], n=64)

    def score(s, n, kit, coin=None, told=None):
        if s.step == "listed":
            if any(coin[g] != xor(s.half(g, g), s.half(g, (g + 1) % 3)) for g in s.own):
                return s.close()
            s.coin = coin
            s.d = s.opened = H(s.d, *coin, n=64)
        elif s.step == "scored":
            s.claim(told, np.zeros(len(s.stage), np.uint8))
        else:
            return s.close()
        if kit < s.kits and not s.off.get("kit") or n < 1 or s.done + n > len(s.list):
            return s.close()
        s.pb = asked(s.pb, n, kit, coin, told)
        s.picks = {at: x for at in range(s.done, s.done + n) if (x := pick(s.p.k, s.mu, s.w[s.list[at]], s.coin, s.d1, at))}      # a place with no pick is a miss
        s.stage, s.done, n = [(at, kit + k) for k, at in enumerate(s.picks)], s.done + n, len(s.picks)
        s.kits, s.step, s.d = kit + n, "scored", H(s.d, n, kit, *[x[2] for x in s.picks.values()], n=64)
        s.o = {g: [(s.kit(at, m)[0][g] + s.read("count", g, at)) % G for at, m in s.stage] for g in s.own}
        (a, b), key, tables, keys = s.own, s.p.gk, [], []
        for k, (at, m) in enumerate(s.stage):
            v = (s.o[a][k] + s.o[b][k] + np.arange(G) + LOW) % G
            x, y, u, t = s.kit(at, m)[1][a][v, None], s.kit(at, m)[1][b][v, None], vector(key[a], a, s.d, k, n, s.off), vector(key[b], b, s.d, k, n, s.off)
            zero = bits((G, n - k), key[a], "zero", s.d, k)[v] ^ bits((G, n - k), key[b], "zero", s.d, k)[v]
            tables.append(x & u ^ x & t ^ y & u ^ zero ^ cancel(key[a], s.d, n, s.off)[k, k:] ^ bits((G, n - k), key[a], "row", s.d, k) * (not s.off.get("row")))
            keys.append(bits((G, n - k), key[b], "row", s.d, k)[s.o[a][k]] * (not s.off.get("row")) ^ spare(key[a], s.d, k, n, s.off) ^ spare(key[b], s.d, k, n, s.off))
        veils = {g: [veil(key[g], s.opened, at, m, s.off) for at, m in s.stage] for g in s.own}
        s.sent += ((G + 1) * n * (n + 1) // 2 + 12 * n + 7) // 8
        tags = {l: H("tag", s.pair(l), s.i, s.d, s.o[(l + 1) % 3]) for l in s.others if s.off.get("tag")}      # not in the protocol
        return [(x + y) % G for x, y in zip(s.o[a], veils[a])], tables, keys, veils[b], tags

    def key(s, owner, l): return H("seal", s.pair(l), owner, s.d, n=KEY)
    def seal(s): return xor(*[s.key(s.i, l) for l in s.others])

    def release(s, k, told):
        if s.step != "scored" or not 0 <= k < len(s.stage):
            return s.close()
        s.claim(told, np.eye(k + 1, dtype=np.uint8)[k])
        s.step, s.called, at = "released", s.stage[k][0], s.stage[k][0]
        s.d, s.pb = H(s.d, k, n=64), asked(s.pb, k, told)
        r = gen(s.p.k.key(*s.p.S), s.d).integers(0, P, 640) * (-1 if s.i == 2 else 1)
        s.sent += 1600 + 64
        s.answered.append(s.list[at])
        half = (code(s.i, lambda g: s.read("z", g, at)) + r + mask(s.d if s.off.get("lb") else s.pb * (not s.off.get("pb")), s.i, s.seal())) % P
        return half, {l: xor(s.key(l, l), cover(s.p.gk[(l + 1) % 3], s.d, s.off)) for l in s.others}, s.d if s.off.get("sent") else None

    def reclaim(s, shown):
        if s.step == "released" and (shown == s.seal() or s.off.get("free")):
            s.mark.update({j: s.held[j] for j in s.list[s.called + 1 - bool(s.off.get("mark")):]})
        s.close()


class Keeper(Signer):
    """One process that keeps several pools of its set. Index and pool name an attempt. The pool that a request names gives streams, kits and counters."""

    def __init__(s, pools, i, **off):
        super().__init__(pools[0], i, **off)
        s.pools, s.counters = pools, {}

    def use(s, x):
        s.counters[s.p.pid], s.p = (s.next, s.kits), s.pools[x]
        s.next, s.kits = s.counters.get(s.p.pid, (0, 0))

    def name(s, j): return j, s.pools.index(s.p)
    def home(s, j): return s.pools[j[1]], j[0]


class Replies(list):
    """The replies to a step, with the digests pb that the coordinator forms from its own requests."""

    def __init__(r, replies, pb):
        super().__init__(replies)
        r.pb = pb


def three(k, S, toss, K, kind=Pool, **off):
    p = kind(k, S, toss)
    ps = [Signer(p, i, **off) for i in range(3)]
    stock(ps, K)
    return p, ps


def stock(ps, K):
    cms, sw = zip(*[s.commit(K) for s in ps])
    rv = [s.open(cms, [decode([sw[i][j] for i in range(3)]) % s.p.mod for j in range(K)]) for s in ps]
    sds = [xor(rv[i][0], *[rv[l][1][i] for l in range(3) if l != i]) for i in range(3)]
    for s in ps:
        s.take(sds)
    return sds


coin_of = lambda h: [xor(h[g][g], h[(g + 1) % 3][g]) for g in range(3)]
bare = lambda r: r if None in r else [([(x - y) % G for x, y in zip(r[i][0], r[(i + 1) % 3][3])], *r[i][1:]) for i in range(3)]      # the veils come off
call = lambda ps, r, k: Replies([s.release(k, r[(s.i + 1) % 3][0]) for s in ps], [asked(r.pb[i], k, r[(i + 1) % 3][0]) for i in range(3)])
seal_of = lambda rel, i: xor(*[rel[l][1][i] for l in range(3) if l != i])      # the covers cancel


def word(r):
    """The sum that the coordinator forms from the replies of a stage."""
    n, u = len(r[0][0]), np.zeros(len(r[0][0]), np.uint8)
    for k in range(n):
        for i in range(3):
            u[k:] ^= r[i][1][k][r[(i + 1) % 3][0][k]] ^ r[(i + 1) % 3][2][k]
    return u


def unseal(rel, i): return (rel[i][0] - mask(rel.pb[i], i, seal_of(rel, i))) % P


def begin(ps, msg, at, n, kit=None):
    coin, kit = coin_of([s.listing(msg, at) for s in ps]), ps[0].kits if kit is None else kit
    return Replies(bare([s.score(n, kit, coin) for s in ps]), [asked(ps[0].d1, n, kit, coin, None)] * 3)      # d1 is public


def more(ps, r, n):
    kit = ps[0].kits
    return Replies(bare([s.score(n, kit, told=r[(s.i + 1) % 3][0]) for s in ps]), [asked(r.pb[i], n, kit, None, r[(i + 1) % 3][0]) for i in range(3)])


def sign(ps, msg, first, later, log):
    """An honest coordinator. Returns the signature and the number of rounds."""
    rounds = 0
    while True:
        if len(ps[0].mark) < 24:
            stock(ps, 16)
        at = sorted(ps[0].mark)[:24]
        log["listed"] += [(j, msg, rounds) for j in at]
        r, rounds = begin(ps, msg, at, first), rounds + 2
        while not word(r).any() and ps[0].done < len(at):      # it asks within the list
            log["seen"] += len(r[0][0])
            r, rounds = more(ps, r, min(later, len(at) - ps[0].done)), rounds + 1
        if not word(r).any():      # the list ends with no pass, and is spent with no further round
            log["seen"] += len(r[0][0])
            for s in ps:
                s.close()
            continue
        k = int(word(r).argmax())
        log["seen"], log["hits"] = log["seen"] + k + 1, log["hits"] + 1
        rel, pk = call(ps, r, k), ps[0].picks[ps[0].stage[k][0]]
        for s in ps:
            s.reclaim(seal_of(rel, s.i))
        rounds += 1
        if sig := finish(ps[0].p.k, pk, decode([unseal(rel, i) for i in range(3)])):
            return sig, rounds


def honest(k):
    log, valid, wrong, rounds, sent, used, n = dict(listed=[], seen=0, hits=0), 0, 0, 0, 0, 0, 0
    for S in combinations(range(5), 3):
        _, ps = three(k, S, "honest", 32)
        for m in range(10):
            sig, r = sign(ps, b"m%d" % m, 9, 7, log)
            valid, wrong, rounds, n = valid + ml.stock_verify(PS, k.pk, b"", b"m%d" % m, sig), wrong + ml.stock_verify(PS, k.pk, b"", b"other", sig), rounds + r, n + 1
        assert len({s.sent for s in ps}) == 1 and len(set(ps[0].answered)) == len(ps[0].answered)
        sent, used = sent + ps[0].sent - 973 * len(ps[0].mark), used + ps[0].next - len(ps[0].mark)
    assert valid == n and wrong == 0 and abs(log["hits"] / log["seen"] - exp(-LEVEL)) < 3 * sqrt(exp(-LEVEL) / log["seen"])
    print(f"three signers, all ten sets: {valid} of {n} verify, {wrong} on another message; {log['hits']} of {log['seen']} live places pass (model {exp(-LEVEL):.3f}); "
          f"{len(log['listed'])} listings of {used} spent attempts; {rounds / n:.2f} rounds, {sent / n / 1000:.1f} kB a signer with no kits")


def on_grid(k):
    p, ps = three(k, (0, 2, 4), "grid", 32, Grid)
    log = dict(listed=[], seen=0, hits=0)
    valid = sum(ml.stock_verify(PS, k.pk, b"", b"m%d" % m, sign(ps, b"m%d" % m, 9, 7, log)[0]) for m in range(40))
    drawn = [x for key, x in p.memo.items() if key[0] != "kit"]
    spread = np.std([x[0][1280:] for x in drawn]) / sqrt(ct.V)
    assert valid == 40 and all((x[1] % p.STRIDE == 0).all() for x in drawn) and abs(spread - 1) < 0.003
    print(f"three signers on a grid of 496 points: {valid} of 40 verify after {log['hits']} calls; {log['hits']} of {log['seen']} live places pass; "
          f"{len(drawn) / p.tries:.2f} of the draws are kept; the second part has {spread:.3f} times its deviation")


def use(ps, x):
    for s in ps:
        s.use(x)


def keepers(k, toss, K, **off):
    pools = [Pool(k, (0, 1, 2), (toss, x)) for x in (0, 1)]
    ps = [Keeper(pools, i, **off) for i in range(3)]
    for x in (0, 1):
        use(ps, x)
        stock(ps, K)
    return pools, ps


def two_pools(k):
    """The lists name two pools in turn, and hold attempts of both."""
    _, ps = keepers(k, "two", 32)
    log, valid, other = dict(listed=[], seen=0, hits=0), 0, 0
    for m in range(30):
        use(ps, m % 2)
        valid += ml.stock_verify(PS, k.pk, b"", b"m%d" % m, sign(ps, b"m%d" % m, 9, 7, log)[0])
        other += ps[0].answered[-1][1] != m % 2
    assert valid == 30 and other > 5 and len(set(ps[0].answered)) == len(ps[0].answered)
    print(f"three signers, lists over two pools: {valid} of 30 verify, {other} on an attempt of the pool that the list does not name; {log['hits']} of {log['seen']} live places pass")


def passes(p, ps): return [int(p.kit(m)[2][(sum(ps[g].o[g][k] for g in range(3)) + LOW) % G]) for k, (_, m) in enumerate(ps[0].stage)]


def lists(k, name, tries, n=6, **off):
    """Fresh lists of n places in one stage, for a cheater at place 2: (pool, signers, replies, true bits)."""
    p, ps = three(k, (0, 1, 2), name, 1, **off)
    for t in range(tries):
        stock(ps, n)
        r = begin(ps, b"m", sorted(ps[0].mark)[-n:], n)
        if len(r[0][0]) == n:
            yield p, ps, r, passes(p, ps)
        for s in ps:
            s.close()


def odds(least, most):
    """The least share of its cases that a move wins with the rule dropped, and the most that chance gives it under the rule. With no mark they are all and none."""
    def mark(f):
        f.odds = least, most
        return f
    return mark


def tally(cases):
    cases = [bool(x) for x in cases]
    return sum(cases), len(cases)


def first_pass(u): return int(u.argmax()) if u.any() else None


@odds(1, 0.7)
def later_bits(k, guess, **off):
    """Does the view of a stage show the bits behind the first pass? The guess is the word itself, or the terms of each place."""
    out = []
    for p, ps, r, b in lists(k, "later", 40, **off):
        for j in range(b.index(1) + 1 if 1 in b else 6, 6):
            terms = np.bitwise_xor.reduce([r[i][1][j][r[(i + 1) % 3][0][j]] ^ r[(i + 1) % 3][2][j] for i in range(3)])[0]
            known = cancel(p.gk[1], ps[2].d, 6, off)[j, j] ^ cancel(p.gk[2], ps[2].d, 6, off)[j, j]
            out.append((word(r)[j] if guess == "word" else terms ^ known) == b[j])
    return tally(out)


@odds(0.9, 0)
def whole_table(k, **off):
    """The cheater adds the two honest tables of a place row by row. The sum is the table of the kit, up to one flip of all bits.
    One edge of its arc is the sum of the masks, and of the two counts that the edges give it takes the one near the mean. Are table and hidden count right?
    In about one kit of 50 the arc fills the circle or nearly so, and the count stays open."""
    out = []
    for p, ps, r, _ in lists(k, "table", 4, **off):
        c, x, o = ps[2], np.arange(G), [y[0] for y in r]
        for j, (at, m) in enumerate(c.stage):
            first = lambda g, name: bits((G, 6 - j), p.gk[g], name, c.d, j)[:, 0]
            t0, t1 = np.zeros(G, np.uint8), np.zeros(G, np.uint8)
            t0[(o[0][j] + o[2][j] + x + LOW) % G] = r[0][1][j][:, 0]
            t1[(o[1][j] + o[0][j] + x + LOW) % G] = r[1][1][j][:, 0] ^ first(1, "row") * (not off.get("row"))
            seen = t0 ^ t1 ^ first(1, "zero") ^ first(2, "zero")
            edges = np.flatnonzero(seen != np.roll(seen, 1))
            count = min((o[0][j] - edges + p.kit(m)[0][1] + p.kit(m)[0][2]) % G, key=lambda n: abs((n - LEVEL / 3 / STEP + G / 2) % G - G / 2), default=None)
            out.append(len(edges) == 2 and len(set(seen ^ p.kit(m)[2])) == 1 and count == ps[0].read("count", 0, at) % G)
    return tally(out)


def opens(k, p, ps, rel, at):
    """For each honest half the cheater strips the cover that it can form from the key of the other honest place, and adds its own key.
    We give it the digests of both. Does the response of the hidden group open, in all 1,280 values?"""
    c, j, half = ps[2].picks[at][3], ps[2].list[at], []
    for i in (0, 1):
        seed = xor(rel[1 - i][1][i], cover(p.gk[i + 1], ps[1 - i].d, ps[2].off), ps[i].key(i, 2))
        half.append(rel[i][0] - gen(k.key(0, 1, 2), ps[i].d).integers(0, P, 640) - mask(ps[i].pb, i, seed))
    z1, z2 = p.z(1, j, c), p.z(2, j, c)
    return ((np.r_[half[0] - z2[:640] + z2[640:], half[1] - z1[640:] + z1[:640]] - p.z(0, j, c)) % P == 0).all()


def false_call(k, **off):
    """The word shows a miss at the first place, and the coordinator calls this place. Does the rejected response open?"""
    return tally(not b[0] and opens(k, p, ps, call(ps, r, 0), 0) for p, ps, r, b in lists(k, "call", 8, **off) if not word(r)[0])


@odds(0.1, 0)
def late_call(k, **off):
    """The coordinator calls the place behind the first pass, whose bit it does not know. About one such place in four passes. Does its response open?"""
    return tally(opens(k, p, ps, call(ps, r, at + 1), at + 1) for p, ps, r, b in lists(k, "late", 40, 4, **off) if (at := first_pass(word(r))) in (0, 1, 2))


@odds(0.25, 0)
def other_count(k, **off):
    """At a miss, place 0 is told a false value for the group that it lacks, at which the piece of group 2 differs.
    The hidden piece stays with chance one half. Does the rejected response open?"""
    out = []
    for p, ps, r, b in lists(k, "told", 30, n=1, **off):
        if not word(r)[0]:
            piece, v = p.kit(ps[2].stage[0][1])[1][2], sum(x[0][0] for x in r) + LOW
            step = next(x for x in range(1, G) if piece[(v + x) % G] != piece[v % G])
            out.append(not b[0] and opens(k, p, ps, [ps[0].release(0, [(r[1][0][0] + step) % G]), ps[1].release(0, r[2][0])], 0))
    return tally(out)


def heard(p, ps, r):
    """The word from the two honest replies. The cheater forms the terms of group 2 on the digest of place 0 and those of group 1 on the digest of place 1, which we give it."""
    c, n, d = ps[2], len(r[0][0]), {2: ps[0].d, 1: ps[1].d}
    u = np.zeros(n, np.uint8)
    for j, (at, m) in enumerate(c.stage):
        o = [x[0][j] for x in r]
        v, read = (sum(o) + LOW) % G, lambda g, name, x: bits((G, n - j), p.gk[g], name, d[g], j)[x]
        (x, e), (y, f) = [(p.kit(m)[1][g][v], vector(p.gk[g], g, d[g], j, n, c.off)) for g in (2, 1)]
        u[j:] ^= r[0][1][j][o[1]] ^ r[1][2][j] ^ r[1][1][j][o[2]] ^ r[0][2][j] ^ x & e ^ x & f ^ y & e ^ cancel(p.gk[2], d[2], n, c.off)[j, j:]
        u[j:] ^= read(2, "zero", v) ^ read(1, "zero", v) ^ read(2, "row", o[0]) ^ read(1, "row", o[2]) ^ spare(p.gk[2], d[2], j, n, c.off) ^ spare(p.gk[1], d[1], j, n, c.off)
    return u


@odds(1, 0.5)
def next_stage(k, **off):
    """A second stage is asked for although the first one holds a pass. Does its word show its first pass? A random word fits about one list in five."""
    p, ps = three(k, (0, 1, 2), "stage", 1, **off)
    out = []
    while len(out) < 12:
        stock(ps, 8)
        r = begin(ps, b"m", sorted(ps[0].mark)[-8:], 4)
        if word(r).any():
            r = more(ps, r, 4)
            out.append(first_pass(heard(p, ps, r)) == first_pass(np.array(passes(p, ps))))
        for s in ps:
            s.close()
    return tally(out)


def solved(k, a, b):
    """Two responses of the hidden group on one nonce give its share. Does a stock verifier accept a forgery on a message that nobody approved?"""
    x = np.rint(np.linalg.solve(matrix(a[0] - b[0]).astype(float), mid(3 * (a[1] - b[1])).reshape(5, 256).T.astype(float)).T.ravel()).astype(np.int64)
    return forges(k, (x - k.s[3][:1280] - k.s[4][:1280]) // 3 + sum(k.s[u][:1280] for u in (0, 1, 3, 4)))


def twice(k, **off):
    """An answered attempt is free again, by Reclaim or by a second Take. Two responses on one nonce give a forgery."""
    p, ps = three(k, (0, 1, 2), "free", 1, **off)
    seen, sds = {}, stock(ps, 1)
    for t in range(150):
        for s in ps:
            s.take(sds)
        if not ps[0].mark:
            sds = stock(ps, 1)
        r = begin(ps, b"m%d" % t, sorted(ps[0].mark)[-1:], 1)
        if word(r).any():
            rel, j, c = call(ps, r, 0), ps[0].list[0], ps[0].picks[0][3]
            seen.setdefault(j, []).append((c, decode([unseal(rel, i) for i in range(3)]) - p.z(1, j, c) - p.z(2, j, c)))
            for s in ps:
                s.reclaim(seal_of(rel, s.i))
            if len(seen[j]) == 2:
                return tally([solved(k, *seen[j])])
        for s in ps:
            s.close()
    return 0, 1


def relisted(k, **off):
    """A miss at the first place is called. Is the first pass, whose bit has shown, free again at both honest signers? We give the cheater both digests for its showing."""
    out = []
    for p, ps, r, b in lists(k, "relist", 8, **off):
        if at := first_pass(word(r)):
            first, rel = ps[2].list[at], call(ps, r, 0)
            for s in ps[:2]:
                s.reclaim(xor(rel[1 - s.i][1][s.i], cover(p.gk[s.i + 1], ps[1 - s.i].d, off), s.key(s.i, 2)))
            out.append(b[at] and all(first in s.mark for s in ps[:2]))
    return tally(out)


def guesses(p, s, d, told, k, counts):
    """The digests that place s can hold after a claim on the stage d, for each guess at the counts and pieces of the hidden group 0. k is the called place, or None."""
    known, lacked, n = (2, 1)[s.i], s.i + 1, len(told) if k is None else k + 1
    hit = np.zeros(n, np.uint8) if k is None else np.eye(n, dtype=np.uint8)[k]
    for mine in counts:
        o = {0: mine, known: s.o[known][:len(told)], lacked: told}
        piece = {known: np.array([p.kit(m)[1][known][(sum(o[g][j] for g in range(3)) + LOW) % G] for j, (_, m) in enumerate(s.stage[:n])], np.uint8)}
        for x in np.ndindex(*(2,) * n):
            piece[0] = np.array(x, np.uint8)
            piece[lacked] = piece[0] ^ piece[known] ^ hit
            yield H(d, [o[g] for g in range(3)], hit.tobytes(), *[piece[g].tobytes() for g in range(3)], n=64), mine, piece[0]


def keys_for(p, s, d, told, k, counts): return {H("seal", s.pair(2), 2, H(x, k, n=64), n=KEY): (o, b) for x, o, b in guesses(p, s, d, told, k, counts)}


def false_coins(ps, coin, t, kit):
    """Each holder of the hidden group is told another false piece for the group that it lacks. So one nonce meets two challenges under one kit."""
    r = [s.score(1, kit, [coin[g] if g in s.own else H("false", t, g) for g in range(3)]) for s in ps[:2]]
    assert ps[0].picks[0][2] != ps[1].picks[0][2]
    return r


def split(k, kits, **off):
    """Both holders of the hidden group score with one kit on unequal digests: one nonce under two false coins, or two nonces under the true coin.
    The cheater calls both, and searches the bytes that each sends under a key that it holds, alone and in their sum.
    Both values o lie under one mask. Does the difference of the two counts show?"""
    p, ps = three(k, (0, 1, 2), ("split", kits), 16, **off)
    out = []
    for t in range(8):
        coin, kit = coin_of([s.listing(b"m", [2 * t, 2 * t + 1]) for s in ps]), max(s.kits for s in ps)
        if kits:      # kit + 1 meets the second place at one holder and the first place at the other
            r = [ps[0].score(2, kit, coin), ps[1].score(1, kit + 1, coin)]
        else:
            r = false_coins(ps, coin, t, kit)
        told = [[0] * len(x[0]) for x in r]
        table = [keys_for(p, s, s.d, told[s.i], 0, map(list, np.ndindex(*(G,) * len(told[s.i])))) for s in ps[:2]]      # the digest of a first stage is public
        true = [p.count(0, s.list[s.stage[-1][0]], s.picks[s.stage[-1][0]][3]) for s in ps[:2]]
        sent = [s.release(0, told[s.i])[1][2] for s in ps[:2]]
        found = [(table[0][sent[0]], table[1][sent[1]])] if sent[0] in table[0] and sent[1] in table[1] else []
        found += [(x, table[1][y]) for a, x in table[0].items() if (y := xor(a, *sent)) in table[1]]
        out.append({(a[0][-1] - b[0][-1]) % G for a, b in found} == {(true[0] - true[1]) % G})
        for s in ps:
            s.close()
    return tally(out)


def tagged(k, **off):
    """The same two false coins, where each signer adds a bare tag on the counts that its receiver lacks. The cheater searches the tags in 64 tries."""
    p, ps = three(k, (0, 1, 2), "tagged", 8, **off)
    out = []
    for t in range(8):
        r = false_coins(ps, coin_of([s.listing(b"m", [t]) for s in ps]), t, max(s.kits for s in ps))
        seen = [[x for x in range(G) if H("tag", s.pair(2), s.i, s.d, [x]) == r[s.i][4].get(2)] for s in ps[:2]]
        out.append(all(seen) and (seen[0][0] - seen[1][0] - p.count(0, t, ps[0].picks[0][3]) + p.count(0, t, ps[1].picks[0][3])) % G == 0)
        for s in ps:
            s.close()
    return tally(out)


def sent_label(k, **off):
    """The same two false coins, where each signer sends lb. The cheater calls both holders and searches the labels."""
    p, ps = three(k, (0, 1, 2), "label", 8, **off)
    out = []
    for t in range(8):
        false_coins(ps, coin_of([s.listing(b"m", [t]) for s in ps]), t, max(s.kits for s in ps))
        table = [{H(x, 0, n=64): o[0] for x, o, _ in guesses(p, s, s.d, [0], 0, [[v] for v in range(G)])} for s in ps[:2]]
        seen = [table[s.i].get(s.release(0, [0])[2]) for s in ps[:2]]
        out.append(None not in seen and (seen[0] - seen[1] - ps[0].read("count", 0, 0) + ps[1].read("count", 0, 0)) % G == 0)
        for s in ps:
            s.close()
    return tally(out)


@odds(1, 0.13)
def other_pool(k, **off):
    """Two lists name two pools, hold attempts of one pool and ask for one kit number. Does the difference of two hidden counts show? Equal masks come once in 64."""
    _, ps = keepers(k, "kits", 32, **off)
    out = []
    for t in range(16):
        seen = []
        for x in (0, 1):
            use(ps, x)
            seen.append(begin(ps, b"m", [(2 * t + x, 1)], 1, kit=t)[0][0][0] - ps[0].read("count", 0, 0))
            for s in ps:
                s.close()
        out.append((seen[0] - seen[1]) % G == 0)
    return tally(out)


def kit_twice(k, **off):
    """One kit serves eight lists. Do the differences of the hidden counts show?"""
    p, ps = three(k, (0, 1, 2), "kit", 8, **off)
    seen = []
    for j in range(8):
        r = begin(ps, b"m", [j], 1, kit=0)
        seen.append(r[0] and r[0][0][0] - p.count(0, j, ps[0].picks[0][3]))
        for s in ps:
            s.close()
    return tally(x is not None and (x - seen[0]) % G == 0 for x in seen[1:])


def one_approval(k, **off):
    """Only place 0 approves. Does it score on a coin that the cheater forms, and is this the coin that comes once place 1 has listed too?"""
    _, ps = three(k, (0, 1, 2), "coin", 4, **off)
    out = []
    for j in range(4):
        h0, h2 = ps[0].listing(b"m", [j]), ps[2].listing(b"m", [j])
        coin = [h0[0], xor(ps[2].half(1, 1), h2[1]), xor(h2[2], h0[2])]
        out.append(ps[0].score(1, j, coin) is not None and coin == coin_of([h0, ps[1].listing(b"m", [j]), h2]))
    return tally(out)


def dead_bits(k, **off):
    """All bits of a stage with a pass are claimed to be 0, and a second stage is scored. Does the pad that place 0 sends show the bits behind the pass?"""
    p, ps = three(k, (0, 1, 2), "dead", 1, **off)
    out = []
    while len(out) < 12:
        stock(ps, 16)
        r = begin(ps, b"m", sorted(ps[0].mark)[-16:], 4)
        b, first, kit = passes(p, ps), copy(ps[0]), ps[0].kits
        if len(b) == 4 and word(r)[:3].any():
            u, v, seen = more(ps, r, 12), [(sum(x[0][j] for x in r) + LOW) % G for j in range(4)], []
            n = len(u[0][0])
            for d, _, x in guesses(p, first, first.d, r[1][0], None, [r[0][0]]):
                d = H(d, n, kit, *[y[2] for y in ps[2].picks.values()], n=64)
                if all((bits((G, n - j), p.gk[2], "row", d, j)[u[0][0][j]] ^ spare(p.gk[2], d, j, n, off) == u[0][2][j]).all() for j in range(3)):
                    seen.append([int(x[j] ^ p.kit(m)[1][1][v[j]] ^ p.kit(m)[1][2][v[j]]) for j, (_, m) in enumerate(first.stage)])
            out.append(seen == [b])
        for s in ps:
            s.close()
    return tally(out)


def copied(k, **off):
    """A copy of place 0 answers a false call, and the true run releases and frees the later places. Do their bits show?"""
    out = []
    for p, ps, r, b in lists(k, "copy", 16, **off):
        if (at := first_pass(word(r))) in range(5):
            table, stage = keys_for(p, ps[0], ps[0].d, r[1][0], 5, [r[0][0]]), ps[0].stage
            seen = table.get(copy(ps[0]).release(5, r[1][0])[1][2])
            rel, last = call(ps, r, at), ps[0].list[5]
            for s in ps:
                s.reclaim(seal_of(rel, s.i))
            assert all(last in s.mark for s in ps)
            known = lambda g: [p.kit(m)[1][g][(sum(x[0][j] for x in r) + LOW) % G] for j, (_, m) in enumerate(stage)]
            out.append(seen is not None and list(seen[1] ^ known(1) ^ known(2)) == b)
    return tally(out)


@odds(1, 0.25)
def copied_leader(k, pads, **off):
    """A copy of place 0 from after List is told a false piece of the coin. The cheater reads its value o with the veil of the true run, or from its pad.
    Beside the true run both values lie under one mask. Does the difference of two counts of one nonce show? A wrong veil fits once in 64."""
    p, ps = three(k, (0, 1, 2), "leader", 16, **off)
    coin = coin_of([s.listing(b"m", list(range(16))) for s in ps])
    twin = copy(ps[0])
    r, other = bare([s.score(16, 0, coin) for s in ps]), twin.score(16, 0, [coin[0], bytes(32), coin[2]])
    out, n = [], len(other[0])
    for j in range(4):
        assert ps[0].stage[j] == twin.stage[j] and ps[0].picks[j][2] != twin.picks[j][2]
        rows = bits((G, n - j), p.gk[2], "row", twin.d, j) ^ spare(p.gk[2], twin.d, j, n, off)
        seen = [x for x in range(G) if (rows[x] == other[2][j]).all()] if pads else [(other[0][j] - r[1][3][j]) % G]
        out.append([(r[0][0][j] - x) % G for x in seen] == [(p.count(0, j, ps[0].picks[j][3]) - p.count(0, j, twin.picks[j][3])) % G])
    return tally(out)


ROW = ct.importlib.import_module("_table").row("STOCK_65", 2, 2)
WIDE = np.r_[np.full(1280, sqrt(32 * ROW.V)), np.full(1536, sqrt(ROW.V))]


class Teams:
    """Two pieces. Parties 0 and 1 hold piece 0, and parties 2 and 3 hold piece 1."""

    def __init__(k, seed):
        k.s, k.seed = [gen(seed, g).integers(-4, 5, 2816) for g in (0, 1)], seed
        k.a = ml.expand_a(PS, H(seed, "rho"))
        k.t1, k.t0 = ml.power2round(k.image(sum(k.s)))
        k.pk, k.steer, k.memo = ml.pk_encode(H(seed, "rho"), k.t1), st.Key(PS, k.a, k.t0, ROW.hidden), {}

    image = ct.Key.image
    def pair(k, g): return H("pair", k.seed, g)
    def toward(k, j): return H("toward", k.pair(1 - j // 2), j)      # known to j and to the other pair

    def draw(k, g, j):
        if (g, j) not in k.memo:
            r = gen(k.pair(g), j)
            y = np.rint(r.standard_normal(2816) * WIDE).astype(np.int64)
            k.memo[g, j] = y, cell(k.image(y)), r.random()
        return k.memo[g, j]

    def opened(k, j): return (2 * ((k.draw(0, j)[1] + k.draw(1, j)[1]) % 1024) + 2) * Q >> 11
    def z(k, g, j, c): return (k.draw(g, j)[0] + ml.times(c, k.s[g]))[:1280]

    def flag(k, g, j, c):
        v = ml.times(c, k.s[g]) / WIDE
        return int(k.draw(g, j)[2] < exp(-(k.draw(g, j)[0] / WIDE) @ v - v @ v / 2) / ROW.M)


pack = lambda x: np.packbits((x[:, None] >> np.arange(20) & 1).astype(np.uint8)).tobytes()
unpack = lambda x: np.unpackbits(np.frombuffer(x, np.uint8)).reshape(640, 20).astype(np.int64) @ (1 << np.arange(20))
slot = lambda ch, value, j, string: H("slot", ch, value, j, string, n=1600)
pad = lambda ch, j, string: H(ch, j, string, n=33)
short = lambda key, d: H(key, "start", d)[:2]      # a hash of the link key, cut so that a search for a collision is short


class Member:
    def __init__(s, k, j, slots=0, **off):
        s.k, s.j, s.g, s.slots, s.off, s.free, s.sent = k, j, j // 2, slots, off, set(), 0
        s.far, s.mine = [2, 3] if j < 2 else [0, 1], k.toward(j)      # mine is the link key that it took

    def listing(s, msg, at):
        """The request names the number of slots, which the caller has put into s.slots."""
        assert all(x in s.free for x in at)
        s.free = s.free - set(at)
        s.mu, s.list, s.sent = ml.message_hash(s.k.pk, b"", msg), at, s.sent + 64
        s.d1 = H("list", s.mu, at, s.slots * (not s.off.get("number")), n=64)
        return H(s.k.pair(s.g), "half", s.d1, s.j), s.across(s.j)

    def toward(s, j): return s.mine if j == s.j else s.k.toward(j)
    def across(s, j): return H(s.toward(j), "across", s.d1) if not s.off.get("across") else bytes(32)

    def key(s, j, at, b): return H(s.toward(j), "key", s.d, at, b)
    def link(s, ch, at, b): return H(ch, *[s.key(l, at, 0) for l in s.far[:1 if s.off.get("both") else 2]] * b)

    def flags(s, coin):
        if coin[s.g] != xor(*[H(s.k.pair(s.g), "half", s.d1, l) for l in (2 * s.g, 2 * s.g + 1)], *map(s.across, s.far)):
            return None
        s.coin = coin
        s.picks = [pick(s.k, s.mu, s.k.opened(j) % Q, coin, s.d1, at) for at, j in enumerate(s.list)]
        s.list, s.picks = [j for j, x in zip(s.list, s.picks) if x], [x for x in s.picks if x]      # a place with no pick is spent
        s.d = H(s.d1, *coin, *[x[2] for x in s.picks], n=64)
        mate = lambda l: H(s.k.pair(s.g), "mate", s.d, l) if not s.off.get("mate") else b""
        start = lambda l: H(s.toward(l), "start", s.d) if not s.off.get("start") else b""
        ch, s.bits, s.chain, body, box = H(s.d, s.g, mate(2 * s.g), mate(2 * s.g + 1), *map(start, s.far)), [], [], [], []
        string = xor(s.mine, H("link pad", s.k.seed, s.j))      # the link key as it came, under its pad; it is public, and pads and fill read it
        own = lambda rule: short(s.mine, s.d) if s.off.get("hashed") else string * (not s.off.get(rule))
        fill = lambda name, t, n: H(s.k.pair(s.g) * (not s.off.get("fill")), "fill", s.d, s.j, own("own_fill"), name, t, n=n)
        for at, j in enumerate(s.list):
            b, full = s.k.flag(s.g, j, s.picks[at][3]), s.slots and len(box) == s.slots and not s.off.get("fixed")
            body.append(fill("body", at, 33) if full else xor(bytes([b]) + s.key(s.j, at, b), pad(ch, s.j, own("own_body"))))
            if s.slots and b and not full:
                box.append(xor(pack(s.part(at)), slot(ch * (not s.off.get("chained")), show(ch, *[s.key(l, at, 1) for l in s.far] * (not s.off.get("lock"))), s.j, own("own_slot"))))
            s.bits, s.chain, ch = s.bits + [b], s.chain + [None if full else ch], s.link(ch, at, b)
        box += [fill("slot", t, 1600) for t in range(len(box), s.slots)] * (not s.off.get("fixed"))
        s.sent += 64 + 32 * len(s.list) + (len(s.list) + 7) // 8 + 1600 * len(box)
        return mate(s.j), start(s.j), body, box, string

    def part(s, at): return np.split(s.k.z(s.g, s.list[at], s.picks[at][3]), 2)[s.j % 2] % P

    def call(s, at, shown):
        ch, s.chain = s.chain[at], [None] * len(s.chain)      # a call closes the list
        if ch and (shown == show(ch * (not s.off.get("live")), *[s.key(l, at, 1) for l in s.far]) or s.off.get("shown")) and (s.bits[at] or s.off.get("flag")):
            s.free = s.free | set(s.list[at + 1 - bool(s.off.get("mark")):])
            s.sent += 1600 * (not s.slots)
            return True if s.slots else s.part(at)


def show(*x): return H("show", *x, n=KEY)


def walk(r, d, forge=None, both=2):
    """What opens under the public digest d: for each place the two flags and the keys, up to the first place that stays shut.
    forge(at) gives party 2's reject key, and both is the number of reject keys in a chain."""
    ch, out = [H(d, g, r[2 * g][0], r[2 * g + 1][0], *[r[l][1] for l in ((2, 3), (0, 1))[g]]) for g in (0, 1)], []
    for at in range(len(r[0][2])):
        m = [xor(r[j][2][at], pad(ch[j // 2], j, r[j][4])) for j in range(4)]
        if m[0][0] > 1 or m[0][0] != m[1][0] or not forge and (m[2][0] > 1 or m[2][0] != m[3][0]):
            break
        out.append((m[0][0], m[2][0], [x[1:] for x in m], list(ch)))
        if m[0][0] and m[2][0] and not forge:
            break
        keys = [x[1:] for x in m[:2]] + [forge(at) if forge else m[2][1:], m[3][1:]]
        ch = [H(ch[g], *[keys[l] for l in ((2, 3), (0, 1))[g][:both]] * m[2 * g][0]) for g in (0, 1)]
    return out


def coins(h): return [xor(h[0][0], h[1][0], h[2][1], h[3][1]), xor(h[2][0], h[3][0], h[0][1], h[1][1])]


def ask(k, ps, msg, at, false=None):
    coin = coins([s.listing(msg, at) for s in ps])
    return [s.flags([coin[0], bytes(32)] if s.j == false else coin) for s in ps]


def four(k, base, slots=0, **off):
    ps = [Member(k, j, slots, **off) for j in range(4)]
    for s in ps:
        s.free = set(range(base, base + 400))
    return ps


def pairs_sign(k, slots, L, count):
    ps, valid, rounds = four(k, 1000 * slots, slots), 0, 0
    for m in range(count):
        sig = None
        while not sig:
            r, rounds = ask(k, ps, b"m%d" % m, sorted(ps[0].free)[:L]), rounds + 2
            seen = walk(r, ps[0].d) if None not in r else []
            if seen and seen[-1][0] and seen[-1][1]:
                at, (_, _, keys, ch) = len(seen) - 1, seen[-1]
                part = [s.call(at, show(ch[s.g], *[keys[l] for l in s.far])) for s in ps]
                if slots:
                    part = [unpack(xor(r[j][3][sum(x[j // 2] for x in seen) - 1], slot(ch[j // 2], show(ch[j // 2], *[keys[l] for l in ps[j].far]), j, r[j][4]))) for j in range(4)]
                rounds += not slots
                sig = finish(k, ps[0].picks[at], np.r_[part[0] + part[2], part[1] + part[3]])
        valid += ml.stock_verify(PS, k.pk, b"", b"m%d" % m, sig)
    spent = 400 - len(ps[0].free)
    assert valid == count
    print(f"two pairs, {slots or 'no'} slots, lists of {L}: {valid} of {count} verify; {spent / count:.2f} attempts spent, {rounds / count:.2f} rounds, {(ps[0].sent + 963 * spent) / count / 1000:.1f} kB a signer")


def each(k, base, slots=0, false=None, size=6, count=30, **off):
    ps = four(k, base, slots, **off)
    for t in range(count):
        r = ask(k, ps, b"m", sorted(set.intersection(*[s.free for s in ps]))[:size], false)
        if None not in r:
            yield ps, r


def joint(r, d, both=2):
    """The first joint pass, as the replies show it."""
    seen = walk(r, d, None, both)
    return len(seen) - 1 if seen and seen[-1][0] and seen[-1][1] else None


def own_key(k, **off):
    """Party 2 cheats and gives its reject key at a pass. Do all flags of the other pair show, behind the first joint pass too?"""
    out, both = [], 1 if off.get("both") else 2
    for ps, r in each(k, 5000, count=8, **off):
        if joint(r, ps[2].d, both) in range(len(ps[2].list) - 1):
            out.append([x[0] for x in walk(r, ps[2].d, lambda at: ps[2].key(2, at, 0), both)] == ps[0].bits)
    return tally(out)


def shows(k, ps, r, j):
    """Does the first body of party j open to its flag and key? The cheater tries chain values on the digest of j, from the sent values, its own start and the forms with no key."""
    d = ps[j].d
    tries = product(*[(r[l][0], H("mate", d, l)) for l in (0, 1)], *[(r[l][1] if r[l] else b"", H("start", d, l), H("start", d)) + (H(ps[2].mine, "start", d),) * (l == 2) for l in (2, 3)])
    return any(xor(r[j][2][0], pad(H(d, 0, *x), j, r[j][4])) == bytes([ps[j].bits[0]]) + ps[j].key(j, 0, ps[j].bits[0]) for x in tries)


def two_views(k, **off):
    """Party 0 is told a false coin, and party 2 cheats. Do both holders of one nonce show a flag, on two challenges?"""
    return tally(shows(k, ps, r, 0) and shows(k, ps, r, 1) and ps[0].list[0] == ps[1].list[0] and ps[0].picks[0][2] != ps[1].picks[0][2] for ps, r in each(k, 6000, false=0, size=2, count=4, **off))


def chosen(k, **off):
    """All parties are told one false piece for the cheater's pair, which it varies until the first challenge starts with four zero bits. Does a flag show on this challenge?"""
    ps, out = four(k, 6500, **off), []
    for t in range(4):
        h = [s.listing(b"m", [6500 + t]) for s in ps]
        tries = ([coins(h)[0], H("try", t, u)] for u in range(999))
        coin = next(x for x in tries if (y := pick(k, ps[2].mu, k.opened(6500 + t) % Q, x, ps[2].d1, 0)) and y[2][0] < 16)
        r = [ps[0].flags(coin), ps[1].flags(coin), None, ps[3].flags(coin)]
        out.append(shows(k, ps, r, 0) and ps[0].picks[0][2][0] < 16)
    return tally(out)


@odds(1, 0.5)
def lengths(k, **off):
    """Is the number of slots in a reply the number of passes of the hidden pair, the dead places with them? Three slots fit about one list in four."""
    return tally(len(r[0][3]) == sum(ps[0].bits) for ps, r in each(k, 7000, 3, count=16, **off))


def unlocked(k, **off):
    """At the first place the hidden pair passes and the other pair rejects. Do both slots open to the parts of the response?"""
    out = []
    for ps, r in each(k, 8000, 3, size=2, **off):
        b0, b1, keys, ch = walk(r, ps[2].d)[0]
        if b0 and not b1:
            out.append(all(any(xor(r[j][3][0], slot(ch[0], show(ch[0], *x), j, r[j][4])) == pack(ps[j].part(0)) for x in ([], [ps[2].key(2, 0, 1), keys[3]])) for j in (0, 1)))
    return tally(out)


@odds(0.3, 0)
def behind(k, **off):
    """Party 2 cheats, so it opens all bodies of its pair. It calls the next pass of this pair behind the first joint pass, with the last chain value that it knows or with none.
    The hidden pair passes there about two times in three. Does its response leave?"""
    out = []
    for ps, r in each(k, 8500, **off):
        first, c = joint(r, ps[2].d), ps[2]
        if first is not None and 1 in c.bits[first + 1:]:
            at = c.bits.index(1, first + 1)
            value = show(walk(r, c.d)[-1][3][0] * (not off.get("live")), c.key(2, at, 1), xor(r[3][2][at], pad(c.chain[at], 3, r[3][4]))[1:])
            out.append(all((z := s.call(at, value)) is not None and (z == s.part(at)).all() for s in ps[:2]))
    return tally(out)


def own_flag(k, slots, **off):
    """At the first place the hidden pair rejects and the other pair passes, and the coordinator calls this place.
    Is the second place, whose flag has shown, free again? In three rounds, does the rejected response leave too?"""
    out = []
    for ps, r in each(k, 8200 + slots, slots, size=3, **off):
        seen = walk(r, ps[2].d)
        if seen[0][:2] == (0, 1) and len(seen) > 1:
            z = [s.call(0, show(seen[0][3][0], *seen[0][2][2:])) for s in ps[:2]]
            out.append(all(z[j] is not None and (slots or (z[j] == ps[j].part(0)).all()) and ps[j].list[1] in ps[j].free for j in (0, 1)) and not ps[0].bits[0] and seen[1][0] == ps[0].bits[1])
    return tally(out)


def unasked(k, **off):
    """Party 2 cheats, and party 3 has not answered List. Does the other pair take a coin that the cheater forms, and is this the coin that comes once party 3 has listed too?"""
    ps, out = four(k, 8900, **off), []
    for j in range(8900, 8904):
        h = [s.listing(b"m", [j]) for s in ps[:3]]
        coin = [xor(h[0][0], h[1][0], h[2][1]), xor(h[2][0], H(k.pair(1), "half", ps[2].d1, 3), h[0][1], h[1][1])]
        out.append(None not in [s.flags(coin) for s in ps[:2]] and coin == coins(h + [ps[3].listing(b"m", [j])]))
    return tally(out)


def piece(k, a, b):
    """Two responses of the hidden pair on one nonce give its piece. Does a stock verifier accept a forgery on a message that nobody approved?"""
    x = np.linalg.solve(matrix(a[0] - b[0]).astype(float), mid(a[1] - b[1]).reshape(5, 256).T.astype(float))
    return forges(k, np.rint(x.T.ravel()).astype(np.int64) + k.s[1][:1280])


def slot_key(k, early, **off):
    """With slots, party 2 opens each slot of the hidden pair for which it holds the keys. Then it calls this pair at the first place with the flags 'early', or else at the first joint pass,
    and its own pair as early as it can. A place whose slots have opened is freed and listed again."""
    ps, seen, both = four(k, 13000, 3, **off), {}, 1 if off.get("both") else 2
    c = ps[2]
    for t in range(40):
        r = ask(k, ps, b"m%d" % t, sorted(set.intersection(*[s.free for s in ps]))[:6])
        view = walk(r, c.d, lambda at: c.key(2, at, 0), both)
        value = lambda at: show(view[at][3][0], c.key(2, at, 1), xor(r[3][2][at], pad(c.chain[at], 3, r[3][4]))[1:])
        joint_passes = [at for at, x in enumerate(view) if x[0] and c.bits[at] and c.chain[at] and sum(y[0] for y in view[:at]) < 3]
        for at in joint_passes:
            z = np.r_[[unpack(xor(r[j][3][sum(y[0] for y in view[:at])], slot(view[at][3][0], value(at), j, r[j][4]))) for j in (0, 1)]].ravel()
            seen.setdefault(c.list[at], []).append((c.picks[at][3], z))
            if len(seen[c.list[at]]) == 2:
                return tally([piece(k, *seen[c.list[at]])])
        if joint_passes:
            at = next((x for x in range(joint_passes[0]) if (view[x][0], c.bits[x]) == early), joint_passes[0])
            own = 0 if early == (0, 1) else c.bits.index(1)
            shown = value(at), show(c.chain[own], c.key(0, own, 1), c.key(1, own, 1))
            for s in ps:
                s.call((at, own)[s.g], shown[s.g])
    return 0, 1


def again(k, **off):
    """A called attempt is free again. Two responses on one nonce give the piece."""
    ps, seen = four(k, 9000, **off), {}
    for t in range(40):
        j = min(ps[0].free)
        r = ask(k, ps, b"m%d" % t, [j])
        opened = walk(r, ps[0].d) if r[0][2] else [(0, 0)]
        if opened[0][0] and opened[0][1]:
            _, _, keys, ch = opened[0]
            part = [s.call(0, show(ch[s.g], *[keys[l] for l in s.far])) for s in ps]
            seen.setdefault(j, []).append((ps[0].picks[0][3], np.r_[part[0], part[1]]))
            if len(seen[j]) == 2:
                return tally([piece(k, *seen[j])])
    return 0, 1


def telling(ps, r):
    """Lists of three places for three slots count if they hold a dead place. No fixed number fits much more than half of them."""
    return joint(r, ps[2].d) in range(len(ps[2].list) - 1)


@odds(1, 0.7)
def filled(k, **off):
    """Anyone forms the fill of a reply with no key. Does it count the passes of the hidden pair?"""
    return tally(sum(r[0][3][t] != H(b"", "fill", ps[2].d, 0, r[0][4], "slot", t, n=1600) for t in range(3)) == sum(ps[0].bits) for ps, r in each(k, 7500, 3, size=3, count=40, **off) if telling(ps, r))


def numbers(k, **off):
    """A copy of party 0 is asked for two slots, and the true run for three. The replies part behind the second pass of the pair. The judge counts lists where this pass is at a dead place."""
    ps, out = four(k, 9500, 3, **off), []
    for t in range(20):
        twin, at = copy(ps[0]), sorted(ps[0].free)[:6]
        twin.slots = 2
        twin.listing(b"m", at)
        r = ask(k, ps, b"m", at)
        other, first, bits = twin.flags(ps[2].coin), joint(r, ps[2].d), ps[0].bits
        second = [x for x in range(len(bits) - 1) if bits[x]][1:2]
        if first is not None and second and second[0] > first:
            out.append(other and [x for x in range(len(bits)) if other[2][x] != r[0][2][x]][0] - 1 == second[0])
    return tally(out)


def twins(k, base, slots, size, **off):
    """A copy of party 0 from before its first Open, or a process that repeats its string, takes a second link key from party 2, who cheats."""
    ps = four(k, base, slots, **off)
    for t in range(40):
        twin, at = copy(ps[0]), sorted(ps[0].free)[:size]
        twin.mine = H("planted", t)
        twin.listing(b"m", at)
        r = ask(k, ps, b"m", at)
        yield ps, r, twin.flags(ps[2].coin), twin


def named(ps, a, b, one, other):
    """The flags that the sum of two replies of party 0 names, under two link keys that the cheater knows."""
    key = lambda link, at, x: H(link, "key", ps[2].d, at, x)
    return [[x for x in (0, 1) if xor(a[2][at], b[2][at])[1:] == xor(key(one, at, x), key(other, at, x))] == [y] for at, y in enumerate(ps[0].bits)]


def two_links(k, **off):
    """Does the sum of the two bodies name the flag at each place, the dead ones too?"""
    return tally(x for ps, r, b, twin in twins(k, 10000, 0, 6, **off) for x in named(ps, r[0], b, ps[2].toward(0), twin.mine))


def colliding(k, **off):
    """After a true run has fixed d, two copies take link keys with one hash on d. Does the sum of their bodies name each flag?"""
    ps, out = four(k, 11000, **off), []
    for t in range(10):
        twin, at, seen = [copy(ps[0]), copy(ps[0])], sorted(ps[0].free)[:6], {}
        ask(k, ps, b"m", at)
        key = next(x for x in (H("planted", t, n) for n in range(1 << 16)) if seen.setdefault(short(x, ps[2].d), x) != x)
        twin[0].mine, twin[1].mine = key, seen[short(key, ps[2].d)]
        out += named(ps, *[s.listing(b"m", at) and s.flags(ps[2].coin) for s in twin], twin[0].mine, twin[1].mine)
    return tally(out)


@odds(1, 0.7)
def equal_slots(k, used, **off):
    """Do the equal slots of both replies (used) or the unequal ones (not used) count the passes of the hidden pair?"""
    return tally(sum((r[0][3][t] == b[3][t]) == used for t in range(3)) == sum(ps[0].bits) for ps, r, b, _ in twins(k, 10500, 3, 3, **off) if telling(ps, r))


def attacks(k, rows):
    """A row names its move and the rules that it drops."""
    for what, attack, off, *more in rows:
        (won, tried), (kept, of) = attack(k, *more, **dict.fromkeys(off.split(), True)), attack(k, *more)
        least, most = getattr(attack, "odds", (1, 0))
        print(f"{what}: {won} of {tried}; with the rule: {kept} of {of}", flush=True)
        assert tried and of and won >= least * tried and kept <= most * of


if __name__ == "__main__":
    k = ct.Key("toy")
    honest(k)
    on_grid(k)
    two_pools(k)
    attacks(k, (("no hiding bits: the word shows the bits behind the pass", later_bits, "hide", "word"), ("no cancelling masks: the terms of each place show them", later_bits, "cancel", "terms"),
                ("no pads on rows: the whole table of a kit shows, and the hidden count", whole_table, "row"), ("no pieces in a claim: a rejected response opens", false_call, "claim"),
                ("a claim on the called place alone: a response behind the first pass opens", late_call, "earlier"), ("no pieces in a claim: a stage behind a pass shows its word", next_stage, "claim"),
                ("no values o in a claim: a rejected response opens", other_count, "told"),
                ("no cover on the keys of seals: the difference of two counts of one nonce, under two false coins", split, "cover", False),
                ("no cover on the keys of seals: differences of counts of two nonces, under two kit numbers", split, "cover", True),
                ("a bare tag on the counts: the difference of two counts of one nonce, under two false coins", tagged, "tag"),
                ("the label lb is sent: the difference of two counts of one nonce, under two false coins", sent_label, "sent"),
                ("no spare rows: a false claim shows the bits behind the pass", dead_bits, "spare"),
                ("no test in Reclaim: a place whose bit has shown is freed", relisted, "free"), ("no mark on the called place: forgery", twice, "mark"),
                ("Take answers twice: forgery", twice, "take"), ("a kit serves twice: differences of hidden counts show", kit_twice, "kit"),
                ("kits from the pool of the attempt, under the counter of the named pool: differences of hidden counts", other_pool, "home"),
                ("the leader alone gives the coin: it opens on one approval", one_approval, "halves"),
                ("one copy, no cover: the bits of places that are then freed", copied, "cover"), ("one copy, no veil: the difference of two counts of one nonce", copied_leader, "veil", False),
                ("one copy, no spare rows: the difference of two counts of one nonce, read from the pads", copied_leader, "spare", True)))
    st.FILTER[65] = 2048
    k = Teams("toy")
    pairs_sign(k, 0, 8, 60)
    pairs_sign(k, 3, 7, 60)
    attacks(k, (("one reject key in the chain: flags show behind the pass", own_key, "both"), ("one reject key in the chain, with slots: forgery", slot_key, "both", None),
                ("no mate and no start: one nonce shows flags on two challenges", two_views, "mate start"),
                ("no start: a flag shows on a chosen challenge", chosen, "start"),
                ("as many slots as passes: the length counts them", lengths, "fixed"), ("fill with no key: it counts the passes", filled, "fill"),
                ("no accept keys on a slot: it opens at a rejected place", unlocked, "lock"),
                ("no chain value in a call: a response behind the first pass", behind, "live"), ("no test of the value in a call: a response behind the first pass", behind, "shown"),
                ("no test of the value in a call, with slots: forgery", slot_key, "shown", (1, 0)),
                ("no test of the own flag in a call: a rejected response leaves, and a place whose flag has shown is freed", own_flag, "flag", 0),
                ("no test of the own flag in a call, with slots: a place whose flag has shown is freed", own_flag, "flag", 3),
                ("no test of the own flag in a call, with slots: forgery", slot_key, "flag", (0, 1)),
                ("no values from the other pair in the coin: it opens without one honest party", unasked, "across"), ("no mark on the called place: forgery", again, "mark"),
                ("one copy, the number of slots not in the list: the place of the second pass shows", numbers, "number"),
                ("one copy with a second link key, no link string in the pad of a body: all flags show", two_links, "own_body"),
                ("two copies, a hash of the link key in place of the string: all flags show, under colliding keys", colliding, "hashed"),
                ("one copy with a second link key, no link string in the pad of a slot: the passes are counted", equal_slots, "own_slot", True),
                ("one copy with a second link key, no link string in the fill: the passes are counted", equal_slots, "own_fill", False)))
    for rule in ("mate", "start"):
        won, tried = two_views(k, **{rule: True})
        print(f"no {rule}, with the other kept: one nonce shows flags on two challenges: {won} of {tried}")
        assert tried and not won
    won, tried = chosen(k, mate=True)
    print(f"no mate, with start kept: a flag shows on a chosen challenge: {won} of {tried}")
    assert tried and not won
