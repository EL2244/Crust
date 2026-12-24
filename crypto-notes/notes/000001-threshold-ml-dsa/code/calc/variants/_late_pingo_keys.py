"""Descriptions, key generation, stores and verifiers of the late-binding form (Table A of proofs/pingo-adaptive.md), as parties that take messages."""
import hashlib
import json
from functools import lru_cache
from itertools import combinations
from math import ceil, lcm
from pathlib import Path

import numpy as np

from _inputs_kit import Net, Party, Refused, step
from _pingo import PS, STEP, rime
from _shared_keys import BLOCKS, COVERS, RAMP, ROWS as LINES, permutation, steps, widths, workers

ml = rime("_mldsa")
Q, N1, N2, UNIT, PLAIN, LATE = ml.Q, 1280, 1536, 2**14 / STEP, 1, 16
INV, TW = pow(1024, -1, Q), np.exp(1j * np.pi * np.arange(256) / 256)
fft, ifft = (lambda x: np.fft.fft(x * TW.conj())), (lambda x: (np.fft.ifft(x) * TW).real)
KINDS = {"ramp": "ramp", "stock": "stock", "cover": "covering", ("family", 5): "four sets", ("family", 7): "Fano plane", ("family", 9): "affine plane"}
LEVELS = json.loads((Path(__file__).absolute().parent / "_pingo_rows.json").read_text())
ROWS = {(KINDS.get(r[0]) or KINDS[r[0], r[2]], r[1], r[2], r[4]): r for r in LINES}
PAIRS = {x: (round(100 * y[1]), y[2]) for x, r in ROWS.items() for y in [LEVELS["%s %d %d %d" % (r[0].replace("family", "planes"), *x[1:])]]}
RAISED = {("ramp", 5, 5, 3): (108, 12), ("ramp", 9, 13, 7): (155, 14), ("ramp", 13, 19, 13): (170, 14), ("ramp", 17, 25, 17): (203, 15), ("covering", 9, 13, 9): (287, 17)}
EITHER, FIELDS, SECRETS = ("stock", "Fano plane", "affine plane"), {"version", "line", "level", "chain", "opening", "keys"}, {}


def enc(x):
    if isinstance(x, (bytes, str, np.ndarray)):
        b = x if isinstance(x, bytes) else x.encode() if isinstance(x, str) else repr(x.tolist()).encode() if x.dtype == object else np.ascontiguousarray(x).tobytes()
        return len(b).to_bytes(8, "little") + b
    if isinstance(x, dict):
        return enc(sorted(x.items()))
    return b"(" + b"".join(map(enc, x)) + b")" if isinstance(x, (list, tuple)) else enc(repr(x))


def H(*x, size=64): return hashlib.shake_256(enc(x)).digest(size)
def xor(a, b): return (np.frombuffer(a, np.uint8) ^ np.frombuffer(b, np.uint8)).tobytes()
def coins(*x): return np.random.default_rng(int.from_bytes(H(*x, size=32), "little"))
def mask_of(g): return sum(1 << j for j in set(g))
def unpack(s, bits): return np.unpackbits(np.frombuffer(s, np.uint8), bitorder="little").reshape(-1, bits).astype(np.int64) @ (1 << np.arange(bits))
def image(A, x): return (ml.mat_vec(A, x[:N1] % Q, ml.ZETAS) + x[N1:]) % Q
def sized(xs, size): return all(isinstance(x, bytes) and len(x) == size for x in xs)


def below_q(*x):
    """1,536 values modulo q, by rejection on 23 bits."""
    w = unpack(H(*x, size=3 * 1600), 24) % 2**23
    return w[w < Q][:N2]


@lru_cache(None)
def holder_sets(n, g):
    sets = list(combinations(range(1, n + 1), g))
    return np.array([mask_of(u) for u in sets], np.int64), np.array([u[m % g] for m, u in enumerate(sets)], np.int64)


@lru_cache(None)
def places(n, a):
    """For each coefficient, the holders of each listed set under its permutation."""
    return np.array([[sum(2 << p[x] for x in range(n) if not u >> x & 1) for u in COVERS[n]] for p in (permutation(n, a, k) for k in range(N1 + N2))], np.int64)


def shape(x, var, reserve, bound):
    x = fft(x)
    gamma = (abs(x)**2 / var).sum(axis=-2)
    need = UNIT * np.sqrt(np.maximum(gamma / (1 - reserve), 2.0**-20))
    k = np.rint(ifft(need)[..., :128])
    at = lambda: fft(np.concatenate([k, 0 * k[..., :1], -k[..., :0:-1]], axis=-1)).real
    k[..., 0] += np.ceil((need - at()).max(axis=-1)) + 1
    return dict(x=x, gamma=gamma, kappa=k, hat=at() / UNIT, ok=bool((49 * (at()**2).mean(axis=-1) + 44.76 * (at()**2).std(axis=-1) <= bound**2).all()))


class World(Net):
    """coin: one value for all coins, in plays. clock: the counts of tries that time shows."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.sks, n.engines, n.coin, n.clock = SECRETS, {}, None, []


class Holder(Party):
    build = 0  # two builds differ only where a rule is dropped

    def base(s, ok, what):
        """A test that the base prints. It is never dropped."""
        if not s.corrupt and not ok:
            raise Refused("base " + what)

    def forms(s, rule):
        """A rule on how a value is formed, which corrupt parties follow too."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def read(s, d):
        """(V1). The build holds the plain form too, under its own version."""
        s.base(d.keys() == FIELDS and d["version"] in (PLAIN, LATE) and d["line"] in ROWS, "V1")
        line, late, pair = d["line"], d["version"] == LATE, (d["level"], d["chain"])
        s.kind, s.T, s.n, s.a = line
        s.base(len(d["keys"]) == s.n and all(len({k[e] for k in d["keys"]}) == s.n for e in (0, 1)) and d["opening"] in ("masked", "open"), "V1")
        s.base(late or (pair == PAIRS[line] and d["opening"] == ("open" if s.kind in EITHER else "masked")), "V1")
        own = [PAIRS[line], RAISED.get(line, PAIRS[line])]
        s.need(own_line=d["level"] in [x[0] for x in own] and d["chain"] in [x[1] for x in own], one_pair=pair in [*PAIRS.values(), *RAISED.values()], opening=d["opening"] == "masked" or s.kind in EITHER)
        s.d, s.did, s.f, s.g, s.all, s.late = d, H("description", d), ROWS[line][3], s.n - s.a + 1, range(1, s.n + 1), late
        (v, s.reserve, s.bound), s.ramp, s.open = widths(ROWS[line]), s.kind == "ramp", d["opening"] == "open"
        s.var, s.second, (s.masks, s.dealer), s.size = np.repeat(v, [5, 6])[:, None].astype(float), ROWS[line][6], holder_sets(s.n, s.g), 288 + 3520 * s.ramp + 4416

    def pieces(s):
        """The holders and the carrier of each piece."""
        if s.kind in ("ramp", "stock", "covering"):
            return [(tuple(j for j in s.all if u >> j & 1), int(c)) for u, c in zip(s.masks, s.dealer)]
        return [(u, u[m % len(u)]) for m, b in enumerate(BLOCKS[s.n][0].split()) for u in [tuple(j for j in s.all if str(j - 1) not in b)]]

    def hold(s, i):
        s.i, s.own, s.memo, s.drawn = i, s.masks >> i & 1 == 1, {}, None
        s.held = s.masks[s.own]

    def root(s, group):
        m = mask_of(group)
        if m not in s.memo:
            s.memo[m] = H("root", s.sid, m, s.seeds[s.held & m == m])
        return s.memo[m]

    def draw(s, label, group):
        name = (label, s.salt, mask_of(group), s.root(group))
        if s.ramp:
            return np.rint(coins(*name).standard_normal(N1 + N2) * np.sqrt(np.repeat(steps(RAMP[s.n, s.a][1 + (label == "noise")]), [N1, N2]).astype(float))).astype(np.int64)
        half = unpack(H(*name, size=3200), 4)
        x = 4 - half[half < 9][:N1 + N2]
        return x * (places(s.n, s.a) == mask_of(group)).any(axis=1) if s.kind == "covering" else x

    def derive(s):
        if s.drawn is None:
            mine = [u for u, _ in s.pieces() if s.i in u]
            s.drawn = mine, np.array([s.draw("piece", u) for u in mine], np.int64)
            if s.ramp:
                s.groups = [x for x in combinations(s.all, RAMP[s.n, s.a][0]) if s.i in x]
                s.estimates = np.array([[set(x) <= set(u) for u in mine] for x in s.groups], float) @ s.drawn[1] + np.array([s.draw("noise", x) for x in s.groups])
        return s.drawn

    def actives(s):
        if s.kind in ("ramp", "stock", "covering"):
            return list(combinations(s.all, s.a))
        return sorted(tuple(sorted(j + 1 for j in w)) for w in workers(s.n, s.f)[1])

    def split(s, sets):
        """For active sets that hold this party: the share modulo q for the first set, and the rests."""
        mine, p = s.derive()
        counts = np.array([[sum(j in u for j in x) for u in mine] for x in sets])
        if not s.ramp:
            return sum(x * pow(int(k), -1, Q) for x, k in zip(p, counts[0])) % Q, ((1 / np.unique(counts, axis=0)) @ p).reshape(-1, 11, 256)
        scale, beta = lcm(*range(1, min(s.g, s.a) + 1)), RAMP[s.n, s.a][3]
        whole, acc = (scale // counts) @ p.astype(float), np.array([[beta[len(set(x) & set(y)) - 1] for y in s.groups] for x in sets], float) @ s.estimates
        return whole[0].astype(np.int64) % Q * pow(1024 * scale, -1, Q) % Q, ((whole - np.floor(scale * acc / 2**20 + 0.5)) / (1024 * scale)).reshape(-1, 11, 256)

    def record(s, rec, cert):
        s.base(len(rec) == s.size and (unpack(rec[-4416:], 23) < Q).all() and len(cert) == s.n, "record")
        kid = H("id", rec)
        s.need(did=rec[:64] == s.did)
        s.base(all(s.net.valid(k[0], x, "pingo/certify", kid, j) for j, k, x in zip(s.all, s.d["keys"], cert)), "V9")
        s.sid, s.salt, s.rho, s.t = rec[64:128], rec[192:256], rec[256:288], unpack(rec[-4416:], 23)
        s.phi, s.A = unpack(rec[288:-4416], 10) if s.ramp else np.zeros(N1 + N2, np.int64), ml.expand_a(PS, s.rho)
        s.t1, s.t0 = ml.power2round(s.t)
        s.pk = ml.pk_encode(s.rho, s.t1)
        return kid


class Verifier(Holder):
    @step("description", "kid", "record", "certificate")
    def take(s, description, kid, record, certificate):
        s.read(description)
        s.base(s.record(record, certificate) == kid, "kid")
        return s.pk

    @step("signature", "pair")
    def verify(s, signature, pair): return ml.stock_verify(PS, s.pk, *pair, signature)


class Run(Holder):
    """One run of key generation. spoil: a vector that a corrupt party adds to its first image."""

    spoil = 0

    def __init__(s, net, i, keys, corrupt=False):
        super().__init__(net, i, corrupt)
        s.i, s.keys, s.at = i, keys, 1

    def turn(s, r):
        at, s.at = s.at, None
        s.base(at == r, "order")

    def same(s, a, b, kem): return H("same", s.sid, a, b, *kem, s.root((a, b)), size=32)
    def between(s, dealer, j): return (s.dealer[s.own] == dealer) & (s.held >> j & 1 == 1)
    def cover(s, j, sd, size): return H("commit", s.sid, j, sd), H("commit", s.sid, j, sd, size=64 + size)[64:]
    def mask(s, i, j): return (1 if j > i else -1) * below_q("mask", s.salt, mask_of((i, j)), s.root((i, j)))

    @step("description")
    def one(s, description):
        s.turn(1)
        s.read(description)
        s.base(description["keys"][s.i - 1] == s.keys["public"], "V1")
        s.hold(s.i)
        s.others, s.coin, s.seeds, s.out, parcels = [j for j in s.all if j != s.i], s.fresh(64), np.zeros((len(s.held), 32), np.uint8), {}, {}
        mine = s.dealer[s.own] == s.i
        s.seeds[mine] = np.frombuffer(s.fresh(32 * int(mine.sum())), np.uint8).reshape(-1, 32)
        s.cm = H("coin", s.did, s.i, s.coin)
        for j in s.others:
            s.out[j] = x = s.net.encaps(description["keys"][j - 1][1], s.fresh())
            plain = s.seeds[s.between(s.i, j)].tobytes()
            box = xor(plain, H("pad", s.did, s.i, j, s.cm, *x, size=len(plain)))
            parcels[j] = x[0], box, H("tag", s.did, s.i, j, s.cm, *x, box, size=32)
        s.at = 2
        return s.cm, parcels

    @step("digests", "parcels")
    def two(s, digests, parcels):
        s.turn(2)
        s.base(len(digests) == s.n and sized(digests, 64) and digests[s.i - 1] == s.cm and sorted(parcels) == s.others, "V2")
        s.cms, s.sid, got = digests, H("view", s.did, digests), {}
        for j, (ct, box, tag) in parcels.items():
            got[j], at = (ct, s.net.decaps(s.keys["dk"], ct)), s.between(j, s.i)
            s.base(len(box) == 32 * at.sum() and tag == H("tag", s.did, j, s.i, digests[j - 1], *got[j], box, size=32), "V2")
            s.seeds[at] = np.frombuffer(xor(box, H("pad", s.did, j, s.i, digests[j - 1], *got[j], size=len(box))), np.uint8).reshape(-1, 32)
        s.at = 3
        return s.coin, {j: s.same(s.i, j, got[j]) for j in s.others}

    @step("tosses", "tags")
    def three(s, tosses, tags):
        s.turn(3)
        s.base(len(tosses) == s.n and sized(tosses, 64) and all(H("coin", s.did, j, c) == s.cms[j - 1] for j, c in zip(s.all, tosses)), "V3")
        s.base(sorted(tags) == s.others and all(tags[j] == s.same(j, s.i, s.out[j]) for j in s.others), "V4")
        toss = H("toss", s.sid, tosses, size=96)
        s.rho, s.salt = toss[:32], toss[32:]
        s.A, sets = ml.expand_a(PS, s.rho), [x for x in s.actives() if s.i in x]
        s.base(not sets or shape(s.split(sets)[1], s.var, s.reserve, s.bound)["ok"], "V5")
        piece = dict(zip(*s.derive()))
        s.carried = mine = [piece[u] for u, c in s.pieces() if c == s.i]
        p = sum(mine, np.zeros(N1 + N2, np.int64))
        s.bare = image(s.A, p % Q * (INV if s.ramp else 1) % Q)
        if s.open:
            s.op = b"".join(ml.pack((image(s.A, x % Q * (INV if s.ramp else 1) % Q) + s.spoil * (m == 0)) % Q, 23) for m, x in enumerate(mine))
        else:
            masked = (s.kind not in EITHER or s.forms("masks")) and (mine or s.forms("masks with no piece"))
            frac = sum((1 if j > s.i else -1) * (unpack(H("fraction", s.salt, mask_of((s.i, j)), s.root((s.i, j)), size=5632), 16) % 1024) for j in s.others)
            s.op = ml.pack((p + frac) % 1024, 10) * s.ramp + ml.pack((s.bare + s.spoil + sum(s.mask(s.i, j) for j in s.others if masked)) % Q, 23)
        s.sd = s.fresh(64)
        com, pad = s.cover(s.i, s.sd, len(s.op))
        s.sent, s.at = (com, xor(s.op, pad)), 4
        return s.sent

    @step("pairs")
    def four(s, pairs):
        s.turn(4)
        length = lambda j: 4416 * sum(c == j for _, c in s.pieces()) if s.open else 4416 + 3520 * s.ramp
        s.base(len(pairs) == s.n and pairs[s.i - 1] == s.sent and all(len(c) == 64 and len(v) == length(j) for j, (c, v) in zip(s.all, pairs)), "V6")
        s.pairs, s.at = pairs, 5
        return s.sd

    @step("strings")
    def five(s, strings):
        s.turn(5)
        s.base(len(strings) == s.n and sized(strings, 64), "V7")
        opened, cut = [s.cover(j, sd, len(v)) for j, sd, (_, v) in zip(s.all, strings, s.pairs)], 3520 * (s.ramp and not s.open)
        ops = [xor(v, pad) for (_, v), (_, pad) in zip(s.pairs, opened)]
        s.images = imgs = [unpack(op[cut:], 23).reshape(-1, N2) for op in ops]
        s.base(all(c == x[0] for (c, _), x in zip(s.pairs, opened)) and all((x < Q).all() for x in imgs), "V7")
        if s.open:
            at, piece = {}, dict(zip(*s.drawn))
            for u, c in s.pieces():
                at[c] = at.get(c, -1) + 1
                s.base(u not in piece or (imgs[c - 1][at[c]] == image(s.A, piece[u] % Q * (INV if s.ramp else 1) % Q)).all(), "V8")
        phi = sum(unpack(op[:cut], 10) for op in ops) % 1024 if cut else np.zeros(N1 + N2, np.int64)
        t = (sum(x.sum(axis=0) for x in imgs) - image(s.A, phi * INV % Q)) % Q
        rec = s.did + s.sid + H("list", s.sid, s.pairs) + s.salt + s.rho + ml.pack(phi, 10) * s.ramp + ml.pack(t, 23)
        s.kid = H("id", rec)
        s.string = bytes([s.i]) + rec + s.seeds.tobytes() + H("store", s.kid, s.i, s.seeds, size=32)
        return s.net.sign(s.keys["sk"], "pingo/certify", s.kid, s.i)


def enrol(net):
    (sk, vk), (dk, ek) = net.pair("sig"), net.pair("kem")
    return dict(sk=sk, dk=dk, public=(vk, ek))


def describe(line, keys, **change): return dict(version=LATE, line=line, level=PAIRS[line][0], chain=PAIRS[line][1], opening="masked", keys=[k["public"] for k in keys]) | change


def born(net, line, corrupt=(), spoil=0, **change):
    """The coordinator relays five rounds, and starts again after a failed key check. Gives description, runs, record and certificate, or None."""
    keys = [enrol(net) for _ in range(line[2])]
    d = describe(line, keys, **change)
    for _ in range(4):
        runs = [Run(net, i, k, i in corrupt) for i, k in enumerate(keys, 1)]
        for c in corrupt[:1]:
            runs[c - 1].spoil = spoil
        sent = [r.one(description=d) for r in runs]
        for name, fields in (("two", ("digests", "parcels")), ("three", ("tosses", "tags")), ("four", ("pairs",)), ("five", ("strings",))):
            if None in sent:
                break
            views = [([x[0] for x in sent], {j: x[1][r.i] for j, x in enumerate(sent, 1) if j != r.i}) if len(fields) == 2 else (sent,) for r in runs]
            sent = [getattr(r, name)(**dict(zip(fields, v))) for r, v in zip(runs, views)]
        if None not in sent:
            return d, runs, runs[0].string[1:1 + runs[0].size], sent
        if net.refused[-1][2] != "base V5":
            return None
