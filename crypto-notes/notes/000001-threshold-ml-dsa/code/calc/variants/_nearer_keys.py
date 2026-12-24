"""Descriptions, key generation, stores and verifiers of proofs/pingo-87.md, as parties that take messages."""
import hashlib
import json
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import ceil, lcm
from pathlib import Path

import numpy as np
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA87PrivateKey

from _inputs_kit import Net, Party, Refused, step
from _nearer import SETS, reserve, variances
from _pingo import STEP, rime
from _shared_keys import BLOCKS, COVERS, RAMP, permutation

ml, PS = rime("_mldsa"), SETS[87]
Q, N1, N2, UNIT, CERTIFY, VERSION = ml.Q, 1792, 2048, 2**14 / STEP, b"pingo/certify", 87
INV, TW = pow(1024, -1, Q), np.exp(1j * np.pi * np.arange(256) / 256)
fft, ifft = (lambda x: np.fft.fft(x * TW.conj())), (lambda x: (np.fft.ifft(x) * TW).real)
WIDTHS = {"lift 61": (2700, 2030), "lift 10": (3000, 2550), "lift 1": (3600, 3100), "rebalanced": (3500, 900), "narrow": (1000, 663)}  # in thousandths
NUMBERS = ("f", "active", "B", "level", "chain", "first", "second", "cell")


def printed():
    """Stock and ramp keys by kind, T and N, and two rows on teams that only the toy admits."""
    out = {}
    for name, (t, f, a, b, top, n, d1, d2, cell, *_) in json.loads((Path(__file__).absolute().parent / "_nearer_rows.json").read_text()).items():
        kind = name.split(",")[0]
        size = {"nine pairs": 18, "nine teams of 25": 25, "nine triples": 27}.get(kind) or (t if kind.startswith("pairs") else int(name.split(" of ")[1].split(",")[0]))
        kind = "teams" if kind.startswith("nine") else "pairs" if kind.startswith("pairs") else kind
        out[kind, t, size] = dict(zip(NUMBERS, (f, a, round(b * 10**4), round(top * 100), n, d1, d2, cell)))
    return out | {("teams", 5, n): out["four sets", 5, 5] | dict(cell=11) for n in (6, 7)}


ROWS = printed()
FIELDS = {"version", "format", "kind", "T", "N", "widths", "g", "list", "keys", *NUMBERS}
group_size = lambda d: d["f"] + 1 if d["kind"] == "teams" and d["N"] in (7, 25, 27) else d["N"] - d["active"] + 1


def listed(d):
    """The numbers of a ramp, the blocks of a family or the sets of a covering, as the base prints them."""
    if d["kind"] in WIDTHS:
        return RAMP.get((d["N"], d["active"]))
    if d["kind"] == "covering":
        return COVERS.get(d["N"])
    return tuple(tuple(int(p) + 1 for p in b) for b in BLOCKS[d["N"]][0].split())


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
def certifies(vk, sig, kid, j): return len(vk) == 2592 and ml.stock_verify(PS, vk, CERTIFY, kid + bytes([j]), sig)


@lru_cache(None)
def holder_sets(n, g):
    """The holders of each seed, in lexicographic order, as masks, and the dealer of each."""
    sets = list(combinations(range(1, n + 1), g))
    return np.array([mask_of(u) for u in sets], np.int64), np.array([u[m % g] for m, u in enumerate(sets)], np.int64)


@lru_cache(None)
def places(n, a, sets):
    """For each of the 3,840 coefficients, the holders of each listed set under its permutation."""
    return np.array([[sum(2 << p[x] for x in range(n) if not u >> x & 1) for u in sets] for p in (permutation(n, a, k) for k in range(N1 + N2))], np.int64).reshape(N1 + N2, -1)


def shape(x, var, bound):
    """The key check in floats, on rests of shape (..., 15, 256)."""
    x = fft(x)
    gamma = (abs(x)**2 / var).sum(axis=-2)
    need = UNIT * np.sqrt(np.maximum(gamma / (1 - reserve(87, var[0, 0], var[-1, 0])), 2.0**-20))
    k = np.rint(ifft(need)[..., :128])
    at = lambda: fft(np.concatenate([k, 0 * k[..., :1], -k[..., :0:-1]], axis=-1)).real
    k[..., 0] += np.ceil((need - at()).max(axis=-1)) + 1
    return dict(x=x, gamma=gamma, kappa=k, hat=at() / UNIT, ok=bool((60 * (at()**2).mean(axis=-1) + 54.9 * (at()**2).std(axis=-1) <= bound**2).all()))


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.engines, n.approved, n.fooled = {}, set(), None  # fooled: a party to which cheaters deal other seeds


class Holder(Party):
    """What key generation, a store and a verifier share: the test of a description, and all that a party forms from it."""

    build = 0  # two builds differ only where a rule is dropped

    def base(s, ok, what):
        """A test that the base prints. It is never dropped."""
        if not s.corrupt and not ok:
            raise Refused("base " + what)

    def forms(s, rule):
        """A rule on how a value is formed, which corrupt parties follow too."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def read(s, d, tests=True):
        s.base(d.keys() == FIELDS and (d["version"], d["format"]) == (VERSION, 87), "version")
        row, n, sets = ROWS.get((d["kind"], d["T"], d["N"])), d["N"], d["list"]
        s.base(len(d["keys"]) == n and all(len({k[e] for k in d["keys"]}) == n for e in (0, 1)) and all(len(k[0]) == 2592 for k in d["keys"]), "V1")
        if tests:
            s.need(row=lambda: row and all(d[x] == row[x] for x in NUMBERS) and d["widths"] == WIDTHS.get(d["kind"]), g=lambda: d["g"] == group_size(d))
            if d["kind"] in ("teams", "pairs"):
                every = [j for t in sets for j in t]
                s.need(numbers=all(1 <= j <= n for j in every), disjoint=len(set(every)) == len(every), cover=set(range(1, n + 1)) <= set(every), count=len(sets) == d["f"] + (d["kind"] == "teams"))
                if d["kind"] == "teams":
                    s.need(not_empty=all(sets), at_most_g=all(len(t) <= d["g"] for t in sets))
                else:
                    s.need(sizes=[len(t) for t in sets] == [2] * (len(sets) - 1) + [3])
            else:
                s.need(lists=lambda: sets == listed(d))
        s.d, s.did, s.n, s.f, s.g, s.a, s.kind, s.all = d, H("description", d), n, d["f"], d["g"], d["active"], d["kind"], range(1, n + 1)
        s.ramp, s.open, s.bound = s.kind in WIDTHS, s.kind.endswith("plane"), int(d["B"] * UNIT / 10**4)
        s.var = np.repeat(variances(s.a, d["first"], d["second"], d["cell"]), [7, 8])[:, None].astype(float)
        s.masks, s.dealer = holder_sets(n, s.g)
        s.size = 256 + 4800 * s.ramp + 5888 + 32

    def pieces(s):
        """The holders and the carrier of each piece."""
        if s.ramp or s.kind == "covering":
            return [(tuple(j for j in s.all if u >> j & 1), int(c)) for u, c in zip(s.masks, s.dealer)]
        if s.kind not in ("teams", "pairs"):
            return [(u, u[m % len(u)]) for m, b in enumerate(s.d["list"]) for u in [tuple(j for j in s.all if j not in b)]]
        sets = [tuple(sorted(t)) for t in s.d["list"]]
        if s.kind == "pairs":
            sides = list(combinations(sets[-1], 2))
            sets = sets[:-1] + (sides[:1] + sides[:0:-1] if s.build else sides)
        if s.forms("carrier"):
            return [(u, min(u, default=0)) for u in sets]
        dealt = lambda u: s.dealer[s.masks == mask_of(u)]
        return [(u, int(dealt(u)[0]) if s.build and len(dealt(u)) else u[m % len(u)]) for m, u in enumerate(sets)]

    def hold(s, i):
        s.i, s.own, s.memo, s.drawn = i, s.masks >> i & 1 == 1, {}, None
        s.held = s.masks[s.own]

    def root(s, group):
        m = mask_of(group)
        if m not in s.memo:
            s.memo[m] = H("root", s.sid, m, s.seeds[s.held & m == m])
        return s.memo[m]

    def draw(s, label, group, root):
        name = (label, s.salt, mask_of(group) if label == "noise" else mask_of(s.all) & ~mask_of(group), root)
        if s.ramp:
            steps = [ceil(Fraction(s.d["list"][1 + (label == "noise")]) * Fraction(w, 1000)**2 * 2**20) for w in s.d["widths"]]
            return np.rint(coins(*name).standard_normal(N1 + N2) * np.sqrt(np.repeat(steps, [N1, N2]))).astype(np.int64)
        half = unpack(H(*name, size=2400), 4)
        x = 2 - half[half < 15][:N1 + N2] % 5
        return x * (places(s.n, s.a, tuple(s.d["list"])) == mask_of(group)).any(axis=1) if s.kind == "covering" else x

    def derive(s):
        if s.drawn is None:
            mine = [u for u, _ in s.pieces() if s.i in u]
            s.drawn = mine, np.array([s.draw("piece", u, s.root(u)) for u in mine], np.int64).reshape(-1, N1 + N2)
            if s.ramp:
                s.groups = [x for x in combinations(s.all, s.d["list"][0]) if s.i in x]
                s.estimates = np.array([[set(x) <= set(u) for u in mine] for x in s.groups], float) @ s.drawn[1] + np.array([s.draw("noise", x, s.root(x)) for x in s.groups])
        return s.drawn

    def actives(s):
        """The sets that can be active."""
        sets = combinations(s.all, s.a)
        if s.ramp or s.kind == "covering":
            return list(sets)
        if s.kind == "teams" and s.n > 12:
            return [tuple(sorted(x)) for x in product(*s.d["list"])]
        need = [mask_of(u) for u, _ in s.pieces()]
        return [x for x in sets for m in [mask_of(x)] if all(m & u for u in need)]

    def split(s, sets):
        """For active sets that hold this party: the share modulo q, for the first set, and the rests, one for each distinct split."""
        mine, p = s.derive()
        counts = np.array([[sum(j in u for j in x) for u in mine] for x in sets]).reshape(len(sets), -1)
        if not s.ramp:
            share = sum((x * pow(int(k), -1, Q) for x, k in zip(p, counts[0])), np.zeros(N1 + N2, np.int64)) % Q
            return share, ((1 / np.unique(counts, axis=0)) @ p).reshape(-1, 15, 256)
        scale, beta = lcm(*range(1, min(s.g, s.a) + 1)), s.d["list"][3]
        whole, acc = (scale // counts) @ p.astype(float), np.array([[beta[len(set(x) & set(y)) - 1] for y in s.groups] for x in sets], float) @ s.estimates
        return whole[0].astype(np.int64) % Q * pow(1024 * scale, -1, Q) % Q, ((whole - np.floor(scale * acc / 2**20 + 0.5)) / (1024 * scale)).reshape(-1, 15, 256)

    def record(s, rec, cert):
        """The tests on a record and its certificate. Gives kid."""
        s.base(len(rec) == s.size and (unpack(rec[-5888:], 23) < Q).all() and len(cert) == s.n, "record")
        kid = H("id", rec)
        s.need(did=rec[:64] == s.did, signatures=lambda: all(certifies(k[0], x, kid, j) for j, k, x in zip(s.all, s.d["keys"], cert)))
        s.sid, s.salt, s.rho, s.t = rec[64:128], rec[192:256], rec[256:288], unpack(rec[-5888:], 23)
        s.phi, s.A = unpack(rec[288:-5888], 10) if s.ramp else np.zeros(N1 + N2, np.int64), ml.expand_a(PS, s.rho)
        s.t1, s.t0 = ml.power2round(s.t)
        s.pk = ml.pk_encode(s.rho, s.t1)
        return kid


class Verifier(Holder):
    @step("description", "kid", "record", "certificate")
    def take(s, description, kid, record, certificate):
        s.read(description, s.keeps("V1 at a reader"))
        s.base(s.record(record, certificate) == kid, "kid")
        return s.pk


class Run(Holder):
    """One run of key generation. keys holds the two lasting secret keys."""

    def __init__(s, net, i, keys, corrupt=False, build=0):
        super().__init__(net, i, corrupt)
        s.i, s.keys, s.at, s.build = i, keys, 1, build

    def turn(s, r):
        at, s.at = s.at, None
        s.base(at == r, "order")

    def same(s, a, b, kem): return H("same", s.sid, a, b, *kem, s.root((a, b)), size=32)
    def between(s, dealer, j): return (s.dealer[s.own] == dealer) & (s.held >> j & 1 == 1)

    @step("description")
    def one(s, description):
        s.turn(1)
        s.read(description)
        s.base(description["keys"][s.i - 1] == s.keys["public"], "V1")
        s.need(one_description=s.keys.setdefault("stored", s.did) == s.did)
        s.hold(s.i)
        s.others, s.coin, s.seeds, s.out, parcels = [j for j in s.all if j != s.i], s.fresh(64), np.zeros((len(s.held), 32), np.uint8), {}, {}
        mine = s.dealer[s.own] == s.i
        s.seeds[mine] = np.frombuffer(s.fresh(32 * int(mine.sum())), np.uint8).reshape(-1, 32)
        s.cm = H("coin", s.did, s.i, s.coin)
        for j in s.others:
            s.out[j] = x = s.net.encaps(description["keys"][j - 1][1], s.fresh())
            plain = s.seeds[s.between(s.i, j)].tobytes()
            plain = bytes(len(plain)) if s.corrupt and j == s.net.fooled else plain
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
        s.base(not sets or shape(s.split(sets)[1], s.var, s.bound)["ok"], "V5")
        piece = dict(zip(*s.derive()))
        mine = [piece[u] for u, c in s.pieces() if c == s.i]
        s.op = b"".join(ml.pack(image(s.A, p), 23) for p in mine) if s.open else s.masked(sum(mine, np.zeros(N1 + N2, np.int64)))
        s.sd = s.fresh(64)
        com, pad = s.cover(s.i, s.sd, len(s.op))
        s.sent, s.at = (com, xor(s.op, pad)), 4
        return s.sent

    def shift(s, i, j):
        """The masks that i adds for its pair with j."""
        root, sign = s.root((i, j)), 1 if j > i else -1
        img, frac = (coins(label, s.salt, mask_of((i, j)), root).integers(0, m, k) for label, m, k in (("mask", Q, N2), ("fraction", 1024, N1 + N2)))
        img[N2 if s.forms("image masks") else 1536:] = 0
        frac[N1 + N2 if not s.ramp or s.forms("fraction masks") else 2816:] = 0
        return sign * frac, sign * img

    def masked(s, p):
        s.bare = frac, img = p % 1024, image(s.A, p % Q * (INV if s.ramp else 1) % Q)
        for j in s.others:
            a, b = s.shift(s.i, j)
            frac, img = (frac + a) % 1024, (img + b) % Q
        return ml.pack(frac, 10) * s.ramp + ml.pack(img, 23)

    def cover(s, j, sd, size):
        x = H("commit", s.sid, j, sd, size=64 + size)
        return x[:64], x[64:]

    @step("pairs")
    def four(s, pairs):
        s.turn(4)
        length = lambda j: 5888 * sum(c == j for _, c in s.pieces()) if s.open else 5888 + 4800 * s.ramp
        s.base(len(pairs) == s.n and pairs[s.i - 1] == s.sent and all(len(c) == 64 and len(v) == length(j) for j, (c, v) in zip(s.all, pairs)), "V6")
        s.pairs, s.at = pairs, 5
        return s.sd

    @step("strings")
    def five(s, strings):
        s.turn(5)
        s.base(len(strings) == s.n and sized(strings, 64), "V7")
        opened = [s.cover(j, sd, len(v)) for j, sd, (_, v) in zip(s.all, strings, s.pairs)]
        s.ops = ops = [xor(v, pad) for (_, v), (_, pad) in zip(s.pairs, opened)]
        imgs = [unpack(op[4800 * s.ramp:], 23).reshape(-1, N2) for op in ops]
        s.base(all(c == x[0] for (c, _), x in zip(s.pairs, opened)) and all((x < Q).all() for x in imgs), "V7")
        if s.open:
            at, piece = {}, dict(zip(*s.drawn))
            for u, c in s.pieces():
                at[c] = at.get(c, -1) + 1
                s.base(u not in piece or (imgs[c - 1][at[c]] == image(s.A, piece.get(u, np.zeros(N1 + N2, np.int64)))).all(), "V8")
        phi = sum(unpack(op[:4800], 10) for op in ops) % 1024 if s.ramp else np.zeros(N1 + N2, np.int64)
        t = (sum(x.sum(axis=0) for x in imgs) - image(s.A, phi * INV % Q)) % Q
        rec = s.did + s.sid + H("list", s.sid, s.pairs) + s.salt + s.rho + ml.pack(phi, 10) * s.ramp + ml.pack(t, 23)
        s.kid = H("id", rec)
        s.string = bytes([s.i]) + rec + s.seeds.tobytes() + H("store", s.kid, s.i, s.seeds, size=32)
        return s.keys["sk"].sign(s.kid + bytes([s.i]), CERTIFY) if s.keys["sk"] else b"none"


def enrol(net, group=None):
    """Two lasting keys. With group, a public key stands as the identity key, and nobody holds a secret key for it."""
    sk, (dk, ek) = None if group else MLDSA87PrivateKey.from_seed_bytes(net.rng.bytes(32)), net.pair("kem")
    return dict(sk=sk, dk=dk, public=(group or sk.public_key().public_bytes_raw(), ek))


def describe(kind, t, n, keys, sets=None, **change):
    d = dict(version=VERSION, format=87, kind=kind, T=t, N=n, widths=WIDTHS.get(kind), keys=[k["public"] for k in keys], **ROWS[kind, t, n])
    d |= {x: v for x, v in change.items() if x != "g"}
    return d | dict(g=change.get("g", group_size(d)), list=listed(d) if sets is None else sets)


def generate(net, d, keys, corrupt=(), builds={}, tries=4):
    """The coordinator relays five rounds, and starts again after a failed key check. Gives the runs and the signatures, or None."""
    for _ in range(tries):
        runs = [Run(net, i, k, i in corrupt, builds.get(i, 0)) for i, k in enumerate(keys, 1)]
        sent = [r.one(description=d) for r in runs]
        for name, fields in (("two", ("digests", "parcels")), ("three", ("tosses", "tags")), ("four", ("pairs",)), ("five", ("strings",))):
            if None in sent:
                break
            views = [([x[0] for x in sent], {j: x[1][r.i] for j, x in enumerate(sent, 1) if j != r.i}) if len(fields) == 2 else (sent,) for r in runs]
            sent = [getattr(r, name)(**dict(zip(fields, v))) for r, v in zip(runs, views)]
        if None not in sent:
            return runs, sent
        if net.refused[-1][2] != "base V5":
            return None
