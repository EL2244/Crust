"""Parties for ramp_openings_inputs.py: key generation of Rime on a ramp in three forms of rounds 5 to 7, as messages (Tables A and B of proofs/rime-wider-quantum.md)."""
import functools
import hashlib
import importlib
import sys
from itertools import combinations
from pathlib import Path

import numpy as np

from _inputs_kit import Party, Refused, flow, step, xor

sys.path.append(str(Path(__file__).absolute().parent.parent / "security"))
ml = importlib.import_module("_mldsa65")
Q, M, WIDE, LIMIT, LOAD = ml.Q, 1024, 384, 10, 40
expand = functools.lru_cache(64)(ml.expand_a)


def flat(x):
    if isinstance(x, (list, tuple)):
        return b"[" + b"".join(map(flat, x)) + b"]"
    x = x if isinstance(x, bytes) else x.astype(np.int64).tobytes() if isinstance(x, np.ndarray) else repr(x).encode()
    return len(x).to_bytes(4, "little") + x


def H(label, parts, size=64): return hashlib.shake_256(label.encode() + b"/" + flat(parts)).digest(size)
def uniform(key, shape, low, high): return np.random.default_rng(list(key)).integers(low, high, shape)
def image(rho, x): return ((ml.apply(expand(rho), x.reshape(11, 256)[:5]) + x.reshape(11, 256)[5:]) % Q).reshape(-1)
def sized(x, n): return isinstance(x, bytes) and len(x) == n
def listed(xs, count, n): return isinstance(xs, list) and len(xs) == count and all(sized(x, n) for x in xs)


# The Galois ring Z_1024[y]/(y^5 + y^2 + 1). An element is a tuple of five values, and a vector of elements has five columns.
@functools.lru_cache(None)
def rmul(a, b):
    c = [0] * 9
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    for k in (8, 7, 6, 5):
        c[k - 3], c[k - 5] = c[k - 3] - c[k], c[k - 5] - c[k]
    return tuple(x % M for x in c[:5])


ZERO, ONE = (0,) * 5, (1, 0, 0, 0, 0)
def rsub(a, b): return tuple((x - y) % M for x, y in zip(a, b))
def unit(a): return any(x % 2 for x in a)
def rprod(xs): return functools.reduce(rmul, xs, ONE)
def rpow(a, e): return ONE if e == 0 else rmul(rpow(rmul(a, a), e // 2), a if e % 2 else ONE)
@functools.lru_cache(None)
def rinv(a): return rpow(a, 31 * 2**45 - 1)
@functools.lru_cache(None)
def times(a): return np.array([rmul(a, tuple(int(i == j) for j in range(5))) for i in range(5)])
def bits(i): return tuple(i >> k & 1 for k in range(5))
def weights(xs, at): return [rprod(rmul(rsub(at, b), rinv(rsub(a, b))) for b in xs if b != a) for a in xs]


class Row:
    """A row of the toy. Parties are numbered from 0, and party i has the point i + 1."""

    def __init__(r, ramp, T, N, f):
        r.ramp, r.T, r.N, r.f, r.grid = ramp, T, N, f, M if ramp else 1
        r.numbers, r.back = (ramp, T, N, f), pow(r.grid, -1, Q)
        r.hold, r.masks = list(combinations(range(N), N - T + 1)), list(combinations(range(N), N - T + 2)) if ramp else []
        r.points = [bits(i + 1) for i in range(N)]

    def piece(r, seed, salt, m): return uniform(H("piece", [seed, salt, m], 32), 2816, *((-WIDE, WIDE) if r.ramp else (-2, 3)))
    def pack(r, frac, img): return (ml.pack(frac % M, 10) if r.ramp else b"") + ml.pack(img, 23)
    def size(r, columns): return (3520 * columns if r.ramp else 0) + 4416

    def unpack(r, x, columns):
        frac = ml.unpack(x[:-4416], 10).reshape(2816, columns) if r.ramp else np.zeros((2816, columns), np.int64)
        return frac, ml.unpack(x[-4416:], 23)


def through(nodes, at):
    """nodes holds (point in the ring, point modulo q, fractions, images). The values at the pair of points at, on the polynomials of least degree."""
    fr = sum(n[2] @ times(w) for n, w in zip(nodes, weights([n[0] for n in nodes], at[0]))) % M
    return fr, ml.interpolate([n[1] for n in nodes], [n[3] % Q for n in nodes], at[1])


def misses(nodes, used):
    """The nodes that do not lie on the polynomials through the nodes used: for each, whether fractions and images differ."""
    out = {}
    for j, n in enumerate(nodes):
        if j not in used:
            fr, im = through([nodes[k] for k in used], n[:2])
            out[j] = (fr != n[2], im != n[3] % Q)
    return out


def named(s, row, nodes):
    """The places whose values are out of range, or else those that miss the one pair of polynomials that fits all others."""
    if any((n[3] >= Q).any() for n in nodes):
        return [j for j, n in enumerate(nodes) if (n[3] >= Q).any()]
    radius = row.f if s.keeps("bound of the row") else (row.N - row.T) // 2
    if row.N < row.T + 2 * radius:
        return []
    for used in combinations(range(row.N), row.T if s.keeps("degree in decoding") else row.T + 1):
        bad = [j for j, (a, b) in misses(nodes, used).items() if a.any() or b.any()]
        if len(bad) <= radius:
            return bad
    return []


def keys(net, kind, sk):
    net.sks[flow(32, kind, sk)] = sk
    return sk, flow(32, kind, sk)


def identity(net, seed): return keys(net, "sig", H("sub-seed", [seed, "identity"], 32))
def kem(net, seed): return keys(net, "kem", H("sub-seed", [seed, "kem"], 32))
def did_of(s, desc, form): return H("description-for-" + (form if s.keeps("form in did") else "pads"), [desc["row"].numbers, desc["ids"], desc["eks"]])
def kid_of(did, view1, rec): return H("key-identifier", [did, view1, rec["rho"], rec["gid"]])


def record(rho, t, phi, salt, origin, digests):
    return dict(rho=rho, t=t, phi=phi, salt=salt, origin=origin, digests=digests, pk=rho + ml.pack(ml.power2round(t)[0], 10), gid=H("group", [rho, t, phi, salt, origin, digests]))


def base(ok):
    if not ok:
        raise Refused("base")


class Run(Party):
    """One run. A cheater runs this code with lax set: it forms values as all do and makes no test."""

    def __init__(s, net, desc, form, i, seed, lax=False):
        super().__init__(net, i)
        s.desc, s.row, s.form, s.i, s.seed, s.lax, s.r, s.supply, s.named, s.since, s.began = desc, desc["row"], form, i, seed, lax, 0, [], [], None, None

    def need(s, **tests): return None if s.lax else super().need(**tests)
    def base(s, ok): base(ok or s.lax)
    def at(s, name, x, size=32): return H("draw", [s.run, name, x], size)
    def held(s, j): return [x for x in s.items if j in x[1]]
    def sealed(s, j): return [(l, x) for l in range(s.row.N) if l != j for x in s.items if x[1][0] == j and l in x[1]]

    def send(s, r, body, view):
        s.r, s.body = r, body
        return dict(body=body, sig=s.net.sign(identity(s.net, s.seed)[0], s.did, view, r, s.i, body))

    def end(s): s.r, s.run, s.seeds, s.dealt, s.k = -9, None, None, None, None

    def begin(s):
        """The first bytes of a request come in."""
        s.began = s.net.time

    @step("form?", "points?")
    def start(s, form=None, points=None):
        row, i = s.row, s.i
        base(s.r == 0)
        s.form = s.form if s.keeps("form from the caller") or form is None else form
        s.points = row.points if s.keeps("own points") or points is None else [tuple(x) for x in points]
        base(len(s.points) == row.N and all(unit(a) for a in s.points) and all(unit(rsub(a, b)) for a, b in combinations(s.points, 2)))
        s.items = [(("piece", m), U, m) for m, U in enumerate(row.hold)]  # name, holders, place
        if s.form == "points":
            s.need(room=row.N - row.f >= row.T)
            first = len(row.hold) if s.keeps("places after the pieces") else 0
            s.items += [(("mask", m), U, first + m) for m, U in enumerate(row.masks)] if s.keeps("masks on a ramp") else []
        s.did = did_of(s, s.desc, s.form)
        s.views = {0: s.did}
        s.run = H("run", [s.seed, s.did, s.supply.pop(0) if s.supply else s.net.rng.bytes(32)])
        s.coin, s.dealt = s.at("coin", 0), {x[0]: s.at("seed", x[2]) for x in s.items if x[1][0] == i}
        enc = {j: s.net.encaps(s.desc["eks"][j], s.at("kem-coins", j)) for j in range(row.N) if j != i}
        s.ss, cts = {j: e[1] for j, e in enc.items()}, [e[0] for e in enc.values()]
        return s.send(1, [H("coin-commitment", [s.did, i, cts, s.coin])] + cts, s.did)

    def shaped(s, r, j, b):
        row = s.row
        if r == 1:
            return isinstance(b, list) and len(b) == row.N and sized(b[0], 64) and listed(b[1:], row.N - 1, 32)
        if r in (2, 3):
            return listed(b, len(s.sealed(j)), 32) if r == 2 else listed(b, len(s.held(j)), 64)
        five = {"points": row.size(5), "bare": 64, "pads": 64 + row.size(1)}[s.form]
        return sized(b, {4: 32, 5: five, 7: row.size(1) + 32 if s.form == "bare" else 32}.get(r, 0))

    @step("entries", "fifth?", "now?")
    def take(s, entries, fifth=None, now=None):
        """Takes the entries of the round before. A failure of (V2) leaves the run as it was."""
        p, row, net = s.r, s.row, s.net
        base(1 <= p <= 8)
        if p == 7 and s.form == "bare" and not s.lax:
            s.since = net.time if s.since is None else s.since if s.keeps("a reading for each run") else net.last[s.i]
            time = net.time if s.keeps("a reading after the last byte") or s.began is None else s.began
            if (time if s.keeps("own clock") or now is None else now) - s.since >= LIMIT and s.keeps("time-out"):
                s.end()
                raise Refused("time-out")
        view = s.kid if p == 8 else s.views[p - 1]
        try:
            base(len(entries) == row.N and all(set(e) == {"body", "sig"} and s.shaped(p, j, e["body"]) for j, e in enumerate(entries)))
            signed = lambda: all(net.valid(s.desc["ids"][j], e["sig"], s.did, view, p, j, e["body"]) for j, e in enumerate(entries))
            if p == 5 and s.form == "points":
                s.need(signatures_on_values=signed, own_value=entries[s.i]["body"] == s.body)
            else:
                s.base(signed() and entries[s.i]["body"] == s.body)
        except Refused:
            if p == 7 and s.form == "bare" and not s.keeps("a refusal leaves the clock"):
                s.since = net.time
            raise
        if p == 8:
            s.r, s.cert = 9, dict(rec=s.rec, view1=s.views[1], sigs=[e["sig"] for e in entries])
            return s.cert
        s.views[p] = H("view", [view, p, [[e["body"], e["sig"]] for e in entries]])
        r = 8 if p == 5 and s.form == "points" else p + 1
        try:
            entry = s.next(r, [e["body"] for e in entries], s.views[p], fifth)
            if r == 8 and not s.lax:
                net.taken.append((net.time, True))
            return entry
        except Refused as e:
            if r == 8:
                net.taken.append((net.time, e.args[0] == "drop"))
            if r != 8 or e.args[0] == "drop" or s.keeps("false values end the run" if s.form == "points" else "a false opening ends the run"):
                s.end()
            raise

    def next(s, r, body, view, fifth):
        did, i, row, out = s.did, s.i, s.row, b""
        if r == 2:
            s.first = body
            got = {j: s.net.decaps(kem(s.net, s.seed)[0], body[j][1 + i - (i > j)]) for j in s.ss}
            s.k = {j: H("pair", [did, view, sorted((i, j)), s.ss[j] if i < j else got[j], got[j] if i < j else s.ss[j]], 32) for j in s.ss}
            out = [xor(s.dealt[x[0]], H("seal", [s.k[l], x[2]], 32)) for l, x in s.sealed(i)]
        if r == 3:
            s.seeds = {x[0]: s.dealt[x[0]] if x[1][0] == i else xor(body[x[1][0]][s.sealed(x[1][0]).index((i, x))], H("seal", [s.k[x[1][0]], x[2]], 32)) for x in s.held(i)}
            out = [H("seed-digest", [did, s.views[1], x[2], s.seeds[x[0]]]) for x in s.held(i)]
        if r == 4:
            same = lambda kind: all(body[j][s.held(j).index(x)] == body[i][s.held(i).index(x)] for x in s.held(i) if x[0][0] == kind for j in x[1])
            s.base(same("piece"))
            if s.form == "points":
                s.need(digests_of_mask_seeds=lambda: same("mask"))
            out = s.coin
        if r == 5:
            s.base(all(H("coin-commitment", [did, j, s.first[j][1:], c]) == s.first[j][0] for j, c in enumerate(body)))
            x = H("salt", [did, s.views[1], body], 96)
            s.salt, s.rho = x[:64], x[64:]
            out = s.value() if s.form == "points" else s.commit(s.masked(), s.at("commit-fresh", view))
        if r == 6:
            s.fifth = body
        if r == 7:
            out, s.since = s.opening, s.net.time if s.form != "bare" or s.keeps("clock from the opening") else None
            s.net.last[i] = s.net.time
        if r == 8:
            phi, img, ops = s.read_points(body) if s.form == "points" else s.read_openings(body, fifth)
            s.rec = record(s.rho, (img - image(s.rho, phi * row.back % Q)) % Q, phi, s.salt, did, [H("opening", [x]) for x in ops])
            for n, U, m in s.held(i) if s.form == "points" else []:  # without these rules the values go to a log that others read
                if not s.keeps("val of a piece stays secret" if n[0] == "piece" else "seeds of masks stay secret"):
                    s.net.logged[n] = row.piece(s.seeds[n], s.salt, m) % row.grid if n[0] == "piece" else s.seeds[n]
            s.seeds = {k: x for k, x in s.seeds.items() if k[0] == "piece"}
            if s.form == "bare" and not s.lax and not s.keeps("a taken request stops the clock") and s.net.time + LOAD - s.since >= LIMIT:
                raise Refused("drop")
            view = s.kid = kid_of(did, s.views[1], s.rec)
        return s.send(r, out, view)

    # Opened points.
    def mask(s, seed, m):
        x = np.frombuffer(H("point-mask", [seed, s.salt if s.keeps("salt in a mask") else b"", m], 28160 + 15360), np.uint8).astype(np.int64)
        a, b = x[:28160], x[28160:]
        v = (a[::2] + 256 * a[1::2] * s.keeps("two bytes for a value")) % M
        frac = v.reshape(2816, 5) if s.keeps("one build") or s.i != 1 else v.reshape(5, 2816).T
        return frac if s.keeps("masks in the whole ring") else frac * np.array(ONE), b.reshape(1536, 10) @ np.array([pow(256, k, Q) for k in range(10)]) % Q

    def terms(s, at, names):
        """The sum of the terms of the named seeds at the point of the party at: fractions, and images modulo q."""
        row, a, x = s.row, s.points[at], at + 1
        frac, sigma, img = np.zeros((2816, 5), np.int64), np.zeros(2816, np.int64), np.zeros(1536, np.int64)
        for name, U, m in s.items:
            out = [j for j in range(row.N) if j not in U]
            if name in names and name[0] == "piece":
                p = row.piece(s.seeds[name], s.salt, m)
                frac += np.outer(p % row.grid, rprod(rmul(rsub(s.points[j], a), rinv(s.points[j])) for j in out))
                sigma = (sigma + p % Q * (functools.reduce(lambda u, j: u * (j + 1 - x) * pow(j + 1, -1, Q) % Q, out, 1))) % Q
            elif name in names:
                mf, mi = s.mask(s.seeds[name], m)
                frac += mf @ times(rprod([a] + [rsub(a, s.points[j]) for j in out]))
                img = (img + mi * functools.reduce(lambda u, j: u * (x - j - 1) % Q, out, x)) % Q
        return frac % M, (img + image(s.rho, sigma * row.back % Q)) % Q

    def value(s): return s.row.pack(*s.terms(s.i, set(s.seeds)))
    def nodes(s, body): return [(s.points[j], j + 1) + s.row.unpack(x, 5) for j, x in enumerate(body)]

    def read_points(s, body):
        nodes, used = s.nodes(body), range(s.row.T if s.keeps("degree below T") else s.row.T + 1)
        off = misses(nodes, used).values()
        try:
            s.need(range_of_values=all((n[3] < Q).all() for n in nodes), degree_of_images=not any(b.any() for a, b in off),
                   degree_of_fractions=lambda: not any((a if s.keeps("all five coordinates") else a[:, 0]).any() for a, b in off))
        except Refused:
            s.named = named(s, s.row, nodes)
            raise
        frac, img = through([nodes[j] for j in used], (ZERO, 0))
        return frac[:, 0], img, body if s.keeps("values in the record") else []

    # Commitments.
    def masked(s):
        row = s.row
        sigma = sum((row.piece(s.dealt[x[0]], s.salt, x[2]) for x in s.items if x[0] in s.dealt), np.zeros(2816, np.int64))
        frac, img = sigma % row.grid, image(s.rho, sigma % Q * row.back % Q)
        for j, k in s.k.items():
            mk, sign = H("keygen-mask", [k, s.salt]), 1 if s.i < j else -1
            frac, img = (frac + sign * uniform(mk[:32], 2816, 0, row.grid)) % row.grid, (img + sign * uniform(mk[32:], 1536, 0, Q)) % Q
        return row.pack(frac, img)

    def digest(s, j, val, x):
        if s.form == "pads":
            return H("contribution", [s.did, s.views[4], j, x])
        parts = (("place", j), ("fraction", val[:-4416]), ("image", val[-4416:]))
        return H("contribution", [s.did, s.views[4]] + [y if s.keeps(name + " in the digest") else b"" for name, y in parts] + [x])

    def pad(s, j, key): return H("contribution-pad", [s.did, s.views[4], j, key], s.row.size(1))

    def commit(s, val, x):
        s.val, s.opening = val, val + x if s.form == "bare" else x
        return s.digest(s.i, val, x) + (b"" if s.form == "bare" else xor(val, s.pad(s.i, x)))

    def opened(s, j, five, seven):
        """The masked values of party j, and whether its opening fits its entry of round 5."""
        val = seven[:-32] if s.form == "bare" else xor(five[64:], s.pad(j, seven))
        return val, s.digest(j, val, seven[-32:]) == five[:64]

    def read_openings(s, body, fifth):
        five = s.fifth if s.form == "pads" or s.keeps("kept entries of round 5") or fifth is None else fifth
        base(len(five) == s.row.N and all(s.shaped(5, j, x) for j, x in enumerate(five)))
        ops = [s.opened(j, five[j], x) for j, x in enumerate(body)]
        vals = [s.row.unpack(val, 1) for val, _ in ops]
        fit, low = all(ok for _, ok in ops), all((v[1] < Q).all() for v in vals)
        if s.form == "pads":
            s.base(fit and low)
        else:
            s.need(digest_at_each_place=fit, range_of_openings=low)
        return sum(v[0][:, 0] for v in vals) % s.row.grid, sum(v[1] for v in vals) % Q, [val + x[-32:] for (val, _), x in zip(ops, body)]

    def report(s): return s.rec["gid"] if s.r == 9 else None

    def share(s, S):
        """The first part of the share in the signer set S, modulo q."""
        base(s.r == 9)
        return sum(s.row.piece(s.seeds[n], s.salt, m)[:1280] % Q * pow(len(set(U) & set(S)), -1, Q) % Q for n, U, m in s.held(s.i) if n[0] == "piece") % Q * s.row.back % Q


class Relying(Party):
    """CheckRecord, the group's word on the key in use, and a judge that names the sender of a false value."""

    def __init__(s, net, desc, form):
        super().__init__(net, "relying")
        s.desc, s.form = desc, form

    @step("rec", "view1", "sigs", "form?")
    def check(s, rec, view1, sigs, form=None):
        did = did_of(s, s.desc, s.form if s.keeps("form at CheckRecord") or form is None else form)
        own = record(*[rec[k] for k in ("rho", "t", "phi", "salt", "origin", "digests")])
        base(own["origin"] == did and len(sigs) == s.desc["row"].N and all(s.net.valid(s.desc["ids"][j], x, did, kid_of(did, view1, own), 8, j, b"") for j, x in enumerate(sigs)))
        return own["pk"]

    @step("gid", "reports")
    def publish(s, gid, reports):
        """The reports come from the parties, on the channel that they trust."""
        s.need(reports_of_all=reports == [gid] * s.desc["row"].N)
        return True

    @step("view", "entries", "views?", "ids?", "points?")
    def judge(s, view, entries, views=None, ids=None, points=None):
        row, did = s.desc["row"], did_of(s, s.desc, s.form)
        views = [view] * row.N if s.keeps("one view") or views is None else views
        ids = s.desc["ids"] if s.keeps("keys of the judge") or ids is None else ids
        points = range(1, row.N + 1) if s.keeps("points at the judge") or points is None else points
        base(sized(view, 64) and len(entries) == len(views) == len(ids) == len(set(points)) == row.N and all(sized(e["body"], row.size(5)) for e in entries))
        s.need(signatures_at_the_judge=lambda: all(s.net.valid(ids[j], e["sig"], did, views[j], 5, j, e["body"]) for j, e in enumerate(entries)))
        return named(s, row, [(bits(x), x) + row.unpack(e["body"], 5) for x, e in zip(points, entries)])
