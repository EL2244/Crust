"""The game, the two kinds of values and the ideal key generation for ogive_options.py.

Forms: values are linear forms over a small field, six to a vector, and flags are coins. Values: full size, for a stock verifier, with SteerC of specs/glaze-centred.md on a file.
The game logs what lies under each key. So a play can ask which bodies and slots the view opens, and which sums on key and nonces it fixes.
"""
from itertools import combinations
from math import exp, isqrt, pi, sqrt

import numpy as np

import committees_toy as ct
from _inputs_kit import *

ml, st, PS, Q, P = ct.ml, ct.st, ct.PS, ct.Q, 1048573
FILE, LANES = 24 * 17, (100, 101, 102)
number = lambda m, *a: int.from_bytes(flow(40, *a), "little") % m
ints = lambda count, m, *a: (np.frombuffer(flow(8 * count, *a), "<u8") % np.uint64(m)).astype(np.int64)
signs = lambda tilde: 2 * ints(16, 2, "signs", tilde) - 1
lean = lambda key, toss, j: np.random.default_rng(number(2**64, "lean", key, toss, j)).standard_normal(16)      # the part of a score that reads the challenge
xors = lambda *x: functools.reduce(xor, x)


def basis(xs, k, at, m):
    out = 1
    for i, x in enumerate(xs):
        out = out * ((at - x) * pow(xs[k] - x, -1, m) if i != k else 1) % m
    return out


class Game(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.C, n.rows, n.boxes, n.vault, n.flags, n.listed, n.lists, n.nonces, n.shifts, n.picks, n.signed = frozenset(), set(), [], {}, {}, {}, {}, {}, {}, {}, []
        n.true, n.coins = {}, {}

    def joint(n, parents, *label):
        """A hash of secret parents and public labels."""
        out = H(parents, label)
        n.rule(parents, out)
        return out

    def close(n):
        more = True
        while more:
            more, n.follows = False, list(dict.fromkeys(x for x in n.follows if x[1] not in n.known))
            for parents, child in n.follows:
                if all(p in n.known for p in parents):
                    n.known.add(child)
                    more = True
        return n.known

    def settle(n):
        while True:
            known = n.close()
            new = [b for b in n.boxes if not b["open"] and all(p in known for p in b["under"])]
            if not new:
                return known
            for b in new:
                b["open"] = True
                n.show(b["holds"])

    def have(n, x): return x if x in n.settle() else bytes(len(x))
    def opened(n, kind): return n.settle() and [b for b in n.boxes if b["open"] and b["watched"] and b["kind"] == kind]

    def first(n, d):
        """The first joint pass on d, if all groups have flags on it and all honest parties have listed."""
        d1, S, groups, size = n.lists[d]
        if set(S) - n.C <= n.listed[d1]:
            return next((k for k in range(size) if all(n.flags.get((d, g, k)) for g in groups)), None)

    def dead(n): return [b for b in n.opened("body") if (k := n.first(b["d"])) is not None and b["k"] > k]

    def stray(n):
        """Bodies that open on a false coin, or before all honest parties have listed."""
        false = lambda d: not set(n.lists[d][1]) - n.C <= n.listed[n.lists[d][0]] or any(n.true.get((n.lists[d][0], G), x) != x for G, x in n.coins[d].items())
        return [b for b in n.opened("body") if false(b["d"])]

    def sees(n, x):
        """The view fixes each entry of x."""
        n.settle()
        forms, keyvars, var, tags = n.forms, n.keyvars, n.var, [10**6 + k for k in range(len(x))]
        n.forms, n.keyvars, n.var = forms + [a - Lin({t: 1}) for a, t in zip(x, tags)], tags, {**var, **{(b"", "key", v): v for v in keyvars}}
        out = n.fixes() == len(x)
        n.forms, n.keyvars, n.var = forms, keyvars, var
        return out

    def rejected(n): return [b for b in n.opened("slot") if any(n.watch(g) and not n.flags[b["d"], g, b["k"]] for g in n.lists[b["d"]][2])]

    def twice(n):
        """A nonce whose flag shows on two challenges."""
        seen = {}
        return any(seen.setdefault(b["name"], b["tilde"]) != b["tilde"] for b in n.opened("body"))

    def beyond(n):
        """The number of sums on the key and on hidden nonces that the view fixes beyond the summed responses at first passes."""
        n.settle()
        forms, keyvars, tag = n.forms, n.keyvars, {}
        for name, y in n.nonces.items():
            tag[name] = np.array([Lin({10**6 + len(tag) * 99 + k: 1}) for k in range(len(y))], object)
        given = [x for (d, k), by in n.shifts.items() if k == n.first(d) for x in sum(tag[name] + shift for name, shift in by.values())]
        n.keyvars, n.forms = keyvars + [k for t in tag.values() for x in t for k in x.c], given
        base = n.fixes()
        n.forms = forms + [a - b for name, y in n.nonces.items() for a, b in zip(y, tag[name])] + given
        out = n.fixes() - base
        n.forms, n.keyvars = forms, keyvars
        return out

    def falls(n):
        """The view fixes each value in the first part of the key, modulo p1 in the packed form."""
        return n.sees(n.first_part)


def rank(file, w, values):
    """The rule of a file: a vector for each of 16 opened sums, and one for all others. The pick is the value that leans most along it."""
    table = {file[x:x + 8]: np.frombuffer(file[x + 8:x + 24], np.int8).astype(int) for x in range(0, FILE, 24)}
    g = table.get(H(w)[:8], table[file[:8]])
    return max(values, key=lambda v: (int(g @ signs(v)), H(file, v)))


class Forms:
    d, cells, mod, P, p1, p2, size = 6, 12, 1024, PRIME, PRIME, PRIME, FILE

    def __init__(r, n, row): r.n, r.row = n, row
    def file(r): return r.n.rng.bytes(FILE)
    def stream(r, key, m, count, *label): return r.n.stream(key, count, *label)
    def times(r, c, v): return np.array([sum(v[(a - b) % r.d] * (c[b] if b <= a else -c[b]) for b in range(r.d)) for a in range(r.d)], object)
    def piece(r, hidden): return r.n.secret(2 * r.d) if hidden else np.array([Lin(int(x)) for x in r.n.rng.integers(0, PRIME, 2 * r.d)], object)
    def public(r, pieces): return dict(pk=r.n.rng.bytes(32), s=None)
    def mu(r, pub, msg): return H("mu", pub["pk"], msg)
    def low(r, x): return x[:r.d]
    def high(r, x): return x[r.d:]
    def index(r, x): return x % r.mod
    def opened(r, x, count): return x % r.mod
    def accept(r, y, x, L, pick, coins): return int(number(1000, coins, pick[0]) < 1000 * r.row["p"])

    def nonce(r, pub, key, cls, *label):
        if r.row["grid"] and number(3, "keep", key, label) == 0:
            return None
        y = r.n.stream(key, r.d, "nonce", label)
        return np.r_[y if cls is None else cls, y], ints(r.cells, r.mod, "cells", key, label)

    def values(r, mu, w, late, count): return [flow(48, "value", mu, w, late, x) for x in range(count)]

    def pick(r, pub, mu, w, late, file):
        tilde = rank(file, w, r.values(mu, w, late, 64)) if file else r.values(mu, w, late, 1)[0]
        return None if number(32, mu, w, late) == 0 else (tilde, ints(r.d, PRIME, "c", tilde))

    def finish(r, pub, msg, pick, z, want):
        return all(bool((a == b).all()) for a, b in zip(z, want))


class Centred:
    """Centre and SteerC of specs/glaze-centred.md, sections 4 and 5, on the tables of one file. The filter is that of the row."""

    def __init__(t, file, key):
        b, signed = np.frombuffer(file, np.uint8).astype(np.int64), lambda x, n: (x + 2**(n - 1)) % 2**n - 2**(n - 1)
        t.dual, mu = np.stack([b[:65536] & 15, b[:65536] >> 4], 1).reshape(512, 256), np.frombuffer(file, "<i2", 79776, 65536).astype(np.int64)
        t.mu, y = np.split(mu, np.cumsum(511 - np.arange(191))), signed(b[225088:].reshape(513, 256, 3) @ [1, 256, 65536], 24)
        t.y, t.v0, t.key, t.signed, t.a0 = y[:512], y[512], key, signed, np.ascontiguousarray(key.ahat[:, :1])
        p = st.phase(PS, t.column(t.v0)).reshape(6, 256)
        t.cb = (((np.concatenate([p, -p, p], 1) + 8) >> 4) % 256).astype(np.int32)

    def column(t, y): return ml.mat_vec(t.a0, y % Q, ml.ZETAS)

    def centre(t, w):
        g = (t.dual @ ((st.phase(PS, w) + 128 >> 8) % 16) + 8) % 16 - 8
        for j in range(191, -1, -1):
            g[j] = t.signed(g[j] - 16 * (t.signed(512 * g[j] + t.mu[j] @ g[j + 1:] + 4096, 32) >> 13), 16)
        return t.signed(g @ t.y, 24) >> 4

    def steer(t, mu, w, first):
        """The offset, the high bits and the challenge, or None. first is the first entry of the opened sum."""
        dev, best = t.key.hidden, None
        v = [(w + st.turn(t.key.a[1], b)) % Q for b in range(8)]
        y = [t.centre(x[:256]) for x in v]
        ca = np.stack([((st.phase(PS, (a + t.column(b)) % Q) + 8 >> 4) % 256).reshape(6, 256) for a, b in zip(v, y)])
        b, e = divmod(st.least_score(ca.astype(np.int32), t.cb, ((isqrt(dev**2 + PS.tau * 2**26 // 12) * 24 // 10 << 16) // Q) >> 4, 512), 512)
        u = np.r_[ml.centred(y[b] + st.turn(t.v0, e)), np.arange(256) == b, np.zeros(768, np.int64)]
        hi, lo = ml.decompose(PS, (v[b] + t.column(u[:256])) % Q)
        near, r1 = np.argsort(-abs(lo), kind="stable")[:6], dev * 24 // 10
        for choice in range(64):
            move = np.zeros(1536, np.int64)
            move[near] = (choice >> np.arange(6) & 1) * np.where(lo[near] >= 0, 1, -1)
            w1 = (hi + move) % 16
            tilde = hashlib.shake_256(mu + ml.w1_encode(PS, w1)).digest(48)
            if not st.admissible(PS, c := ml.sample_in_ball(PS, tilde)):
                continue
            if first % 16 == 0:
                return u, w1, tilde, c
            g = PS.gamma2 - abs(lo - 2 * PS.gamma2 * move + ml.times(c, t.key.t0))
            cost = np.maximum(r1 - abs(g), 0)**2
            score = int(np.where(g >= 0, cost, 2 * r1 * r1 - cost).sum())
            if best is None or score < best[0]:
                best = score, u, w1, tilde, c
        return best and best[1:]


class Values:
    d, cells, P, size = 1280, 1536, P, 619072

    def __init__(r, n, row):
        r.n, r.row, r.p1, r.p2, r.V, r.memo, r.tables = n, row, row["p1"], row["p2"], row["V"], {}, {}
        r.mod, r.sigma = 16 * row["grid"] or 1024, np.repeat([sqrt(32 * r.V), sqrt(r.V)], [1280, 1536])

    def file(r):
        """A file that centres nothing and holds a short vector v0 with three terms. Each string of this length decodes, and under such a file attempts still sign."""
        v0 = np.zeros((256, 3), np.uint8)
        v0[r.n.rng.permutation(256)[:3], 0] = 1
        return bytes(r.size - 768) + v0.tobytes()

    def stream(r, key, m, count, *label): return ints(count, m, key, label)
    def times(r, c, v): return ml.times(c, v)
    def piece(r, hidden): return r.n.rng.integers(-4, 5, 2816)
    def mu(r, pub, msg): return ml.message_hash(pub["pk"], b"", msg)
    def low(r, x): return x[:1280]
    def high(r, x): return x[:1280]
    def index(r, x): return x % r.mod if r.row["grid"] else ct.cell(x % Q)
    def opened(r, x, count): return x % r.mod * ((Q - 1) // r.mod) if r.row["grid"] else ((2 * (x % 1024) + count) * Q >> 11) % Q

    def public(r, pieces):
        s, rho = sum(pieces), r.n.rng.bytes(32)
        a = ml.expand_a(PS, rho)
        t1, t0 = ml.power2round((ml.mat_vec(a, s[:1280] % Q, ml.ZETAS) + s[1280:]) % Q)
        return dict(pk=ml.pk_encode(rho, t1), a=a, t1=t1, steer=st.Key(PS, a, t0, r.row["hid"]))

    def nonce(r, pub, key, cls, *label):
        rng = np.random.default_rng(number(2**128, key, label))
        if cls is None:
            y = np.rint(rng.standard_normal(1280) * r.sigma[0]).astype(np.int64)
        else:
            x = ((cls + r.p1 // 2) % r.p1 - r.p1 // 2)[:, None] + r.p1 * np.arange(-12, 13)
            w = np.exp(-x**2 / (64 * r.V)).cumsum(1)
            y = x[np.arange(1280), (w < rng.random(1280)[:, None] * w[:, -1:]).sum(1)]
        a = ml.mat_vec(pub["a"], y % Q, ml.ZETAS) % Q
        if not r.row["grid"]:
            e = np.rint(rng.standard_normal(1536) * r.sigma[-1]).astype(np.int64)
            return np.r_[y, e], (a + e) % Q
        step = (Q - 1) // r.mod
        near = (a // step)[:, None] + np.arange(-7, 9)
        e = near % r.mod * step + near // r.mod * Q - a[:, None]
        w = np.exp(-e**2 / (2 * r.V)) * step / sqrt(2 * pi * r.V)
        if rng.random() >= np.prod(w.sum(1) / (1 + 2.01 * exp(-2 * pi**2 * r.V / step**2) + 1e-7)):
            return None
        at = np.arange(1536), (w.cumsum(1) < (rng.random(1536) * w.sum(1))[:, None]).sum(1)
        return np.r_[y, e[at]], near[at] % r.mod

    def pick(r, pub, mu, w, late, file):
        if file and file not in r.tables:
            r.tables[file] = Centred(file, pub["steer"])
        if (name := (H(mu, w, late), file and id(r.tables[file]))) not in r.memo:
            shift = ints(1280, 65, "shift", late) - 32 if file else ints(1280, 9, "shift", late) - 4
            v = (w + ml.mat_vec(pub["a"], shift % Q, ml.ZETAS)) % Q
            x = r.tables[file].steer(mu, v, np.flatnonzero(r.opened(np.arange(r.mod), 2) == w[0])[0]) if file else st.steer(pub["steer"], mu, v)
            r.memo[name] = x and (x[2], x[3], x[0] + shift, x[1])
        return r.memo[name]

    def accept(r, y, x, L, pick, coins):
        v = ml.times(pick[1], x) / L / r.sigma
        return int(number(10**9, coins) < 1e9 * exp(min(9, -(y / r.sigma) @ v - v @ v / 2)) / r.row["M"])

    def finish(r, pub, msg, pick, z, want):
        if len(z) == 2:
            m, z = r.p1 * r.p2, z[0] % r.p1 + r.p1 * ((z[1] - z[0] % r.p1) % r.p2 * pow(r.p1, -1, r.p2) % r.p2)
        else:
            m, z = P, z[0]
        out = st.combine(PS, pub["a"], pub["t1"], pick[3], pick[0], pick[1], ((z + pick[2] + m // 2) % m - m // 2) % Q)
        if out:
            r.n.signed.append(ml.stock_verify(PS, pub["pk"], b"", msg, out) and not ml.stock_verify(PS, pub["pk"], b"", msg + b"!", out))
        return bool(out) and r.n.signed[-1]


def row(form, **change):
    """A description: the row with form and options, then T and the teams. Parties are numbered from 1."""
    out = dict(form=form, f=1, N=4, T=3, teams=((1, 2), (3, 4)), slots=False, packed=False, file=False, universe=None, grid=0, p=0.7, V=222800000, hid=21372, M=1.6, p1=PRIME, p2=PRIME)
    if form == "groups":
        out.update(f=2, N=9, T=5, teams=((1, 2, 3), (4, 5, 6), (7, 8, 9)), p=0.6)
    if form in ("three", "joint"):
        out.update(teams=None, slots=form == "three", p=0.65)
    out.update(change)
    return out


digest = lambda r: H({k: v for k, v in r.items() if k not in ("T", "teams")})


def generate(n, kind, r, C=(), ring=Forms, listed=True):
    """The ideal key generation and set-up. They run once all honest parties have taken the description, and write each store."""
    n.C, everyone = frozenset(C), range(1, r["N"] + 1)
    if listed:
        n.rows.add(digest(r))
    parties = {i: kind(n, i, i in n.C) for i in everyone}
    if not all(p.take(desc=r) for p in parties.values()):
        return None
    ring, holders = ring(n, r), r["teams"] or [tuple(set(everyone) - {u}) for u in everyone]
    pieces, seeds = [ring.piece(not n.C & set(h)) for h in holders], [n.rng.bytes(32) for h in holders]
    pair, sigma, every = {u: n.rng.bytes(32) for u in combinations(everyone, 2)}, {u: n.rng.bytes(32) for u in everyone}, n.rng.bytes(32)
    n.tell(*[k for h, k in zip(holders, seeds) if n.C & set(h)], *[k for u, k in pair.items() if n.C & set(u)], *[k for u, k in sigma.items() if n.C - {u}], *[every] * bool(n.C))
    clean = [h for h in holders if not n.C & set(h)]
    n.watch = lambda G: not n.C & set(G) if not r["teams"] else bool(clean) and set(G) <= set(clean[0])
    gid, pub, n.total = H("gid", r, n.rng.bytes(32)), ring.public(pieces), sum(pieces)
    n.first_part = ring.low(n.total) if r["packed"] else ring.high(n.total)
    for i, p in parties.items():
        p.key = dict(gid=gid, row=r, ring=ring, pub=pub, own=p.fresh(), every=every, pair={l: pair[min(i, l), max(i, l)] for l in everyone if l != i},
                     pieces={t: x for t, (h, x) in enumerate(zip(holders, pieces)) if i in h}, seeds={t: x for t, (h, x) in enumerate(zip(holders, seeds)) if i in h},
                     sigma={u: k for u, k in sigma.items() if u != i})
    return parties
