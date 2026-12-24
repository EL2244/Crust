"""The game, the two kinds of values and the ideal set-up and key generation for packed_responses_inputs.py.

Forms: values are linear forms over a small field, six to a vector, and the rank of the view decides what shows. Values: full size, for a stock verifier.
"""
import importlib
from itertools import combinations
from math import exp, lcm, pi, sqrt

import numpy as np

from _inputs_kit import *
from _rime_turns import FAMILIES, PS

globals().update({k: getattr(importlib.import_module("_mldsa"), k) for k in "Q ZETAS expand_a mat_vec message_hash pk_encode power2round sample_in_ball stock_verify times".split()})
globals().update({k: getattr(importlib.import_module("_steer"), k) for k in ("Key", "combine", "steer")})
P, NONE = 2**255 - 19, bytes(48)
number = lambda m, *a: int.from_bytes(flow(40, *a), "little") % m
ints = lambda count, m, *a: (np.frombuffer(flow(8 * count, *a), "<u8") % np.uint64(m)).astype(np.int64)
sets = lambda among, size: [tuple(u) for u in combinations(sorted(among), size)]


def basis(xs, k, at, m):
    out = 1
    for i, x in enumerate(xs):
        out = out * ((at - x) * pow(xs[k] - x, -1, m) if i != k else 1) % m
    return out


def terms(xs, k, count):
    """The first coefficients of the Lagrange polynomial of xs[k], modulo P."""
    poly = [1]
    for i, x in enumerate(xs):
        if i != k:
            inv = pow(xs[k] - x, -1, P)
            poly = [(a - x * b) * inv % P for a, b in zip([0] + poly, poly + [0])]
    return (poly + [0] * count)[:count]


class Game(Net):
    """It logs honest nonces and responses, so that a play can ask what the view shows beyond the summed responses of releases."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.nonces, n.sent, n.listed, n.C, n.memo, n.tests = {}, {}, {}, frozenset(), {}, []

    def stream(n, key, count, *label):
        if key in n.known and (key, repr(plain(label)), 0) not in n.var:
            return np.array([Lin(int(x)) for x in ints(count, PRIME, key, label)], object)
        return super().stream(key, count, *label)

    def have(n, x): return x if x in n.close() else bytes(len(x))

    def releases(n):
        """Labels on which all honest workers have responded with their flags set: (message, coin, nonces, shift)."""
        return {k: v for k, v in n.sent.items() if set(v["by"]) >= set(v["W"]) - n.C and all(x[0] for x in v["by"].values()) and v["true"] and set(v.get("S", ())) - n.C <= n.listed.get(k, set())}

    def beyond(n, allowed, more=()):
        """The number of sums on the key and on honest nonces that the view fixes beyond those of allowed releases. more holds forms to add to the view."""
        forms, keyvars, tag = n.forms, n.keyvars, {}
        for name, y in n.nonces.items():
            tag[name] = np.array([Lin({10**6 + len(tag) * 99 + k: 1}) for k in range(len(y))], object)
        n.keyvars = keyvars + [k for t in tag.values() for x in t for k in x.c]
        total = lambda v: [x for x in sum(tag[name] + shift for _, name, shift in v["by"].values())]
        given = [x for v in allowed for x in total(v)]
        n.forms = given
        base = n.fixes()
        n.forms = forms + [a - b for name, y in n.nonces.items() for a, b in zip(y, tag[name])] + given + [x for v in more for x in total(v)]
        out = n.fixes() - base
        n.forms, n.keyvars = forms, keyvars
        return out

    def leaks(n): return n.beyond(n.releases().values()) > 0
    def falls(n): return n.fixes() >= Forms.d
    def opened(n, keep): return [v for v in n.releases().values() if keep(v) and n.beyond([]) == n.beyond([], [v])]      # the view holds the summed response


class Forms:
    d, cells, mod, p1, p2 = 6, 8, 1024, PRIME, PRIME

    def __init__(r, n, row): r.n, r.row = n, row
    def stream(r, key, m, count, *label): return r.n.stream(key, count, *label)
    def times(r, c, v): return np.array([sum(v[(a - b) % r.d] * (c[b] if b <= a else -c[b]) for b in range(r.d)) for a in range(r.d)], object)
    def challenge(r, tilde): return ints(r.d, PRIME, "c", tilde)
    def piece(r, hidden): return r.n.secret(2 * r.d) if hidden else np.array([Lin(int(x)) for x in r.n.rng.integers(0, PRIME, 2 * r.d)], object)
    def public(r, pieces): return dict(pk=r.n.rng.bytes(32), frac=(0, 0))
    def share(r, held): return (lambda x: (x[:r.d], x[r.d:], None))(sum((x * pow(count, -1, PRIME) for x, count in held), np.array([Lin(0)] * 2 * r.d, object)))
    def mu(r, pub, msg): return H("mu", pub["pk"], msg)
    def zero(r): return np.array([Lin(0)] * r.d, object)

    def nonce(r, pub, own, cls, *label):
        """Gives the nonce as (low part, high part, integers) and its cells, or None if the coin drops the draw."""
        if r.row["grid"] and number(4, "keep", own, label) == 0:
            return None
        return (cls, r.n.stream(own, r.d, "high", label), None), ints(r.cells, r.mod, "cells", own, label)

    def pick(r, pub, mu, total, count, late, file):
        tilde = flow(48, "pick", mu, total % r.mod, late, file)
        return None if tilde[47] < 16 else (tilde, r.challenge(tilde), 0, None)

    def accept(r, y, share, c, coins): return number(1000, coins) < 1000 * r.row["p"]
    def finish(r, pub, msg, pick, low, high, want): return bool((low == want[0]).all() and (high == want[1]).all())


def on_coset(rng, offset, step, sigma, span):
    x = ((offset + step // 2) % step - step // 2)[:, None] + step * np.arange(-span, span + 1)
    w = np.exp(-x**2 / (2 * sigma**2)).cumsum(1)
    return x[np.arange(len(x)), (w < rng.random(len(x))[:, None] * w[:, -1:]).sum(1)]


class Values:
    d, cells = 1280, 1536

    def __init__(r, n, row):
        r.n, r.row, r.p1, r.p2, r.V, r.L = n, row, row["p1"], row["p2"], row["V"], row["grid"]
        r.mod, r.scale = 16 * r.L if r.L else 1024, 1024 if row["base"] == "ramp" else 1
        r.D = r.scale * lcm(*range(1, row["N"] - row["n"] + 2))

    def stream(r, key, m, count, *label): return ints(count, m, key, label)
    def times(r, c, v): return times(c, v)
    def challenge(r, tilde): return sample_in_ball(PS, tilde)
    def mu(r, pub, msg): return message_hash(pub["pk"], b"", msg)
    def zero(r): return np.zeros(r.d, np.int64)

    def piece(r, hidden):
        if r.scale == 1:
            return r.n.rng.integers(-4, 5, 2816)
        return np.rint(r.n.rng.normal(size=2816) * np.repeat([7.04, 1.403], [1280, 1536]) * 1024 / sqrt(10)).astype(np.int64)

    def public(r, pieces):
        total, rho = sum(pieces), r.n.rng.bytes(32)
        s, frac, a = total // r.scale, (total % r.scale)[:1280], expand_a(PS, rho)
        t1, t0 = power2round((mat_vec(a, s[:1280] % Q, ZETAS) + s[1280:]) % Q)
        key = Key(PS, a, t0, int(sqrt(r.row["n"] * (r.V + (0 if r.L else 5592406)))))
        first = Key(PS, a, t0, key.hidden)
        first.r2 = 0      # all scores are equal, so the first value that passes the filter is picked
        return dict(pk=pk_encode(rho, t1), a=a, t1=t1, key=key, first=first, frac=tuple(frac * pow(r.scale, -1, m) % m for m in (r.p1, r.p2)))

    def share(r, held):
        x = sum(x * (r.D // r.scale // count) for x, count in held)
        return x[:1280] % r.p1 * pow(r.D, -1, r.p1) % r.p1, x[:1280] % r.p2 * pow(r.D, -1, r.p2) % r.p2, x

    def nonce(r, pub, own, cls, *label):
        rng = np.random.default_rng(number(2**128, own, label))
        y = on_coset(rng, cls % r.p1, r.p1, sqrt(32 * r.V), 12)
        a = mat_vec(pub["a"], y % Q, ZETAS)
        if not r.L:
            e = np.rint(rng.normal(size=1536) * sqrt(r.V)).astype(np.int64)
            w = (a + e) % Q
            return (y, y, np.concatenate([y, e])), (w + (w >> 10)) >> 13
        step = (Q - 1) // r.mod
        ripple = 2 * exp(-2 * pi**2 * r.V / step**2)
        if rng.random() >= np.exp(np.log((1 + ripple * np.cos(2 * pi * a / step)) / (1 + ripple)).sum()):
            return None
        index = (np.rint(a / step).astype(np.int64)[:, None] + np.arange(-8, 9)) % r.mod
        e = (index * step - a[:, None] + Q // 2) % Q - Q // 2
        w = np.exp(-e**2 / (2 * r.V)).cumsum(1)
        at = np.arange(1536), (w < rng.random(1536)[:, None] * w[:, -1:]).sum(1)
        return (y, y, np.concatenate([y, e[at]])), index[at]

    def pick(r, pub, mu, total, count, late, file):
        name = H(mu, total % r.mod, late)
        if name not in r.n.memo:
            x = total % r.mod
            w = x * ((Q - 1) // r.mod) if r.L else ((2 * x + count) * Q >> 11) % Q
            more = ints(1281, 9 * 256, "late", late) if late else np.full(1281, 4)
            shift = more[:1280] % 9 - 4
            p = steer(pub["first" if late and more[1280] % 256 == 0 else "key"], mu, (w + mat_vec(pub["a"], shift % Q, ZETAS)) % Q)
            r.n.memo[name] = p and (p[2], p[3], p[0] + shift, p[1])
        return r.n.memo[name]

    def accept(r, y, share, c, coins):
        """Rime's test in floats in turns. On a ramp and in Pingo a coin stands for the test."""
        if r.row["base"] != "turns":
            return number(1000, coins) < 1000 * r.row["p"]
        v = times(c, share[2]) / r.D
        return number(10**9, coins) < 1e9 * r.row["p"] * exp(min(9, -np.sum((y[2] * v + v * v / 2) / np.repeat([32 * r.V, r.V], [1280, 1536]))))

    def finish(r, pub, msg, pick, low, high, want):
        z = low % r.p1 + r.p1 * ((high - low % r.p1) % r.p2 * pow(r.p1, -1, r.p2) % r.p2)
        out = combine(PS, pub["a"], pub["t1"], pick[3], pick[0], pick[1], ((z + r.p1 * r.p2 // 2) % (r.p1 * r.p2) - r.p1 * r.p2 // 2) % Q)
        if out is not None:
            r.n.memo.setdefault("signed", []).append(stock_verify(PS, pub["pk"], b"", msg, out) and not stock_verify(PS, pub["pk"], b"", msg + b"!", out))
        return out is not None and r.n.memo["signed"][-1]


FANO, AFFINE = (tuple(tuple(sorted(x + 1 for x in b)) for b in FAMILIES[k][2]) for k in ("Fano plane", "affine plane"))
apart = lambda N, teams: tuple(tuple(sorted(set(range(1, N + 1)) - set(t))) for t in teams)


def row(base, **change):
    """A row: all numbers of a key and its form. Parties are numbered from 1, and blocks are the sets that miss a piece."""
    out = dict(base=base, N=7, f=2, T=5, T0=5, TO=5, n=3, blocks=FANO, teams=None, seeds="set-up", universe="all", rounds=3, gates="gates", helpers=False, lists=False,
               J=2, p=0.487, K=32, grid=31, V=170000000, p1=53831, p2=23, lanes=None, file=False)
    if base == "ramp":
        out.update(n=5, seeds="pieces", universe="signers", p=0.79, grid=0, V=95000000, p1=36151, p2=29)
    if base == "pingo":
        out.update(T=7, T0=3, TO=7, teams=((1, 2, 3), (4, 5), (6, 7)), seeds="roots", universe="signers", p=0.6, grid=0, V=165000000, p1=45587, p2=23)
    out.update(change)
    if base == "ramp" and "blocks" not in change:
        out["blocks"] = tuple(sets(range(1, out["N"] + 1), out["T"] - 1))
    if out["teams"]:
        out["blocks"] = apart(out["N"], out["teams"])
    out["lanes"] = out["lanes"] or tuple(range(100, 100 + out["TO"] - out["f"]))
    return out


def setup(n, parties, holders, f, origin="own run", name=None):
    """The ideal set-up: each party that is given stores its seeds under the name. holders lists who stands at each number. A stranger, or a dealer that cheats, tells its seeds."""
    name = name or n.rng.bytes(32)
    seeds = {u: n.rng.bytes(32) for u in sets(range(1, len(holders) + 1), f)}
    for u, k in seeds.items():
        if origin == "liar" or any(h == "stranger" or h in n.C for j, h in enumerate(holders, 1) if j not in u):
            n.tell(k)
    for p in parties:
        p.setups.setdefault(name, dict(origin=origin, f=f, holders=tuple(holders), seeds={u: k for u, k in seeds.items() if holders.index(p.i) + 1 not in u}))
    return name


def generate(n, parties, desc, r, ring):
    """The ideal key generation of the base. It runs once all honest parties have taken the description, and writes each store."""
    if not all(p.take(desc=desc) for p in parties.values()):
        return None
    gid, everyone = H("gid", desc, n.rng.bytes(32)), set(parties)
    hidden = lambda u: not n.C - set(u)
    ring = ring(n, r)
    pieces = [ring.piece(hidden(u)) for u in r["blocks"]]
    roots = sets(everyone, r["n"] - 1) if r["base"] == "pingo" else r["blocks"]
    seeds, pair, pub = [(u, n.rng.bytes(32)) for u in roots], {u: n.rng.bytes(32) for u in sets(everyone, 2)}, ring.public(pieces)
    n.tell(*[k for u, k in seeds if not hidden(u)], *[k for u, k in pair.items() if n.C & set(u)])
    for i, p in parties.items():
        p.store[gid] = dict(desc=desc, ring=ring, pub=pub, own=p.fresh(), pair={l: pair[min(i, l), max(i, l)] for l in everyone - {i}},
                            pieces=[(u, None if i in u else x) for u, x in zip(r["blocks"], pieces)], seeds=[(u, k) for u, k in seeds if i not in u])
    return gid
