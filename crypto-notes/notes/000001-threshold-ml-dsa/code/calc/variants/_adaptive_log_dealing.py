"""The lasting dealing (proofs/adaptive-gyre.md, Table C): processes that take messages. Used by adaptive_log_inputs.py.

The extension field is the prime field, a tree is the hash of a list, and holds of DEAL and FIX are ideal: a session has one held digest and one held FIX.
Values are linear forms, or numbers if the net is real. Keys of streams are polynomials modulo a larger prime, and f + 1 points give all.
"""
from itertools import combinations

from _inputs_kit import *

KP, V, ROWS = 2 ** 61 - 1, 2, 8
tok = lambda k: b"k" + int(k).to_bytes(8, "little")
nums = lambda n, *a: [int.from_bytes(flow(8, "n", i, a), "little") % PRIME for i in range(n)]


def lag(xs, x, i, p=PRIME):
    out = 1
    for y in xs:
        if y != i:
            out = out * (x - y) * pow(i - y, -1, p) % p
    return out


def read(pts, x, p=PRIME): return sum((v * lag(pts, x, i, p) for i, v in pts.items()), 0) % p
def vec(pts, x): return [read({i: v[u] for i, v in pts.items()}, x) for u in range(len(next(iter(pts.values()))))]
def at(c, x, p=PRIME): return sum((v * pow(x, g, p) for g, v in enumerate(c)), 0) % p
def plus(a, b, t=1): return [(x + t * y) % PRIME for x, y in zip(a, b, strict=True)]


def coefs(pts):
    """Coefficients of the polynomial through these points."""
    out = [0] * len(pts)
    for i, v in pts.items():
        c = [1]
        for y in pts:
            if y != i:
                c = [((c[g - 1] if g else 0) - y * (c[g] if g < len(c) else 0)) * pow(i - y, -1, PRIME) % PRIME for g in range(len(c) + 1)]
        out = [(o + v * t) % PRIME for o, t in zip(out, c)]
    return out


def decode(pts, f):
    """The f + 1 vectors that fix the polynomials on which 2f + 1 vectors lie."""
    for S in combinations(sorted(pts), f + 1):
        base = {i: pts[i] for i in S}
        if len({len(v) for v in base.values()}) == 1 and sum(vec(base, i) == v for i, v in pts.items()) >= 2 * f + 1:
            return base


class Log(Net):
    real = False

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.polys, n.convicted = [], set()

    def stream(n, key, count, *label): return nums(count, key, label) if n.real else list(super().stream(key, count, *label))
    def secret(n, count): return [int(x) for x in n.rng.integers(PRIME, size=count)] if n.real else list(super().secret(count))
    def hidden(n, count): return n.stream(n.rng.bytes(32), count, "hidden")

    def keys(n, key, f, N, *label):
        c = [int.from_bytes(flow(8, "poly", key, label, g), "little") % KP for g in range(f + 1)]
        pts = [tok(at(c, x, KP)) for x in range(N + 1)]
        n.polys.append((pts, f)), [n.rule((key,), p) for p in pts]
        return c

    def close(n):
        while True:
            size = len(super().close())
            [n.known.update(pts) for pts, f in n.polys if sum(p in n.known for p in pts) > f]
            if len(n.known) == size:
                return n.known

    def knows(n, vals):
        """Each form holds only numbers and values of streams whose keys the adversary knows."""
        known = n.close()
        hidden = {v for (k, _, _), v in n.var.items() if k not in known} | set(n.keyvars)
        return not n.real and not any(x.c.keys() & hidden for x in vals)

    def seal(n, vals, seed, *label):
        if n.real:
            return xor(b"".join(int(v).to_bytes(2, "little") for v in vals), flow(2 * len(vals), seed, label))
        return plus(vals, n.stream(seed, len(vals), *label))

    def unseal(n, box, seed, *label):
        if n.real:
            raw = xor(box, flow(len(box), seed, label))
            return [int.from_bytes(raw[i:i + 2], "little") % PRIME for i in range(0, len(raw), 2)]
        return plus(box, n.stream(seed, len(box), *label), -1)


def after(i, places, count): return tuple(sorted(sorted(places, key=lambda l: (l - i - 1) % 1000)[:count]))
def columns(vals, f): return [[vals[0]] + [0] * f] + [(vals[u:u + f + 1] + [0] * f)[:f + 1] for u in range(1, len(vals), f + 1)]
def cut(vals, f, h): return [at(c, h) for c in columns(vals, f)]
def total(vals, f, beta): return [sum((b * c[g] for b, c in zip(beta, columns(vals, f))), 0) % PRIME for g in range(f + 1)]
def score(t, ups): return sum((u * x for u, x in zip(ups, t)), 0) % PRIME


class Part:
    """A header with the names, places and sizes under which it is tested. All tests of D7 are here."""

    def __init__(s, net, names, chain, i, places, f, count, head):
        s.net, s.names, s.i, s.places, s.f, s.count, s.head = net, names, i, places, f, count, head
        s.beta = [1] + nums(len(columns([0] * count, f)) - 1, names, chain, i, head["Z"], head["roots"])
        s.ups = [1] + nums(f, names, chain, i, head["Z"], head["roots"], head.get("troot"))

    def flow(s, l, k0): return s.net.stream(tok(k0), s.count, s.names, s.i, l, "point")
    def leaf(s, l, h, k, cuthash): return H("leaf", s.names, s.i, l, h, k, cuthash)
    def keyhash(s, l, k0): return H("key", s.names, s.i, l, k0)
    def leaves(s, l, key, item): return [s.leaf(l, h, at(key, h, KP), H("cut", cut(item, s.f, h))) for h in s.places]
    def root(s, l, key, item): return H(s.leaves(l, key, item), s.keyhash(l, key[0]))
    def shaped(s): return len(s.head["Z"]) == s.f and set(s.head["Z"]) <= set(s.places) - {s.i} and len(s.head["Sigma"]) == s.f + 1 and sorted(s.head["roots"]) == [l for l in s.places if l != s.i]
    def weigh(s, vals): return score(total(vals, s.f, s.beta), s.ups)
    def rooted(s, l, t, path): return len(t) == s.f + 1 and (not any(x != 0 for x in t) if l in s.head["Z"] else H(path) == s.head["troot"] and path.get(l) == H("total", s.names, s.i, l, t))
    def stub(s, l, h, b): return h in s.places and H(b["leaves"], b["keyhash"]) == s.head["roots"].get(l) and b["leaves"][s.places.index(h)] == s.leaf(l, h, b["k"], b["cuthash"])
    def valid(s, l, h, b): return b["cuthash"] == H("cut", b["cut"]) and s.stub(l, h, b) and s.rooted(l, b["total"], b["path"]) and score(b["cut"], s.beta) == at(b["total"], h)
    def agree(s, l, k0, keyhash, t): return keyhash == s.keyhash(l, k0) and at(s.head["Sigma"], l) == score(plus(t, total(s.flow(l, k0), s.f, s.beta)), s.ups)

    def passes(s, l, key, item, path):
        if not (s.shaped() and len(key) == s.f + 1 and len(item) == s.count and s.root(l, key, item) == s.head["roots"][l]):
            return False
        t = total(item, s.f, s.beta)
        return s.rooted(l, t, path) and s.agree(l, key[0], s.keyhash(l, key[0]), t)

    def give(s, l, h, key, item, path):
        c = cut(item, s.f, h)
        return dict(k=at(key, h, KP), cut=c, cuthash=H("cut", c), leaves=s.leaves(l, key, item), keyhash=s.keyhash(l, key[0]), total=total(item, s.f, s.beta), path=path)


def deal(net, names, chain, i, places, f, Z, given, keys, bend=None, long=False):
    """given holds the value at 0 of each dealt value, or None for a value that the streams fix. bend changes items. A long score fits the changed points."""
    others, count = [l for l in places if l != i], len(given)
    p = Part(net, names, chain, i, places, f, count, dict(Z=Z, roots={}))
    st, first = {l: p.flow(l, keys[l][0]) for l in others}, after(i, set(others) - set(Z), 1)[0]
    base = [{**{l: st[l][u] for l in Z}, **({first: st[first][u]} if g is None else {0: g})} for u, g in enumerate(given)]
    pts = {l: [read(b, l) for b in base] for l in places}
    items = {l: plus(pts[l], st[l], -1) for l in others}
    for l, d in (bend or {}).items():
        items[l] = plus(items[l], d)
    p = Part(net, names, chain, i, places, f, count, dict(Z=Z, roots={l: p.root(l, keys[l], items[l]) for l in others}))
    path = {l: H("total", names, i, l, total(items[l], f, p.beta)) for l in others if l not in Z}
    p = Part(net, names, chain, i, places, f, count, p.head | dict(troot=H(path)))
    p.head["Sigma"] = coefs({0: p.weigh(given)} | {l: p.weigh(plus(items[l], st[l])) for l in others}) if long else coefs({l: p.weigh(pts[l]) for l in places[:f + 1]})
    return dict(part=p, keys=keys, items=items, path=path, own=pts[i])
