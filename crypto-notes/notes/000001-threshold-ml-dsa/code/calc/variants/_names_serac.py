"""Rings, seeds, words, tallies and linear accounts for names_serac_toy.py."""
import copy
import hashlib
import importlib
import sys
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from types import SimpleNamespace as Box

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "rime"))
globals().update({k: v for k, v in vars(importlib.import_module("_mldsa")).items() if not k.startswith("_")})      # FIPS 204 on vectors
q, P, R17 = Q, 330 * 2**17 * Q + 1, 2**17


def enc(x):
    if isinstance(x, np.ndarray): x = repr(x.tolist()).encode() if x.dtype == object else x.astype(np.int64).tobytes()
    elif isinstance(x, dict): x = b"d" + b"".join(enc(k) + enc(v) for k, v in sorted(x.items(), key=lambda t: repr(t[0])))
    elif isinstance(x, (list, tuple)): x = b"l" + b"".join(map(enc, x))
    elif not isinstance(x, bytes): x = repr(x).encode()
    return len(x).to_bytes(4, "little") + x
def H(*a, n=32): return hashlib.shake_256(b"".join(map(enc, a))).digest(n)
def words(n, *a): return np.frombuffer(H(*a, n=8 * n), np.uint64)


class Zm:
    """Residues modulo a prime. 'copies' parallel checks stand for one check in an extension field."""
    tail = ()
    def __init__(s, m, name, copies): s.m, s.name, s.copies, s.dtype = m, name, copies, np.int64 if m < 2**31 else object
    def add(s, a, b): return (a + b) % s.m
    def sub(s, a, b): return (a - b) % s.m
    def mul(s, a, b): return a * b % s.m
    def pt(s, j): return np.array(j % s.m, s.dtype)
    def inv(s, a): return np.array(pow(int(a), -1, s.m), s.dtype)
    def rand(s, n, whole, *a): return (words(n, *a) % np.uint64(s.m)).astype(np.int64).astype(s.dtype)
    def zero(s, n): return np.zeros(n, np.int64).astype(s.dtype)
    def up(s, v): return np.asarray(v).astype(s.dtype) % s.m
    def total(s, a, axis=0): return a.sum(axis) % s.m


class GF:
    """GF(32). A value is a bit, or whole."""
    tail, name, copies, dtype = (), "B", 16, np.uint8
    T = np.zeros((32, 32), np.uint8)
    for a in range(32):
        for b in range(32):
            x = 0
            for i in range(5): x ^= (a << i) * (b >> i & 1)
            for i in (8, 7, 6, 5): x ^= (37 << i - 5) * (x >> i & 1)
            T[a, b] = x
    def add(s, a, b): return a ^ b
    sub = add
    def mul(s, a, b): return s.T[a, b]
    def pt(s, j): return np.array(j, np.uint8)
    def inv(s, a): return np.array(int(np.nonzero(s.T[a] == 1)[0][0]), np.uint8)
    def rand(s, n, whole, *a): return np.frombuffer(H(*a, n=n), np.uint8) & (31 if whole else 1)
    def zero(s, n): return np.zeros(n, np.uint8)
    def up(s, v): return np.asarray(v).astype(np.uint8)
    def total(s, a, axis=0): return np.bitwise_xor.reduce(a, axis)


class GR:
    """GR(2^17, 5). A value lies in coordinate 0, or is whole."""
    tail, name, copies, dtype = (5,), "R", 16, np.int64
    def add(s, a, b): return (a + b) % R17
    def sub(s, a, b): return (a - b) % R17
    def mul(s, a, b):
        a, b = np.broadcast_arrays(a, b); x = np.zeros(a.shape[:-1] + (9,), np.int64)
        for i in range(5): x[..., i:i + 5] += a[..., i:i + 1] * b
        for i in (8, 7, 6, 5): x[..., i - 3] -= x[..., i]; x[..., i - 5] -= x[..., i]      # X^5 = -X^2 - 1
        return x[..., :5] % R17
    def pt(s, j): return np.array([j >> i & 1 for i in range(5)], np.int64)
    def inv(s, a):
        x = s.pt(int(B.inv(int((a % 2) @ (1 << np.arange(5))))))
        for _ in range(5): x = s.mul(x, s.sub(2 * s.pt(1), s.mul(a, x)))
        return x
    def rand(s, n, whole, *a): return (words(5 * n, *a) % np.uint64(R17)).astype(np.int64).reshape(n, 5) if whole else s.up((words(n, *a) % np.uint64(R17)).astype(np.int64))
    def zero(s, n): return np.zeros((n, 5), np.int64)
    def up(s, v): return np.asarray(v) % R17 if np.ndim(v) > 1 else np.asarray(v)[:, None] % R17 * s.pt(1)
    def total(s, a, axis=0): return a.sum(axis) % R17


Fq, FP, B, RR = Zm(q, "q", 3), Zm(P, "P", 2), GF(), GR()
KEY = 52      # elements of GF(32) in a key


def formed(like, m, top=None):
    """True if m has the fields and types of like and its lengths in lists and arrays, and each value of an array lies in the range of its ring, or below top. Bytes pass at any length. top = "any" tests no range."""
    if type(m) is not type(like): return False
    if isinstance(m, Box): return formed(vars(like), vars(m), top)
    if isinstance(m, dict): return m.keys() == like.keys() and all(formed(like[k], m[k], top) for k in m)
    if isinstance(m, (tuple, list)): return len(m) == len(like) and all(formed(x, y, top) for x, y in zip(like, m))
    if not isinstance(m, np.ndarray): return True
    if m.dtype != like.dtype or m.shape != like.shape: return False
    if top == "any": return True
    if m.dtype == object: return all(type(x) is int and 0 <= x < (top or P) for x in m.flat)
    return bool(((m >= 0) & (m < (top or (32 if m.dtype == np.uint8 else R17 if m.ndim > 1 else q)))).all())


@lru_cache(None)
def lag(ring, x, node, nodes):
    w = ring.pt(1)
    for n in nodes:
        if n != node: w = ring.mul(w, ring.mul(ring.sub(ring.pt(x), ring.pt(n)), ring.inv(ring.sub(ring.pt(node), ring.pt(n)))))
    return w
def dot(ring, w, v):
    """Rows of weights times a vector."""
    return ring.total(ring.mul(w, v[None]), 1)
def weights(ring, t, n, *a): return ring.rand(t * n, True, "weights", ring.name, *a).reshape((t, n) + ring.tail)
def through(ring, pts, x):
    at, out = tuple(pts), None
    for a, v in pts.items():
        y = ring.mul(lag(ring, x, a, at), v); out = y if out is None else ring.add(out, y)
    return out
def fits(ring, pts, f):
    """The value at 0 if the points lie on one polynomial of degree f."""
    base = dict(list(pts.items())[:f + 1])
    return through(ring, base, 0) if all((through(ring, base, j) == v).all() for j, v in pts.items() if j not in base) else None


@lru_cache(40000)
def piece(seed, ring, n, whole, label): return ring.rand(n, whole, seed, label)


def decode(ring, pts, f):
    """A polynomial of degree f, as f + 1 of its points, on which 2f + 1 of the values lie, and the senders that are off. None stands for a malformed value, whose sender is off."""
    bent = {j for j, v in pts.items() if v is None}; pts = {j: v for j, v in pts.items() if j not in bent}
    for some in combinations(pts, f + 1):
        base = {j: pts[j] for j in some}; off = {j for j, v in pts.items() if (through(ring, base, j) != v).any()}
        if len(pts) - len(off) > 2 * f: return base, off | bent


class Ev:
    """The points of holder l, for wires that are read at j. l = 0 holds all seeds and gives values."""
    def __init__(s, g, l, j): s.g, s.l, s.j, s.sets = g, l, j, [U for U in g.sets if l not in U]
    def phi(s, ring, U, j=0): return ring.mul(lag(ring, s.l, 0, (0,) + U), ring.inv(lag(ring, j, 0, (0,) + U))) if j else lag(ring, s.l, 0, (0,) + U)
    def draw(s, ring, label, n, whole=False, known=(), conv=None, j=0):
        out = ring.zero(n)
        for U in s.sets:
            if not set(U) & set(known): out = ring.add(out, ring.mul(s.phi(ring, U, j), conv(s.g.seeds[U]) if conv else piece(s.g.seeds[U], ring, n, whole, label)))
        return out
    def own(s, ring, label, n, known, whole=True): return s.draw(ring, label, n, whole, known, j=s.j)      # a value that j knows, as the value at j of a wire
    def wire(s, w): return w.ring.add(s.draw(w.ring, w.label, w.n, conv=w.conv), w.e)
    def word(s, ring, label, n, O):
        out = ring.zero(n)
        for U in s.sets:
            if s.j in U: continue
            zero = [u for u in U if u in O] + [0]; d = len(O) - len(zero); w = s.phi(ring, U, s.j)
            for x in zero: w = ring.mul(w, ring.sub(ring.pt(s.j), ring.pt(x)))
            r = piece(s.g.seeds[U], ring, n * d, True, (label, O)).reshape((d, n) + ring.tail)
            for t in range(d): out = ring.add(out, ring.mul(w, r[t])); w = ring.mul(w, ring.pt(s.j))
        return out
    def veil(s, ring, label, n):
        out = ring.zero(n)
        for U in s.sets:
            if s.j in U: out = ring.add(out, ring.mul(s.phi(ring, U), piece(s.g.seeds[U], ring, n, True, label)))
        return out


class Refuse(Exception): pass
class Event(Exception):
    def __init__(s, named=(), late=(), at=""): s.named, s.late, s.at = set(named), set(late), at


class Seeds:
    def __init__(g, N, f, seed):
        g.N, g.f, g.rng, g.all, g.count, g.drop, g.cheat, g.out = N, f, np.random.default_rng(seed), tuple(range(1, N + 1)), 0, set(), {}, set()
        g.sets = list(combinations(g.all, f)); g.seeds = {U: g.rng.bytes(32) for U in g.sets}
    def me(g, j): return Ev(g, j, j)
    def deal(g, ring, x, conv=None, label=None):
        """An output of an ideal batch: a mask from the seeds plus a public value."""
        g.count += 1; w = Box(ring=ring, label=label or ("out", g.count), n=len(x), conv=conv, e=ring.zero(len(x)))
        w.e = ring.sub(ring.up(x), Ev(g, 0, None).wire(w)); return w
    def say(g, j, name, m, like=None, top=None, **ctx):
        """A message of j to the coordinator, or an inner value of j. A cheater may change it or stay silent. A malformed message names its sender.
        like gives the form. Where a message reads only seeds and values of the coordinator, the message of honest code gives it."""
        if like is None: like = copy.deepcopy(m) if j in g.cheat else m
        if j in g.cheat: m = g.cheat[j](name, m, Box(j=j, **ctx))
        if m is None: raise Event(late=[j], at=name)
        if not g.formed(like, m, top): raise Event([j], at="form")
        return m
    def ask(g, S, name, fn, like=lambda j: None, **ctx):
        out, named, late = {}, [], []
        for j in S:
            try: out[j] = g.say(j, name, fn(j), like(j), **ctx)
            except Event as e: (named if e.named else late).append(j)
        if named or late: raise Event(named, late, "form" if named else name)
        return out
    def formed(g, like, m, top=None): return "forms" in g.drop or formed(like, m, top)
    def tag(g, ring): return () if "ring in labels" in g.drop else (ring.name,)

    def answers(g, name, ring, fn):
        """Values from all holders that are not named. Silent ones are left out, and a malformed value stands as None, so that the others still decode."""
        out = {}
        for l in g.all:
            if l not in g.out:
                try: out[l] = g.say(l, name, fn(l), ring=ring)
                except Event as e:
                    if e.named and "decoding beside a malformed answer" in g.drop: raise
                    if e.named: out[l] = None
        return out
    def accounts(g, provers, name, rows):
        """rows(ev) gives the rows of ev.j by ring, on the points of ev.l. All holders that are not named answer, with no state.
        Signatures are ideal, and so is the summary: the points of all rows stand for the description that fixes them."""
        named, late = set(), set()
        for j in provers:
            pts = {l: rows(Ev(g, l, j)) for l in g.all}
            sm = H("account", g.kid, j, name, b"" if "rows in the summary" in g.drop else {l: {r.name: v for r, v in x.items()} for l, x in pts.items()})
            g.summary = sm; delta = lambda l: {r: dot(r, weights(r, r.copies, len(v), sm), v) for r, v in pts[l].items()}
            true = not any(x.any() for x in delta(j).values())
            if not (g.cheat[j]("account", True, Box(j=j, true=true)) if j in g.cheat else true): late.add(j); continue      # an honest party signs only a zero
            D = {l: delta(l) for l in g.all if l not in g.out}
            for r in D[j]:
                base, off = decode(r, g.answers("test", r, lambda l: r.add(D[l][r], Ev(g, l, j).veil(r, ("veil", j, sm) + g.tag(r), r.copies))), g.f)
                named |= off | ({j} if through(r, base, j).any() else set())
        raise Event(named, late, name[0])

    def fit(g, S, name, ring, fn, claims=None):
        """All claim their points of a wire. Points that fit are true, and others call for accounts."""
        claims = claims or g.ask(S, name[0], lambda j: fn(g.me(j)), what=name)
        v = fits(ring, claims, g.f)
        if v is None: g.accounts(S, name + (claims,), lambda ev: {ring: ring.sub(fn(ev), claims[ev.j])})
        return v, claims

    def term(g, ev, S, name, digest, wires):
        """The value of a party in a tally: blind times wire, plus a word."""
        out = {}
        for ring, fn in wires.items():
            d = fn(ev) if fn else None; n = len(d) if fn else KEY; w = ev.word(ring, ("word", name, digest) + g.tag(ring), n, S)
            out[ring.name] = ring.mul(lag(ring, 0, ev.j, S), ring.add(ring.mul(ev.draw(ring, ("blind", name, digest) + g.tag(ring), n, True), d), w) if fn else w)
        return out
    def tally(g, S, name, view, before=None):
        """Commit, root, reveal. view(j) gives digest and wires of j. Gives the verdict, which all read from one list, and the values."""
        mine, rings = {}, view(next(j for j in S if j not in g.cheat))[1]; like = {r.name: r.zero(r.copies if fn else KEY) for r, fn in rings.items()}
        for j in S:
            if before: before(j)
            mine[j] = (g.say(j, name[0] + " value", g.term(g.me(j), S, name, *view(j)), like), g.rng.bytes(32))
        seal = lambda j, m: H("commit", name, view(j)[0], j, *m)
        h = g.ask(S, name[0] + " commit", lambda j: seal(j, mine[j])); got = g.ask(S, name[0] + " reveal", lambda j: mine[j], lambda j: (like, b""))
        bad = [j for j in S if seal(j, got[j]) != h[j]]
        if bad: raise Event(bad, at="commitment")
        return not any(r.total(np.stack([got[j][0][r.name] for j in S])).any() for r in rings), {j: got[j][0] for j in S}
    def echo(g, S, name, digest, before=None):
        good, m = g.tally(S, name, lambda j: (digest(j), {B: None}), before)
        if not good: g.accounts(S, ("echo", name, m), lambda ev: {B: g.term(ev, S, name, digest(ev.j), {B: None})["B"] ^ m[ev.j]["B"]})

    def pair(g, ev, a, b, label=("pair",)): return ev.own(B, label + (min(a, b), max(a, b)), KEY, (a, b))
    @lru_cache(None)
    def key(g, j, l): return g.pair(g.me(j), j, l)
    def stream(g, key, ring, n, label, a, b): return ring.rand(n, ring is not B, H("layer", key, g.kid), label, min(a, b), max(a, b))
    def pad(g, j, O, ring, n, label, key=None):
        out = ring.zero(n)
        for l in O:
            if l != j: x = g.stream((key or g.key)(j, l), ring, n, label, j, l); out = ring.add(out, x) if j < l else ring.sub(out, x)
        return out
    def key_dispute(g, a, b, D, claims, value, more=None):
        """Both ends have signed a value on D. A holder sends its points only on two signatures on one D with different values."""
        if D[a] != D[b] or enc(claims[a]) == enc(claims[b]): raise Refuse("gate")
        key, off = decode(B, g.answers("key point", B, lambda l: g.pair(Ev(g, l, 0), a, b)), g.f); g.shown = key = through(B, key, 0); x = None
        if more: x, off2 = decode(Fq, g.answers("key point", Fq, lambda l: more(Ev(g, l, 0))), g.f); x = through(Fq, x, 0); off |= off2
        raise Event(off | {j for j in (a, b) if enc(value(j, key, x)) != enc(claims[j])}, at="key")
