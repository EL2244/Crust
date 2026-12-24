"""Parties with no state for the standard's tests on seeds (proofs/exact-stateless.md): one slot, leaders, plain form, both checks, accounts at a point.

A process is built from stored keys and a transcript, and draws no random byte. 'drop' names rules that all leave out, and 'cheat' changes a party's messages.
"""
from copy import copy
from pathlib import Path

import _exact_gates as X
import _seed_engine as SE
import _seed_fields as SF
from numba import njit
from _exact_engine import *
from _exact_group import LAGRANGE
from _fips204 import expand_a, high_bits, pk_encode, power2round, sig_encode
from _seed_engine import TABLES

_src = (Path(__file__).resolve().parent / "exact_seeds_batch.py").read_text()
exec(_src[_src.index("class Node"):_src.index("NONCE = tape(")])
@njit
def _sums(val, ids, ptr, dep, flip):
    for n in range(len(ids)):
        val[ids[n]] = flip[n]
        for t in range(ptr[n], ptr[n + 1]): val[ids[n]] ^= val[dep[t]]
@njit
def _look(T, v):
    o = np.zeros((len(v), 5), U)
    for n in range(len(v)):
        for i in range(5):
            x, k = v[n, i], 8 * i
            while x:
                r = T[k, x & U(255)]
                for j in range(5): o[n, j] ^= r[j]
                x >>= U(8); k += 1
    return o
_UNITS = np.array([[(1 << b % 64) * (b // 64 == i) for i in range(5)] for b in range(320)], U)
def kscale(c, v):
    """One element of GF(2^320) times a vector, by a table for each byte."""
    if len(v) < 400: return kmul(c, v)
    e, T = kmul(c, _UNITS).reshape(40, 8, 5), np.zeros((40, 1, 5), U)
    for b in range(8): T = np.concatenate([T, T ^ e[:, b:b + 1]], 1)
    return _look(T, v)
def dot(W, x, y): return K.total(ksc((y << np.arange(5, dtype=U)).sum(1).astype(np.uint8), x)) if W is K and y.max() <= 1 else W.dot(x, y)
@njit
def _join(val, group, right, w, count):
    """Products with one left factor join: the weighted sum of their right factors."""
    c = val.shape[1]; o = np.zeros((count * c, 5), U)
    for r in range(len(group)):
        for x in range(group.shape[1]):
            for i in range(c):
                e, a = val[right[r, x], i], w[r * c + i]
                a0, a1, a2, a3, a4 = a[0], a[1], a[2], a[3], a[4]; at = group[r, x] * c + i
                for t in range(5):
                    if e >> t & 1:
                        o[at, 0] ^= a0; o[at, 1] ^= a1; o[at, 2] ^= a2; o[at, 3] ^= a3; o[at, 4] ^= a4
                    a0, a1, a2, a3, a4 = a4, a0, a1 ^ a4, a2, a3
    return o
def joined(val, L, R):
    u, inv = np.unique(L, return_inverse=True)
    return lambda w: [(_join(val, inv.reshape(L.shape), R, w, len(u)), val[u].ravel())]
def play(t, s, name, ins, outs):
    """The tape at one party, with sums and places sorted by rounds once."""
    if not hasattr(t, "plan"):
        at, sums, todo = np.zeros(t.n, int), {}, {}
        for i, o in enumerate(t.ops):
            if o[0] == "place": at[i] = o[2]; todo.setdefault(o[2], {}).setdefault(len(o[3]), []).append(i)
            elif o[0] == "sum": at[i] = at[o[1]].max(); sums.setdefault(at[i], []).append(i)
        idx = lambda w: w.i if isinstance(w, Node) else t.n + int(w)
        t.plan = ([i for i, o in enumerate(t.ops) if o[0] == "in"], max(todo),
                  {r: (np.array(v), np.cumsum([0] + [len(t.ops[i][1]) for i in v]), np.concatenate([t.ops[i][1] for i in v]), np.array([t.ops[i][2] for i in v], np.uint8)) for r, v in sums.items()},
                  {r: [(k, ids, *(np.array([t.ops[i][c] for i in ids], int).reshape(len(ids), k) for c in (3, 4)), [idx(t.ops[i][5]) for i in ids]) for k, ids in v.items()] for r, v in todo.items()}, [[idx(w[0]) for w in o] for o in outs])
    first, last, sums, todo, outs = t.plan; val = np.zeros((t.n + 2, ins.shape[1]), np.uint8); val[first], val[-1] = ins, 1
    for r in range(1, last + 1):
        if r - 1 in sums: _sums(val, *sums[r - 1])
        box = [(ids, s.gate("kept", B, (name, r, k), [(val[L[:, x]].ravel(), val[R[:, x]].ravel()) for x in range(k)], val[lin].ravel(), terms=joined(val, L, R) if k > 8 else None)) for k, ids, L, R, lin in todo.get(r, ())]
        yield
        for ids, b in box: val[ids] = b.v.reshape(len(ids), -1)
    if last in sums: _sums(val, *sums[last])
    return [val[o] for o in outs]
Tape.play = play
SLOTS, LINES, GATES = {"w": (1536, 26), "y": (1280, 20)}, 1500, 1800
pad = lambda T, n: T + [X.ZERO] * (n - len(T))
ADD23 = tape((23, 23), lambda c, a, b: (X.fold(c, pad(two(c, a, b, 2**23 - 1), 24), 23, 23),))
ADD10 = tape((10, 10), lambda c, a, b: (X.fold(c, two(c, a, b, 1023), 10, 10),))
FLAG = tape((11,), lambda c, a: ([c.equal(a)],))
ROUND = tape((23, 23), lambda c, a, b: (lambda w1, near, pay: (w1, [near], pay))(*X.rounding(c, two(c, a, b, 2**23 - 1), True)))
def sorting(kind):
    n, J = SLOTS[kind]; lay, w = X.sort_counts(n, J), 11 if kind == "w" else 10
    def make(c, near, pay):
        ok, sl = X.sort(c, near, [pay[w * i:w * i + w] for i in range(n)], J, lay["g"], list(lay["fan"]), lay["caps"], lay["late"])
        return [[ok]] + [[x[0], ok] + x[2] for x in sl] + [x[1] for x in sl]
    return tape((n, n * w), make)
def masking(kind):
    def make(c, a, b, x):
        low, side, b4 = x[2:11], x[-1], x[11] if kind == "w" else X.ZERO
        root, lone = X.trim(c, x[0], low, side, b4, x[1])
        return ([lone],) + X.tables(c, X.fold(c, two(c, a, b, 1023, [(low + [c.no(side)], 1023)] + [([c.no(b4)], 1)] * (kind == "w")), 10, 11), root)
    return tape((10, 10, 13 if kind == "w" else 12), make)
SORT, MASK = {k: sorting(k) for k in SLOTS}, {k: masking(k) for k in SLOTS}
MOD = ((P, F, Q, 11, GAMMA, larger, 43), (N_, W_, p, 26, [1 << i for i in range(10)], lambda x: x, 31))
RINGS = (K, F, W_)
base = lambda W: SF.POINT[W.fam]
def bundle(a): a = np.concatenate([a, np.zeros(-len(a) % 5, np.uint8)]).reshape(-1, 5); return np.bitwise_xor.reduce([EM[1 << b, a[:, b]] for b in range(5)])
def unbundle(e, n): return (e[:, None] >> np.arange(5, dtype=np.uint8) & 1).ravel()[:n]
def through(ring, pts, x):
    out = None
    for j, v in pts.items(): t = ring.sc(weight(ring.fam, x, j, tuple(pts)), v); out = t if out is None else ring.add(out, t)
    return out
def fit(ring, pts, deg):
    first = dict(list(pts.items())[:deg + 1]); return all((through(ring, first, j) == v).all() for j, v in pts.items())
def decode(ring, pts, f, x, own=None):
    """The value at x of a polynomial of degree f that 2f + 1 points fit, or None."""
    for T in combinations(pts, 2 * f + 1):
        if (own is None or own in T) and fit(ring, {j: pts[j] for j in T}, f): return through(ring, {j: pts[j] for j in T[:f + 1]}, x)
def flat(x, names=True):
    """A hash with one reading: kinds, names and shapes stand in it."""
    if isinstance(x, dict): return H("dict", *[flat(v, names) for v in (x.items() if names else x.values())])
    if isinstance(x, (list, tuple)): return H("list", *[flat(v, names) for v in x])
    return H("array", x.dtype.str, x.shape, x) if isinstance(x, np.ndarray) else H(type(x).__name__, x)
def points(m, rings): return isinstance(m, dict) and set(m) == set(rings) and all(SE.fits(m[a], W, 1) for a, W in rings.items())      # one element of each ring
def request(h, holders):
    """Whether a request has the fields of a session or of steps 7 and 8, each in its form."""
    num = lambda x: type(x) is int and 0 <= x < 256
    page = lambda g: type(g) is tuple and len(g) == 2 and all(map(num, g))
    if type(h.get("msg")) is not bytes: return False
    if "told" in h: return set(h) == {"msg", "a", "n", "told", "facts"} and num(h["a"]) and num(h["n"]) and all(type(x) is tuple and len(x) == 2 and (num if x[0] == "passed" else page)(x[1]) and x[0] in ("passed", "gate") for x in h["told"])
    a = h.get("atts")
    return (set(h) == {"msg", "atts", "gate", "number", "list", "facts"} and type(a) is tuple and all(map(num, a)) and 0 < len(a) == len(set(a)) and (h["gate"] is None or page(h["gate"]))
            and type(h["number"]) is int and num(h["list"]) and h["list"] in holders)
def tensor(W, n, key): side = int(n**0.5) + 1; a, b = values(W, side, None, key, 0), values(W, side, None, key, 1); return W.mul(a[np.arange(n) // side], b[np.arange(n) % side])
def cut(W, v, b, size): return np.concatenate([v, W.zero(b * size - len(v))]).reshape((b, size) + W.tail)
def node(W, v, m):
    if m < len(v): return v[m]
    out = W.zero(v.shape[1])
    for t in range(len(v)): out = W.add(out, W.sc(weight(W.fam, m, t, tuple(range(len(v)))), v[t]))
    return out
def mix(W, z, v): return comb_(W, basis(W, len(v), z.tobytes()), v)
def comb_(W, cs, v):
    out = W.zero(v.shape[1])
    for c, x in zip(cs, v): out = W.add(out, kscale(c, np.ascontiguousarray(x)) if W is K else W.mul(c, x))
    return out
def alone(W, Xv, Yv, Z, mask, key, sent=None):
    """A fold by one prover. It makes the list if 'sent' is None, and else reads it. Gives xY - Z, X - x, the last digest and the list."""
    out, plan = [], sizes(len(Xv))
    if sent is not None and not (len(sent) == len(plan) + 1 and all(SE.fits(e, W, n) for e, n in zip(sent, [2 * b - 2 for b in plan] + [1]))): raise Stop("form")
    for i, b in enumerate(plan):
        Xv, Yv = (cut(W, v, b, int(np.prod(plan[i + 1:], dtype=int))) for v in (Xv, Yv)); mu = mask(i, 2 * b - 2)
        e = sent[i] if sent else W.sub(np.concatenate([dot(W, node(W, Xv, m), node(W, Yv, m)) for m in range(1, 2 * b - 1)]), mu)
        out.append(e); key = H(key, e); z = values(W, 1, None, key); Gv = W.add(mu, e)
        Z, Xv, Yv = mix(W, z, np.concatenate([W.sub(Z, W.total(Gv[:b - 1])), Gv])[:, None]), mix(W, z, Xv), mix(W, z, Yv)
    x = sent[-1] if sent else Xv
    return W.sub(W.mul(x, Yv), Z), W.sub(Xv, x), H(key, x), out + [x]


class Stored:
    """Seeds, pair keys, cookie keys, a dealt stock key and the version, which fixes the bound on hints and the numbers of lines."""
    def __init__(k, N, f, seed):
        k.N, k.f, k.all, rng = N, f, tuple(range(1, N + 1)), np.random.default_rng(seed)
        k.sets, k.kd, k.version = list(combinations(k.all, f)), H("kd", seed), dict(omega=55, lines=GATES, spare=20)
        k.seed, k.pair, k.own = {V: H(seed, V, size=32) for V in k.sets}, lambda a, b: H(seed, "pair", min(a, b), max(a, b), size=32), lambda j: H(seed, "own", j, size=32)
        k.s1, k.s2, rho = rng.integers(-4, 5, (5, 256)), rng.integers(-4, 5, (6, 256)), rng.bytes(32)
        k.A = expand_a(rho); k.mv = lambda v: intt(mat(k.A, ntt(v % Q))); k.t1, k.t0 = power2round((k.mv(k.s1) + k.s2) % Q); k.pk = pk_encode(rho, k.t1)
        def deal(m, x): co = [rng.integers(0, m, x.shape) for _ in range(f)]; return {j: (x + sum(c * j**(i + 1) for i, c in enumerate(co))) % m for j in k.all}
        parts = [deal(Q, k.s1), deal(Q, k.s2), deal(p, k.s1), deal(p, k.s2)]
        k.key = {j: Box(**{a: x[j] for a, x in zip(("q1", "q2", "p1", "p2"), parts)}) for j in k.all}
    def at(k, **version): out = copy(k); out.version = k.version | version; return out      # the same stores under another version
    def tag(k, a, b, *body): return H(k.pair(a, b), k.kd, a, b, *body, size=32)
    def cookie(k, j, *body): return H(k.own(j), k.kd, *body, size=32)


class Proc:
    def __init__(s, keys, j, head, drop=(), cheat=None):
        s.k, s.j, s.f, s.head, s.drop, s.cheat = keys, j, keys.f, head, drop, cheat or (lambda name, m: m)
        s.places, s.rows, s.sent, s.dealer, s.facts, s.log = [], [], [], None, {}, {}
        loose = "form of requests" in drop; s.version = keys.version | {x: head[x] for x in keys.version if x in head and loose}
        if not loose and not request(head, keys.all): s.step = ("stop", "request"); return
        s.mu = message_rep(keys.pk, head["msg"]); s.V = s.V0 = H("view", keys.kd, flat(keys.version), s.mu, flat({x: head[x] for x in sorted(head) if x != "facts"}, "names in the request" not in drop))
        for a, (kind, proof) in head["facts"].items():
            if s.holds(proof, "fact", s.mu, a, kind): s.facts[a] = kind
        s.run = (finish if "told" in head else program)(s); s.go()
    def read(s, body): return body if "kinds in cookies" in s.drop else (flat(body),)
    def holds(s, proof, *body):      # the own cookie, or tags of f + 1 others
        body = s.read(body)
        return proof.get(s.j) and proof[s.j][s.j] == s.k.cookie(s.j, *body) or sum(a != s.j and t.get(s.j) == s.k.tag(a, s.j, *body) for a, t in proof.items()) > s.f
    def vouch(s, *body): return {v: s.k.cookie(v, *s.read(body)) if v == s.j else s.k.tag(s.j, v, *s.read(body)) for v in s.k.all}
    def piece(s, V, ring, lab, n): return np.frombuffer(H(s.k.seed[V], lab, size=n), np.uint8) & 31 if ring == "E" else values(ring, n, None, s.k.seed[V], lab)
    def draw(s, ring, lab, n, owner=None, has=()):
        to = B if ring == "E" else ring; out = to.zero(n)
        for V in s.k.sets:
            if s.j not in V and owner not in V and set(has) <= set(V): out = to.add(out, to.sc(weight(to.fam, s.j, 0, (0,) + V), to.const(s.piece(V, ring, lab, n))))
        return out
    def know(s, ring, lab, n, owner):
        out = ring.zero(n)
        for V in s.k.sets:
            if owner not in V: out = ring.add(out, ring.const(s.piece(V, ring, lab, n)))
        return out
    def of_set(s, ring, V, x, n): return ring.zero(n) if s.j in V else ring.sc(weight(ring.fam, s.j, 0, (0,) + V), ring.const(x()))

    def gate(s, kind, ring, name, prods, lin, row=True, form=None, terms=None):
        """kept: under a mask and a sharing of zero; open: under the sharing of zero; bare: the point itself."""
        n, V = len(lin), s.V0 if "view in masks" in s.drop else s.V
        box, m = Box(kind=kind, ring=ring, name=name, n=n), -(-n // 5) if ring is B else n
        mu = s.draw(ring, ("mask", V, name), n) if kind == "kept" else ring.zero(n)
        rho = lambda: [s.draw("E" if ring is B else ring, ("zero", V, name, t), m) for t in range(s.f * (kind != "bare"))]
        def msg():
            out = ring.sub(lin, mu) if form is None else ring.sub(form(), mu)
            for x, y in prods if form is None else (): out = ring.add(out, ring.mul(x, y))
            out = bundle(out) if ring is B else out
            for t, r in enumerate(rho()): out = ring.add(out, ring.sc(base(ring).power(base(ring).at(s.j), t + 1), r))
            return s.cheat(name, out)
        terms = terms or (lambda w: [((SF.CHECK[ring.fam].mul if ring.whole else SF.CHECK[ring.fam].sc)(x, w), y) for x, y in prods])
        def done(e):
            box.e = e; box.v = ring.add(mu, ring.const(e))
            if row: s.rows.append((ring, terms, ring.sub(lin, box.v)))
        box.msg, box.done = msg, done
        s.places.append(box); s.sent.append(Box(ring=ring, name=(s.V, name), m=m, rho=rho, lin=ring.sub(lin, mu), terms=terms))
        return box
    def take(s, reply):
        places, s.places = s.places, []
        if (set(reply) != {b.name for b in places} or not all(SE.fits(reply[b.name], b.ring, b.n) for b in places)) and "form of replies" not in s.drop: raise Stop("form")
        s.V = H("chain", s.V, *[reply[b.name] for b in places])
        for b in places: b.done(reply[b.name])
    def go(s, what=None):
        try: s.step = s.run.send(what)
        except StopIteration as end: s.step = ("end", end.value)
        except Stop as end: s.step = ("stop", str(end))
    def kind(s): return "round" if s.step is None else s.step[0]
    def feed(s, kind, x):
        """A list or the replies of a round."""
        try: s.go(s.deal(s.head["list"], s.step[1], x) if kind == "deal" else s.take(x[0]))
        except Stop as end: s.step = ("stop", str(end))

    # ---- the dealing: one list, made on values by the leader and read on points by all
    def deal(s, d, specs, sent=None):
        lab, make, out = (s.V, d), sent is None, {}
        get = (lambda ring, l, n: s.know(ring, l, n, d)) if make else (lambda ring, l, n: s.draw(ring, l, n, d))
        def given(name, ring, n):
            if not SE.fits(sent.get(name), ring, n): raise Stop("form")
            return sent[name]
        def enter(ring, name, n, val):
            mu = get(ring, ("in", lab, name), n); out[name] = ring.sub(val(), mu) if make else given(name, ring, n)
            return ring.add(mu, out[name])
        def number(name, n, w, val): x = enter(B, name, n * len(w), lambda: bits(val(), len(w)).ravel()); return Box(x=x, v=x, w=w, n=n)
        read = lambda x: sum(w * b.astype(np.int64) for w, b in zip(x.w, x.x.reshape(len(x.w), -1)))
        wires, ties = {}, []
        for name, ring, n, sign, fixed in specs:
            l, w = fixed or ("line", lab, name), 23 if ring is P else 10
            res = get(ring, l, n); num = number(name, n, [1 << i for i in range(w)], lambda: s.cheat(("number", name[0]), sign * res % ring.mod)); ties.append((ring, name, sign * res % ring.mod, num))
            zero = lambda l=l, ring=ring, n=n: s.piece((d,), ring, l, n)
            last = lambda add=0, plus=0, zero=zero, sign=sign, ring=ring, w=w, n=n: s.of_set(B, (d,), lambda: bits((sign * zero() + add) % ring.mod + plus, w).ravel(), w * n).reshape(w, n)
            if not make: wires[name] = Box(sum=ring.add(res, s.of_set(ring, (d,), zero, n)), both=lambda *a, num=num, last=last, w=w, n=n: np.concatenate([num.v.reshape(w, n), last(*a)]))
        part = []
        for ring, W, m, k, w, enc, _ in MOD: nu = get(ring, ("nu", lab, m), k); part.append(Box(total=nu, nu=nu, sets=[], N=number(("N", m), k, w, lambda: enc(nu))))
        key = H("first coin", lab, flat(out))
        for D, (ring, W, m, k, w, enc, wide) in zip(part, MOD):
            for r, name, wire, num in ties:
                if r is ring: lam = values(ring, k * len(wire), None, key, name).reshape(k, -1); D.total = (D.total - (lam * wire % m).sum(1)) % m; D.sets.append((num, lam))
            if make:
                Zs = [sum(int((c[t] * (read(x) & 4095)).sum()) + (int((c[t] * (read(x) >> 12)).sum()) << 12) for x, c in D.sets) for t in range(k)]
                out["e", m] = np.array([(z - int(n)) % m for z, n in zip(Zs, D.nu)]); gap = [z - int(e) - int(n) for z, e, n in zip(Zs, out["e", m], read(D.N))]
            else: out["e", m] = given(("e", m), ring, k)
            D.k = number(("k", m), k, [m << i for i in range(wide)], lambda: np.array([g // m + 1 for g in gap])); D.total = (D.total + out["e", m]) % m
        key, T, y = H("second coin", key, flat(out)), Box(sets=[]), 0
        for D, (ring, W, m, k, *_) in zip(part, MOD):
            chi = [int.from_bytes(H(key, m, t, size=40), "little") % ORDER for t in range(k)]
            T.sets += [(x, sum(a * c[t].astype(object) for t, a in enumerate(chi))) for x, c in D.sets] + [(x, np.array([-c for c in chi], object)) for x in (D.N, D.k)]
            y += sum(c * (int(e) - m) for c, e in zip(chi, out["e", m]))
        T.coef, T.root = leaves(key, T.sets, y, ORDER); T.d = (len(T.coef) - 1).bit_length(); helper = Box(do=lambda name, v, *a: v, drop=())
        mu = get(K, ("in", lab, "tree"), T.d * (T.d + 1))
        out["tree"] = SE.Party.prove(helper, T, SE.Party.tree_coins(helper, key, d), mu) ^ mu if make else given("tree", K, len(mu))
        tv, c, r, at, coins, rows = mu ^ out["tree"], T.root, [], 0, SE.Party.tree_coins(helper, key, d), []
        for k in range(T.d):
            point = []
            for i in range(k + 1):
                a, b, z = tv[at:at + 1], tv[at + 1:at + 2], coins(out["tree"][at:at + 2]); at += 2
                if i == k: rows.append((a, b, c))
                c = a ^ kmul(z, a ^ b) if i == k else c ^ kmul(r[i], a ^ b) ^ kmul(z, a ^ kmul(z, b)); point.append(z)
            r = point
        key = H(key, out["tree"]); last = c ^ ONE ^ K.total(ksc(np.concatenate([x.v for x, _ in T.sets]), weighted(key, T.coef, r)))
        a, b, c = (np.concatenate([x[i] for x in rows]) for i in range(3)); o = values(K, T.d + 1, None, key, "weights")
        one, two_, key, out["fold"] = alone(K, np.concatenate([kmul(a, o[1:]), get(K, ("x0", lab), 1)]), np.concatenate([b, K.zero(1)]), K.total(kmul(c, o[1:])) ^ kmul(last, o[:1]), lambda i, n: get(K, ("level", lab, i), n), key, None if make else sent.get("fold", ()))
        veil = {W: get(W, ("veil", lab, key, W.name), 1) for W in RINGS}; out["g0"] = [veil[W] for W in RINGS] if make else sent.get("g0", ())
        if make: return s.cheat("list", out)
        if set(sent) != set(out) or not points(dict(enumerate(out["g0"])), dict(enumerate(RINGS))): raise Stop("form")
        key, R = H(key, flat(out["g0"])), {K: one ^ kmul(values(K, 1, None, H(key, flat(out["g0"])), "t1"), two_), F: part[0].total[None], W_: part[1].total[None]}
        s.dealer = Box(d=d, digest=key, mine=lambda V=s.V: (setattr(s, "V", V), flat(s.deal(d, specs)) == flat(sent), setattr(s, "V", s.g))[1], R={W: W.add(R[W], W.mul(values(W, 1, None, key, "t2"), W.sub(veil[W], g))) for W, g in zip(RINGS, out["g0"])})
        s.V = H("chain", s.V, d, key)
        return wires

    # ---- checks
    def claim(s, W):
        rows = [r for r in s.rows if r[0].fam == W.fam]
        if s.dealer: rows.append((W, lambda w: [(W.mul(s.draw(W, ("row blind", s.g, W.name), 1), w), s.dealer.R[W])], W.zero(1)))
        if not rows: return None
        w, at, Xs, Ys, Z = tensor(W, sum(len(r[2]) for r in rows), H(s.g, W.name)), 0, [], [], W.zero(1)
        for ring, terms, lin in rows:
            o, at = w[at:at + len(lin)], at + len(lin); Z = W.sub(Z, W.total((W.mul if ring.whole else W.sc)(lin, o)))
            for x, y in terms(o): Xs.append(x); Ys.append(W.up(y))
        return Xs, Ys, Z
    def by_all(s):
        s.g, out = s.V, {}
        for W in RINGS:
            if c := s.claim(W):
                D = W.sub(W.total(np.concatenate([dot(W, x, y) for x, y in zip(c[0], c[1])] + [W.zero(1)])), c[2]); out[W.name] = W.sc(base(W).inv(base(W).at(s.j)), D)
                for t in range(s.f): out[W.name] = W.add(out[W.name], W.sc(base(W).power(base(W).at(s.j), t), s.draw(W, ("all", s.g, W.name, t), 1)))
        s.mine = out; out = s.cheat("by all", dict(out))
        return out, {v: s.k.tag(s.j, v, "all", s.g, flat(out)) for v in s.k.all}
    def like(s, m): return "form of points" in s.drop or points(m, {a: W for W in RINGS for a in (W, W.name) if a in s.mine})
    def all_fit(s, got):
        good = {a: m for a, (m, t) in got.items() if a != s.j and s.like(m) and t[s.j] == s.k.tag(a, s.j, "all", s.g, flat(m))} | {s.j: s.mine}
        return len(good) == s.k.N and all(fit(W, {a: m[W.name] for a, m in good.items()}, 2 * s.f - 1) for W in RINGS if W.name in s.mine)
    def ring_fold(s, W, c):
        Xs, Ys, Z = c
        if not Xs: return Z
        Xv, Yv = np.concatenate(Xs + [W.zero(1)]), np.concatenate(Ys + [s.draw(W, ("y0", s.V, W.name), 1)])
        for i, b in enumerate(plan := sizes(len(Xv))):
            size = int(np.prod(plan[i + 1:], dtype=int)); Xv, Yv = cut(W, Xv, b, size), cut(W, Yv, b, size)
            def terms(w, Xv=Xv, Yv=Yv, b=b):      # the weighted sum of all values of a level, as one inner product
                l = lambda m, a: weight(W.fam, m, a, tuple(range(b)))
                M = [[W.total(W.sc(np.concatenate([base(W).mul(l(m, a), l(m, c)) for m in range(1, 2 * b - 1)]), w)) for c in range(b)] for a in range(b)]
                return [(Xv[a], comb_(W, M[a], Yv)) for a in range(b)]
            Gb = s.gate("kept", W, ("level", W.name, i), [], W.zero(2 * b - 2), False, lambda Xv=Xv, Yv=Yv, b=b: np.concatenate([dot(W, node(W, Xv, m), node(W, Yv, m)) for m in range(1, 2 * b - 1)]), terms)
            if i == len(plan) - 1: lam = s.draw(W, ("factor", s.V, W.name), 1); A = s.gate("kept", W, ("A", W.name), [(np.repeat(lam, b, 0), Xv[:, 0])], W.zero(b), False)
            yield
            z = values(W, 1, None, s.V, W.name)
            Z, Xv, Yv = mix(W, z, np.concatenate([W.sub(Z, W.total(Gb.v[:b - 1])), Gb.v])[:, None]), mix(W, z, Xv), mix(W, z, Yv)
        Wb = s.gate("kept", W, ("W", W.name), [(mix(W, z, A.v[:, None]), Yv), (W.sub(W.zero(1), lam), Z)], W.zero(1), False)
        yield
        return Wb.v
    def by_folds(s, number):
        s.g = s.V; cl = {W: c for W in RINGS if (c := s.claim(W))}; s.V = H("check", s.g, number)
        def lift(W):
            out = s.ring_fold(W, cl[W]); return (yield from out)
        ends = yield from par(*[lift(W) for W in cl])
        n = s.k.N; box = {W: s.gate("kept", W, ("Wv", W.name), [(s.draw(W, ("blind", s.V, W.name), n), np.repeat(e, n, 0))], W.zero(n), False) for W, e in zip(cl, ends)}
        yield
        s.mine, s.last = {W: b.v for W, b in box.items()}, s.V; s.V = s.g
    def pads(s, W, a, v): return values(W, 1, None, s.k.pair(a, v), "toward", s.last, a, v)
    def toward(s): return s.cheat("toward", {v: {W: W.add(x[v - 1:v], s.pads(W, s.j, v)) for W, x in s.mine.items()} for v in s.k.all if v != s.j})
    def verdict(s, got):
        """True, False (decoded and not zero) or None."""
        out = [decode(W, {a: W.sub(m[W], s.pads(W, a, s.j)) for a, m in got.items() if s.like(m)} | {s.j: x[s.j - 1:s.j]}, s.f, 0, s.j) for W, x in s.mine.items()]
        return False if any(o is not None and o.any() for o in out) else None if any(o is None for o in out) else True
    def passed(s): s.rows, s.sent, s.dealer = [], [], None
    def test(s):
        boxes, out = s.step[1], {}
        for W in RINGS:
            for i, (b, x) in enumerate(boxes):
                if b.ring.fam == W.fam: out[W.name] = W.add(out.get(W.name, W.zero(1)), W.total(W.sc(b.ring.sub(x, b.v), tensor(W, b.n, H(s.V, "test", i)))))
        s.mine = out; out = s.cheat("test", dict(out))
        return out, {v: s.k.tag(s.j, v, "test", s.V, flat(out)) for v in s.k.all}
    def accept(s, got):
        good = {a: m for a, (m, t) in got.items() if a != s.j and s.like(m) and t[s.j] == s.k.tag(a, s.j, "test", s.V, flat(m))} | {s.j: s.mine}
        return all((o := decode(W, {a: m[W.name] for a, m in good.items()}, s.f, 0, s.j)) is not None and not o.any() for W in RINGS if W.name in s.mine)

    # ---- an account at the point of h, on all its messages under the failed check
    def account(s, h, msgs, sent=None):
        st = H("account", h, [r.name for r in s.sent if r.name in msgs], flat([msgs[r.name] for r in s.sent if r.name in msgs])); out, delta = {}, {}
        for W in RINGS:
            recs = [r for r in s.sent if r.name in msgs and r.ring.fam == W.fam]
            if not recs: continue
            w, at, Xs, Ys, Z = tensor(W, sum(r.m for r in recs), H(st, W.name)), 0, [], [], W.zero(1)
            for r in recs:
                o, at, tm = w[at:at + r.m], at + r.m, W.mul if r.ring.whole else W.sc; n = len(r.lin)
                raw = ksc((1 << np.arange(n) % 5).astype(np.uint8), o[np.arange(n) // 5]) if r.ring is B else o
                for x, y in r.terms(raw): Xs.append(x); Ys.append(W.up(y))
                Z = W.sub(W.add(Z, W.total(tm(msgs[r.name], o))), W.total(tm(r.lin, raw)))
                for t, x in enumerate(r.rho()): Z = W.sub(Z, W.sc(base(W).power(base(W).at(h), t + 1), W.total(tm(x, o))))
            if not Xs: delta[W], out[W.name] = Z, []; continue
            Xv, Yv = np.concatenate(Xs + [s.draw(W, ("acct", h, st, W.name), 1)]), np.concatenate(Ys + [W.zero(1)])
            one, two_, key, out[W.name] = alone(W, Xv, Yv, Z, lambda i, n: s.draw(W, ("acct", h, st, W.name, i), n), H(st, W.name), None if sent is None else sent.get(W.name, ()))
            delta[W] = W.add(one, W.mul(values(W, 1, None, key), two_))
        sm = H(st, flat(out))
        if sent is None: return None if any(x.any() for x in delta.values()) and s.cheat("honest", True) else (out, {v: s.k.tag(h, v, "account", sm) for v in s.k.all})
        return sm, {W: W.add(x, s.draw(W, ("vanish", h, sm, W.name), 1, has=(h,))) for W, x in delta.items()}
    def list_tags(s): return {v: s.k.tag(s.j, v, "dealing", s.dealer.digest) for v in s.k.all} if s.dealer.mine() else {}
    def list_points(s, tags): return s.cheat("points", s.dealer.R) if tags.get(s.j) == s.k.tag(s.dealer.d, s.j, "dealing", s.dealer.digest) else None
    def answer(s, h, msgs, proof):
        if not set(msgs) <= {r.name for r in s.sent}: return None      # only elements under this check, on the view that it computes
        try: sm, pts = s.account(h, msgs, proof[0])
        except Stop: return None
        return s.cheat("points", pts) if proof[1].get(s.j) == s.k.tag(h, s.j, "account", sm) or s.j == h and "own tag" in s.drop else None      # h too answers on its tag only


def program(s):
    """One session. Steps: ('deal', specs), None for a round, ('check', name), ('test', [(box, wire)], name), ('facts', list)."""
    h_, k, key, A = s.head, len(s.head["atts"]), s.k.key[s.j], s.k.A; atts, gn, spare, page = h_["atts"], h_["gate"], s.version["spare"], s.version["lines"]
    if any(("out", a) not in s.facts for a in range(max(atts) - 15)): raise Stop("window")
    J = {x: k * SLOTS[x][1] for x in SLOTS}; nd = int(46 * k * 1.12) + spare if spare >= 0 else 46 * k
    specs = [(("y", a), P, LINES, 1, ("fixed", s.mu, a)) for a in atts] + [(("x",), P, k * 1536, 1, None), (("digit",), N_, 2 * nd, 1, None)] + [(("mask", x), N_, J[x], -1, None) for x in SLOTS]
    if gn is not None: specs.append((("gate",), P, page, 1, ("fixed", s.mu, "gate", gn)))
    L = yield "deal", specs
    big = [L["y", a] for a in atts] + ([L["gate",]] if gn is not None else [])
    (m,), (dg,) = yield from par(ADD23[0].play(s, "add 23", np.concatenate([x.both() for x in big], 1), ADD23[1]), ADD10[0].play(s, "add 10", L["digit",].both(), ADD10[1]))
    yield "check", "check A"
    bare = lambda ring, name, x, row=True: (s.gate("bare", ring, name, [], x, row), x)
    top = [bare(B, "h", m[20:].ravel(), False), bare(B, "tops", dg[6:].ravel(), False)]; yield
    yield "test", top, "test of h"
    h, tops = word(top[0][0].e.reshape(3, -1)), word(top[1][0].e.reshape(4, -1)); keep = [np.nonzero(h[i * LINES:(i + 1) * LINES])[0][:1280] + i * LINES for i in range(k)]
    if any(len(x) < 1280 for x in keep): yield "facts", [(("out", a), "refused") for a, x in zip(atts, keep) if len(x) < 1280]; raise Stop("lines")
    k6, k5 = np.nonzero(tops[:nd])[0][:46 * k], np.nonzero(tops[nd:])[0][:46 * k] + nd
    if min(len(k6), len(k5)) < 46 * k:
        if "void" in s.drop: yield "facts", [(("out", a), "refused") for a in atts]
        raise Stop("void")
    keep = np.array(keep); res = np.concatenate([x.sum for x in big]); y = ((res[keep] + 8191 - (h[keep] << 20) - G1 + 1) % Q).reshape(k, 5, 256)
    x = ((Q - 1) // 2 - 16 * intt(mat(A, ntt(y)))).ravel() % Q
    D, five = bare(P, "D", (x - L["x",].sum) % Q)[0], bare(B, "five", dg[5, k5])[0]
    if gn is not None: kg = np.nonzero(h[k * LINES:])[0] + k * LINES; mid = bare(B, "mid", m[10:20, kg].ravel())[0]
    yield
    lay = lambda a, at: a[:, at].transpose(2, 0, 1).reshape(-1, k)
    def powers(b, at, hh):
        pw = [N_.zero(len(at)) + 1, (L["digit",].sum[at] + 3 - (hh << b)) % p]
        while len(pw) < 2**b:
            new = [s.gate("kept", N_, ("power", b, i), [(pw[len(pw) - 1], pw[i - len(pw) + 1])], N_.zero(len(at))) for i in range(len(pw), min(2 * len(pw) - 1, 2**b))]
            yield
            pw += [t.v for t in new]
        return dg[:b, at], np.array(pw).T @ LAGRANGE[b] % p
    def sort(kind, near, pay):
        o = yield from SORT[kind][0].play(s, ("sort", kind), np.concatenate([near, pay]), SORT[kind][1]); n = SLOTS[kind][1]
        return Box(x=np.array(o[1:n + 1]).transpose(1, 2, 0).reshape(-1, J[kind]), place=np.array(o[n + 1:]).transpose(1, 2, 0).reshape(-1, J[kind]), ok=o[0][0])
    def low():
        w1, nr, pw = yield from ROUND[0].play(s, "round", L["x",].both(D.e, 8191), ROUND[1]); at = np.arange(k * 1536).reshape(k, -1)
        return w1, (yield from sort("w", lay(nr, at), lay(pw, at)))
    def side():
        (nr,) = yield from FLAG[0].play(s, "flag", m[9:20, keep.ravel()], FLAG[1]); at = np.arange(k * 1280).reshape(k, -1)
        return (yield from sort("y", lay(nr, at), lay(np.concatenate([m[:9], m[19:20]])[:, keep.ravel()], at)))
    (w1, Sw), Sy, d6, d5 = yield from par(low(), side(), powers(6, k6, tops[k6]), powers(5, k5, five.e.astype(np.int64) + 2 * tops[k5]))
    yield "check", "check B"
    if gn is not None:
        s.log["gate", gn] = told = (kg - k * LINES, (h[kg] << 10) + word(mid.e.reshape(10, -1))); yield "facts", [(("gate", gn), flat(told))]
    S, th, at = {"w": Sw, "y": Sy}, {}, {"w": slice(0, J["w"]), "y": slice(J["w"], None)}
    for t in S: th[t] = (bare(B, ("theta", t, 0), (S[t].place[:6] ^ d6[0][:, at[t]]).ravel())[0], bare(B, ("theta", t, 1), (S[t].place[6:11] ^ d5[0][:, at[t]]).ravel())[0])
    top = bare(B, "w1", w1.ravel())[0]; yield
    w1 = word(top.e.reshape(4, k, -1)); ct = [challenge(s.mu, v) for v in w1]; c = [sample_in_ball(v) for v in ct]
    e = {"w": np.array([times(v, key.p2, p).reshape(24, 64) for v in c]), "y": np.array([times(v, key.p1, p).reshape(20, 64) for v in c])}
    def tables(t):
        lam, lo, hi = yield from MASK[t][0].play(s, ("mask", t), np.concatenate([L["mask", t].both(-516 if t == "w" else -514), S[t].x]), MASK[t][1])
        lam = lam[0].copy(); lam[::SLOTS[t][1]] ^= 1 ^ S[t].ok; S[t].lam, S[t].A, S[t].B = lam, hi.T, lo.T
    def fetch(t):
        hot = lambda d, b, u: np.take_along_axis(d[1][at[t]], np.arange(2**b) ^ word(u.e.reshape(b, -1))[:, None], 1)
        n, hh = SLOTS[t][1], e[t].shape[1]; b, S[t].a, E = hot(d6, 6, th[t][0]), hot(d5, 5, th[t][1])[:, :hh], np.repeat(e[t], n, 0)
        Y = s.gate("kept", N_, ("fetch", t), [(np.repeat(b[:, i], hh), E[:, :, i].ravel()) for i in range(64)], N_.zero(J[t] * hh),
                   terms=lambda w: [(np.einsum("jhd,jhi->jid", w.reshape(J[t], hh, -1), E).reshape(-1, DEG) % p, b.ravel())]); yield
        S[t].Y = Y.v.reshape(J[t], hh)
    yield from par(fetch("w"), fetch("y"), tables("w"), tables("y"))
    yield "check", "check C"
    v = {t: s.gate("open", N_, ("shift", t), [(S[t].a[:, i], S[t].Y[:, i]) for i in range(S[t].Y.shape[1])], L["mask", t].sum) for t in S}; yield
    def mark(t):
        T = (np.arange(34 * 32).reshape(1, 34, 32) + v[t].e[:, None, None] + 196) % p < 393; full, some = T.all(2), T.any(2) & ~T.all(2)
        a = np.argsort(~some, 1, kind="stable")[:, :3]; use, r = np.take_along_axis(some, a, 1), np.arange(J[t])
        return s.gate("kept", B, ("mark", t), [(S[t].A[r, a[:, i]] * use[:, i], np.bitwise_xor.reduce(S[t].B * T[r, a[:, i]], 1)) for i in range(3)], S[t].lam ^ np.bitwise_xor.reduce(S[t].A * full, 1))
    mk = {t: mark(t) for t in S}; yield
    yield "check", "check D"
    mk = [bare(B, ("marks", t), mk[t].v, False) for t in S]; yield
    yield "test", mk, "test of marks"
    bad = mk[0][0].e.reshape(k, -1).any(1) | mk[1][0].e.reshape(k, -1).any(1)
    for i, a in enumerate(atts): s.log["passed", a] = (h[i * LINES:(i + 1) * LINES], w1[i])
    yield "facts", [(("out", a), "refused") if b else (("passed", a), flat(s.log["passed", a])) for a, b in zip(atts, bad)]


def finish(s):
    """Steps 7 and 8, on facts and with no session."""
    a, n, told, key, omega, R = s.head["a"], s.head["n"], s.head["told"], s.k.key[s.j], s.version["omega"], 2**BITS - 1
    if any(s.facts.get(x) != flat(v) for x, v in told.items()) or ("passed", a) not in told: raise Stop("facts")
    if any(("out", b) not in s.facts for b in range(a)) and "order" not in s.drop: raise Stop("order")
    if n != sum(s.facts.get(("out", b)) == "count" for b in range(a)) and "gate number" not in s.drop: raise Stop("gate")
    pages = [x[1] for x in told if x[0] == "gate"]
    if pages != [(n, i) for i in range(len(pages))] and "pages" not in s.drop or sum(len(told["gate", x][0]) for x in pages[:-1]) >= 1536: raise Stop("pages")
    gate = np.concatenate([(s.draw(P, ("fixed", s.mu, "gate", x), s.version["lines"])[told["gate", x][0]] + 8191 - (told["gate", x][1] << 10)) % Q for x in pages])[:1536]
    if len(gate) < 1536: raise Stop("pages")
    h, w1 = told["passed", a]; keep = np.nonzero(h)[0][:1280]; ct = challenge(s.mu, w1); c = sample_in_ball(ct)
    y = ((s.draw(P, ("fixed", s.mu, a), LINES)[keep] + 8191 - (h[keep] << 20) - G1 + 1) % Q).reshape(5, 256); x = ((Q - 1) // 2 - 16 * s.k.mv(y)).ravel() % Q
    bare = lambda name, x: (s.gate("bare", P, name, [], x, False), x)
    V = bare("low", ((x - w1) * pow(16, -1, Q) + times(c, key.q2, Q).ravel() + gate) % Q); yield
    yield "test", [V], "test of low"
    V, e0 = V[0].e, centre(times(c, s.k.t0, Q).ravel()); lo, hi = hints(np.maximum(V - R, 197), e0, w1), hints(np.minimum(V, G - 197), e0, w1); count = (lo & hi).sum()
    if count <= omega < (lo | hi).sum() or "band rule" in s.drop:
        doubt = np.nonzero(lo ^ hi | ("band rule" in s.drop))[0]; u = bare("band", gate[doubt]); yield
        yield "test", [u], "test of band"
        count += hints(V[doubt] - u[0].e, e0[doubt], w1[doubt]).sum()
    if count > omega: yield "facts", [(("out", a), "count")]; raise Stop("count")
    bare("z", (y + times(c, key.q1, Q)).ravel() % Q); yield
    return Box(ct=ct, c=c, w1=w1.reshape(6, 256), V=V)


class Coordinator:
    """An honest member, unless 'move' changes replies. 'order' ranks senders, 'silent(j, n)' says whether j keeps silent at step n, and 'form' names the first check."""
    def __init__(o, keys, me=1, order=None, leaders=None, form="all", cheat={}, silent=lambda j, n: False, drop=(), move=None, restart=()):
        o.k, o.me, o.order, o.leaders, o.form, o.cheat, o.silent, o.drop, o.move, o.restart = keys, me, order or keys.all, leaders or keys.all, form, cheat, silent, drop, move, restart
        o.out, o.log, o.facts, o.told, o.bytes, o.number, o.seen = set(), [], {}, {}, [], 0, {}
    def build(o, j, head, script):
        s = Proc(o.k, j, head, o.drop, o.cheat.get(j))
        for kind, x in script:
            if s.kind() == "stop": break
            if kind != s.kind() and "kind of each step" not in s.drop: s.step = ("stop", "step"); break      # the party's own program says what comes next
            if kind in ("deal", "round"): s.feed(kind, x)
            elif kind == "facts": s.facts |= dict(s.step[1]); s.go()
            else:
                if not s.holds(x, kind, s.step[-1], s.V) and s.step[-1] not in s.drop: s.step = ("stop", "no pass"); break
                if kind == "check": s.passed()
                s.go()
        return s
    def name(o, j, why): o.out.add(j); o.log.append((j, why))
    def whole(o, ring, got):      # all points of a bare value, decoded
        for j in got:
            if not any(j in T and fit(ring, {a: got[a] for a in T}, o.k.f) for T in combinations(got, 2 * o.k.f + 1)): o.name(j, "point")
        return decode(ring, got, o.k.f, 0)
    def round(o, live, used):
        got, reply, me = {j: {b.name: b.msg() for b in s.places} for j, s in live.items()}, {}, live[o.me]; o.bytes.append({j: flat(m) for j, m in got.items()})
        for j in [j for j, m in got.items() if not all(SE.fits(m[b.name], B, -(-b.n // 5), 32) if b.ring is B else SE.fits(m[b.name], b.ring, b.n) for b in me.places)]: o.name(j, "form"); del got[j]
        for b in me.places:
            use = [j for j in o.order if j in got][:o.k.f + 1 if b.kind == "bare" else 2 * o.k.f + 1]
            e = o.whole(b.ring, {j: m[b.name] for j, m in got.items()}) if b.kind == "bare" and o.all_points else through(b.ring, {j: got[j][b.name] for j in use}, 0)
            reply[b.name] = unbundle(e, b.n) if b.ring is B else e; o.seen[b.name] = reply[b.name].copy()
            for j in use: used.setdefault(j, {})[me.V, b.name] = got[j][b.name]
        if o.move: o.move(reply)
        return reply, got
    def folds(o, live, used, number):
        runs = {j: s.by_folds(number) for j, s in live.items()}
        while [next(g, "end") for g in runs.values()][0] != "end":
            reply, _ = o.round(live, used)
            for s in live.values(): s.take(reply)
        got = {j: s.toward() for j, s in live.items()}
        return {v: s.verdict({a: m[v] for a, m in got.items() if a != v}) for v, s in live.items()}
    def dispute(o, live, used):
        me, k = live[o.me], o.k
        def judge(h, pts, at, why, rings=RINGS):
            val = [decode(W, {j: x[W] for j, x in pts.items() if points(x, {R: R for R in rings})}, k.f, at) for W in rings]
            if any(v is None for v in val): o.name(h, "not cleared")
            elif any(v.any() for v in val): o.name(h, why)
        if me.dealer and me.dealer.d not in o.out: tags = live[me.dealer.d].list_tags() if me.dealer.d in live else {}; judge(me.dealer.d, {j: x for j, s in live.items() if (x := s.list_points(tags))}, 0, "dealing")
        for h, msgs in used.items() if not me.dealer or me.dealer.d not in o.out else ():
            if h in o.out: continue
            proof = live[h].account(h, msgs) if h in live else None; judge(h, {j: x for j, s in live.items() if proof and (x := s.answer(h, msgs, proof))}, h, "account", [W for W in RINGS if any(r.name in msgs and r.ring.fam == W.fam for r in me.sent)])
    def session(o, head, stop=None, script=()):
        """Gives the last step at the coordinator and the script."""
        script, used, o.all_points, procs = list(script), {}, False, {}; mark = max([i + 1 for i, x in enumerate(script) if x[0] == "check"] + [0])
        while True:
            n = len(script)
            if n in o.restart: procs = {}
            for j in o.k.all:
                if j not in o.out and not o.silent(j, n) and (j not in procs or procs[j].n != n): procs[j] = o.build(j, head, script); procs[j].n = n
            live = {j: s for j, s in procs.items() if j not in o.out and not o.silent(j, n)}; me = o.mine = live[o.me]
            kind = me.kind(); live = {j: s for j, s in live.items() if s.kind() == kind}
            if kind in ("end", "stop") or stop and stop(me): o.told |= me.log; return me.step, script
            if kind == "deal":
                if head["list"] not in live: return ("stop", "list"), script
                x = live[head["list"]].deal(head["list"], live[head["list"]].step[1]); o.bytes.append(flat(x))
                if o.move: o.move(x)
                for s in live.values(): s.feed(kind, x)
                if me.kind() == "stop" and not o.move: o.name(head["list"], "form")
            elif kind == "round":
                x = o.round(live, used)
                for s in live.values(): s.feed(kind, x)
            elif kind == "facts":
                x = None
                for a, w in me.step[1]: o.facts[a] = (w, {j: s.vouch("fact", s.mu, a, w) for j, s in live.items()})
                for s in live.values(): s.facts |= dict(s.step[1]); s.go()
            else:
                name = me.step[-1]
                if name in o.drop: ok = dict.fromkeys(live, True)
                elif kind == "test": got = {j: s.test() for j, s in live.items()}; ok = {j: s.accept(got) for j, s in live.items()}
                else:
                    ok = {}
                    if o.form == "all" and len(live) == o.k.N: got = {j: s.by_all() for j, s in live.items()}; ok = {j: s.all_fit(got) for j, s in live.items()}
                    if not ok or not ok[o.me]: ok = o.folds(live, used, n)
                o.ok = ok
                if not ok[o.me]:
                    o.log.append((name, "fails"))
                    if o.move: return ("stop", name), script
                    if kind == "test": o.all_points = True; script = script[:-1]
                    else:
                        o.dispute(live, used); assert o.out & {*used, me.dealer and me.dealer.d}
                        if mark == 0: return ("stop", "list"), script
                        script, used = script[:mark], {}
                    procs = {}; continue
                x = {j: s.vouch(kind, name, s.V) for j, s in live.items() if ok[j]}
                if not all(ok.values()): o.log.append((name, "tags relayed"))
                for j, s in live.items():
                    if kind == "check": s.passed()
                    s.go() if s.holds(x, kind, name, s.V) else procs.pop(j)
                if kind == "check": used, mark = {}, n + 1
            script.append((kind, x))
            for j, s in procs.items(): s.n = n + 1 if j in live else s.n
    def head(o, msg, atts, gate, **more):
        o.number += 1
        return dict(msg=msg, atts=atts, gate=gate, number=o.number, list=next(j for j in o.leaders if j not in o.out and not o.silent(j, 0)), facts=dict(o.facts)) | more
    def last(o, msg, a, n, pages, **more):
        """Steps 7 and 8. Gives the signature, or the reason of a stop."""
        (kind, out), script = o.session(dict(msg=msg, a=a, n=n, told={x: o.told[x] for x in [("passed", a)] + [("gate", g) for g in pages]}, facts=dict(o.facts)) | more)
        if kind == "stop": return out
        got = {j: m["z"] for j, m in script[-1][1][1].items()}; o.end = out
        def sig(z):
            z = centre(z.reshape(5, 256)); h = high_bits(o.k.mv(z) - times(out.c, o.k.t1 << 13, Q)) != out.w1
            return sig_encode(out.ct, z, h) if h.sum() <= 55 and abs(z).max() < G1 - BETA else b""
        return sig(script[-1][1][0]["z"]) or sig(o.whole(P, got))
    def sign(o, msg, k=1, start=None, **more):
        while True:
            a = next(a for a in range(256) if ("out", a) not in o.facts); n = sum(w == "count" for w, _ in o.facts.values()); pages = [x[1] for x in o.facts if x[0] == "gate" and x[1][0] == n]
            full = sum(len(o.told["gate", x][0]) for x in pages) >= 1536
            if ("passed", a) in o.facts and full:
                out = o.last(msg, a, n, pages, **more)
                if out != "count": return out
            else:
                head, script = start or (o.head(msg, tuple(range(a, a + k)), None if full else (n, len(pages)), **more), ()); start = None
                o.log.append(("session", o.session(head, script=script)[0][1]))


def stock(keys, msg, omega=55, skip=0):
    """The standard's signer on the fixed nonces, on values: the signature, its attempt and how each attempt ended."""
    mu, ends = message_rep(keys.pk, msg), []
    for a in range(256):
        y = nonce(keys, mu, a)
        if y is None: ends.append("lines"); continue
        w = keys.mv(y); w1 = high_bits(w); ct = challenge(mu, w1); c = sample_in_ball(ct)
        z, r = y + centre(times(c, keys.s1, Q)), (w - times(c, keys.s2, Q)) % Q; h = high_bits(r + times(c, keys.t0, Q)) != high_bits(r)
        ends.append("low" if abs(centre(r - G * high_bits(r))).max() >= G2 - BETA else "z" if abs(z).max() >= G1 - BETA else "count" if h.sum() > omega else "sign")
        if ends[-1] == "sign":
            if skip == 0: return sig_encode(ct, z, h) if omega == 55 else None, a, ends
            skip -= 1
def nonce(keys, mu, a):
    r = (sum(values(P, LINES, None, keys.seed[V], ("fixed", mu, a)) for V in keys.sets) % Q) + 8191; r = r[r >> 20 > 0][:1280]
    return (r % 2**20 - G1 + 1).reshape(5, 256) if len(r) == 1280 else None
