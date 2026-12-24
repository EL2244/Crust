"""Profiles, wires and the ideal gates for names_serac_inputs.py. Rings, streams and FIPS 204 are those of names_serac_toy.py, at full size.

A wire is a plain description: pieces from seeds, stored points, constants and linear maps. A party computes its points from its own seeds and store.
A field that ends in ? may be left out: it is an input of some steps only, or a copy that a party drops while it keeps the rule which forms the value.
A corrupt party runs the same code. It skips the named tests, and keeps those on order, form and what it holds.
"""
from _names_serac_group import *
from _inputs_kit import Net, Party, Refused, controls, step, wire

RINGS, SLOT, SIZE = {"q": Fq, "P": FP, "B": B, "R": RR}, (0, 31, 30), {"s1": ("q", 1280), "s2": ("q", 1536), "gam": ("P", 256), "s1r": ("R", 1280)}
FIT = dict(form="robust", noise=1.0, margin=16 * 196, spare=1, rules=("near",))      # factor on the deviation of y, margin of the window, keepers beside f
def on(net, rule): net.met.add(rule); return rule not in net.drop      # a rule on labels, which all parties read alike
def held(d, k):
    if k not in d: raise Refused("not held")
    return d[k]
def same(a, b): return enc(a) == enc(b)
def new_key(seed):
    rng = np.random.default_rng(seed)
    while True:
        s1 = rng.integers(-4, 5, 1280); gam = star(s1, s1)
        if gam[0] <= 9125 and (gam[1:128]**2).sum() <= 10212485: break
    s2, rho = rng.integers(-4, 5, 1536), rng.bytes(32); return Box(s1=s1, s2=s2, gam=gam, rho=rho, t=(mat_vec(matrix(rho), s1 % q, ZETAS) + s2) % q)
matrix = lru_cache(None)(lambda rho: expand_a(ps, rho))
KEYS = [new_key(i) for i in range(3)]
pk_of = lambda rho, t1: pk_encode(rho, t1)
tr_of = lambda rho, t1: hashlib.shake_256(pk_encode(rho, t1)).digest(64)
formatted = lambda ctx, msg: bytes([0, len(ctx) % 256]) + ctx + msg
bits = lambda v: (v >> np.arange(4)[:, None] & 1).astype(np.uint8).ravel()
ordered = lambda S, inside: all(type(j) is int for j in S) and list(S) == sorted(set(S)) and set(S) <= set(inside)


class Prof:
    def __init__(p, **d):
        p.d = FIT | dict(idx=4, gmax=GMAX, ranges=((0, 64),)) | d; p.__dict__.update(p.d); p.hash, p.all = H("profile", p.d), tuple(range(1, p.N + 1))
        p.sets, p.sd = list(combinations(p.all, p.f)), (p.noise * ((1.7 * STEP**2 + 32 * 1183**2) / (p.f + 1))**.5, 1200 / (p.f + 1)**.5)
        p.terms = (p.kems, p.links, p.f)
    def line(p, M): return dict(p.ranges).get(M, 64)      # the range of the code among M preparers
    def blocks(p, S, s):
        T = len(S); ends = [768 * b // T for b in range(T + 1)]
        return [(b, (768 * s + ends[b], 768 * s + ends[b + 1]), tuple(sorted({S[(b + i) % T] for i in range(T // 2 + 1)}))) for b in range(T)]
    def keepers(p, S): return S[:p.f + p.spare]
    def inside(p, x, line): return bool(x.min() >= p.margin + line and x.max() < q - p.margin - line)


# ---- wires
def draw(ring, label, n, whole=False, known=(), rule=None, slot=0): return ("d", ring, label, n, whole, tuple(known), rule, slot)
def own(ring, label, n, known, whole=True): return ("o", ring, label, n, whole, tuple(known))      # a value that j knows, read at j
def const(ring, v): return ("c", ring, RINGS[ring].up(v))
def add(*e): return ("+",) + e
def neg(e): return ("*", -1, e)
def ring_of(e): return SIZE[e[2]][0] if e[0] == "k" and len(e) < 5 else e[4] if e[0] == "k" else e[1] if e[0] in "docw" else ring_of(e[-1])
def strip(e):
    if e[0] == "c": return ("c", e[1], len(e[2]))
    return e[:1] + tuple(strip(x) for x in e[1:]) if e[0] in ("+", "cat") else e[:-1] + (strip(e[-1]),) if e[0] not in "dowk" else e
def leaves(e): return [e] if e[0] in "dowkc" else [y for x in (e[1:] if e[0] in ("+", "cat") else e[-1:]) for y in leaves(x)]
chi = lru_cache(8)(lambda seed: (words(40 * 1280, "x", seed) % np.uint64(R17)).astype(np.int64).reshape(40, -1))
weigh = lru_cache(64)(lambda ring, t, n, seed: weights(RINGS[ring], t, n, seed))


class At:
    """The points of holder l on its seeds and store, for wires that are read at j. l = None sums pieces, which gives values."""
    def __init__(s, net, seeds, l, j=0, store=None): s.net, s.seeds, s.l, s.j, s.store = net, seeds, l, j, store or {}
    def phi(s, ring, U, slot=0, j=0):
        x = SLOT[slot]; w = ring.pt(1) if s.l is None else lag(ring, s.l, x, (x,) + U)
        return ring.mul(w, ring.inv(lag(ring, j, x, (x,) + U))) if j else w
    def sum(s, ring, n, sets, get, slot=0, j=0, small=False):
        out = ring.zero(n)
        for U in sets: out = ring.add(out, get(U)[:, :1] * s.phi(ring, U, slot, j) if small else ring.mul(s.phi(ring, U, slot, j), get(U)))
        return out
    def __call__(s, e, part="all"):
        op = e[0]
        if op == "c": return RINGS[e[1]].zero(e[2] if type(e[2]) is int else len(e[2])) if part == "h" or type(e[2]) is int else e[2]
        if op in "dowk" and part == "p": return RINGS[ring_of(e)].zero(SIZE[e[2]][1] if op == "k" else e[3])
        if op == "k":
            v = held(s.store, e[1])["pts"][e[2], e[3]]; ring = RINGS[ring_of(e)]
            return v if ring.name == SIZE[e[2]][0] else ring.up(v % 2 if ring is B else v)
        ring = RINGS[ring_of(e)]
        if op in "do":
            get = (lambda U: near(piece(s.seeds[U], RR, e[3], False, e[2])[:, 0]) % P) if op == "d" and e[6] else (lambda U: piece(s.seeds[U], ring, e[3], e[4], e[2]))
            memo, at = s.net.__dict__.setdefault("memo", {}), (tuple(s.seeds.values()), s.l, s.j * (op == "o"), e)      # a cache of pure computations
            if at not in memo: memo[at] = s.sum(ring, e[3], [U for U in s.seeds if not set(U) & set(e[5])], get, e[7] if op == "d" else 0, s.j if op == "o" else 0, ring is RR and not e[4])
            return memo[at]
        if op == "w":
            _, _, label, n, O = e; out = ring.zero(n)
            for U in s.seeds:
                if s.j in U: continue
                zero = [u for u in U if u in O] + [0]; d = len(O) - len(zero); w = s.phi(ring, U, 0, s.j)
                for x in zero: w = ring.mul(w, ring.sub(ring.pt(s.j), ring.pt(x)))
                rr = piece(s.seeds[U], ring, n * len(O), True, label).reshape((len(O), n) + ring.tail) if d > 0 else None
                for t in range(max(d, 0)): out = ring.add(out, ring.mul(w, rr[t])); w = ring.mul(w, ring.pt(s.j))
            return ring.mul(lag(ring, 0, s.j, O), out)
        if op == "+":
            out = s(e[1], part)
            for x in e[2:]: out = ring.add(out, s(x, part))
            return out
        if op == "cat": return np.concatenate([s(x, part) for x in e[1:]])
        v = s(e[-1], part)
        if op == "*": return v if ring is B and type(e[1]) is int else v * e[1] % (R17 if ring is RR else ring.m) if type(e[1]) is int else ring.mul(e[1], v)
        if op == "at": return v[e[1]:e[2]]
        if op == "col": return v.reshape(4, -1)[:, e[1]:e[2]].ravel()
        if op == "W": return dot(ring, weigh(ring.name, e[1], len(v), e[2]), v)
        if op == "X": return chi(e[1]) @ v % R17
        if op == "poly": return times(e[1], v) % q
        if op == "ip": return np.array([FP.up(e[1]) @ v % P], object)
        if op == "rep": return np.repeat(v, e[1])
        if op == "arc": return B.total(v[(e[1] + np.arange(33)) % 64])[None]
        raise Refused("form")
    def veil(s, ring, label, n): return s.sum(ring, n, [U for U in s.seeds if s.j in U], lambda U: piece(s.seeds[U], ring, n, True, label))


def share(ring, rng, v, f, at, slot=0):
    co, out = [ring.rand(len(v), True, rng.bytes(16)) for _ in range(f)], {}
    for j in at:
        d, y = ring.sub(ring.pt(j), ring.pt(SLOT[slot])), ring.zero(len(v))
        for c in co: y = ring.mul(ring.add(y, c), d)
        out[j] = ring.add(y, ring.up(v))
    return out
def forms(f): return [("s1", 0), ("s2", 0), ("gam", 0)] + [("s1r", s) for s in range(f + 1)]
def part_of(key, x): return {"s1": key.s1, "s2": key.s2, "gam": key.gam, "s1r": key.s1}[x]
def stream(key, ring, n, label, a, b, lay):
    """A pad of a pair. Steps after the message read the layer key, whose label holds kid and set-up, and terms read a term key."""
    k = key if label[0] in ("pad", "term") else H("layer", key, lay, min(a, b), max(a, b)); ring = RINGS[ring]
    return ring.rand(n, ring is not B or label[0] == "release", k, label, min(a, b), max(a, b))
def pairkey(kid, a, b): return own("B", ("key", kid, min(a, b), max(a, b)), KEY, (a, b))
def star17(x, s):
    """The star of points in the Galois ring: sum over l of x_l(X) s_l(1/X)."""
    out = np.zeros((256, 9), np.int64)
    for i in range(5):
        for k in range(5):
            for lo in (0, 9): out[:, i + k] += star(x[:, i] >> lo & 511 if lo == 0 else x[:, i] >> 9, s[:, k]) % R17 << lo
    for i in (8, 7, 6, 5): out[:, i - 3] -= out[:, i]; out[:, i - 5] -= out[:, i]
    return out[:, :5] % R17
def tree(leaf):
    rows = [leaf]
    while len(rows[-1]) > 1: x = rows[-1] + rows[-1][-1:] * (len(rows[-1]) % 2); rows.append([H("node", x[i], x[i + 1]) for i in range(0, len(x), 2)])
    return rows
def path(rows, at): return tuple((r + r[-1:])[(at >> k) ^ 1] for k, r in enumerate(rows[:-1]))
def climb(leaf, at, pth):
    for k, x in enumerate(pth): leaf = H("node", x, leaf) if at >> k & 1 else H("node", leaf, x)
    return leaf
def noise(p, rid, a, j, kappa, sh):
    rng = np.random.default_rng(words(4, "seed", kappa, rid, a, j))
    return (q * sh + np.rint(rng.normal(0, R17 * p.sd[0], 1280)).astype(np.int64) + 2**16 >> 17) % q, np.rint(rng.normal(0, p.sd[1], 1536)).astype(np.int64)
def arc_of(D): return -(-((int(D[0]) << 41) + LEVEL * P) // (P << 35))
kappa = lambda rid, a, j: own("B", ("noise", rid, a, j), KEY, (j,))
termkey = lambda rid, a, j, l: own("B", ("termkey", rid, a, min(j, l), max(j, l)), KEY, (j, l))
dither = lambda rid, a, j: own("B", ("dither", rid, a, j), 6144, (j,), False)
cover = lambda rid, j, i: own("q", ("list", rid, j, i), 1280, (j,))
value = lambda e: ("d", e[1], e[2], e[3], e[4], e[5], None, 0)      # the same pieces as a wire in slot 1


class Engine:
    """Ideal set-ups, key generations, gates and folds. Values are functions of the seeds and the name. Outputs are masks from the seeds plus public values."""
    def __init__(e, net): e.net, e.setups, e.calls, e.keys, e.next, e.true = net, {}, {}, {}, 0, {}
    def call(e, j, *name): e.calls.setdefault(name, set()).add(j)
    def setup(e, p, name):
        if name not in e.setups and e.calls.get(("setup", name), set()) >= set(p.all): e.setups[name] = {U: e.net.rng.bytes(32) for U in p.sets}
        return held(e.setups, name)
    def at(e, su): return At(e.net, e.setups[su], None)
    def out(e, su, w, v): return RINGS[w[1]].sub(RINGS[w[1]].up(v), e.at(su)(w))
    def keygen(e, p, su, name, fail=False):
        if not e.calls.get(("key", name), set()) >= set(p.all): return None
        key = KEYS[e.next % 3]; e.next += 1; e.keys[H("keyname", name)] = key
        e.true[name] = dict(ok=not fail, rho=key.rho, t=key.t, e={x: e.out(su, draw(SIZE[x[0]][0], ("key", name) + x, SIZE[x[0]][1], True, slot=x[1]), part_of(key, x[0])) for x in forms(p.f)})
        return e.true[name] | ({"key": key} if fail else {})
    def gates(e, p, req, rid, g1, J, xi, coin=1):
        """xi lists the wires of the stage items. The gates run once all preparers have taken one reply to round 1."""
        if not e.calls.get(("round", rid, g1), set()) >= set(req["M"]): return None
        su, at = req["setup"], e.at(req["setup"]); rng, out = np.random.default_rng(words(4, list(e.setups[su].values()), rid)), []
        for i in range(req["count"]):
            if req["kind"] == "non": x = rng.choice(63, 1280, p=MASS / MASS.sum()) - 31; e.true[rid, i] = x; out.append(e.out(su, draw("R", ("x", rid, i), 1280, slot=i % (p.f + 1)), x))
            if req["kind"] == "kit":
                E = int(coin * rng.exponential() * 2**41 / CIRCLE); E = E if E < 2**40 else 2**40 + int(rng.integers(2**29))
                o = sum((int(piece(k, FP, 1, False, ("kit", rid, i))[0]) << 41) // P for k in e.setups[su].values()) + E
                out.append(e.out(su, draw("B", ("cell", rid, i), 64, slot=i % (p.f + 1)), np.arange(64) == o % 2**41 >> 35))
            if req["kind"] == "att":
                U = sum(number(at(value(dither(rid, i, j)))) for j in req["S"][:p.f + 1]); w1 = (U - (at(xi[i]) + 16 * OM * J[i]) % q) % 16
                out.append(e.out(su, draw("B", ("W", rid, i), 6144), bits((w1 - (J[i] >> r - 4)) % 16)))
        e.true["gates", rid, g1] = out; return out
    def fold(e, su, name, good, told):
        """A wire of degree f whose value is zero exactly if the told values are the true ones."""
        w = draw("q", ("fold", name), 3); return add(w, const("q", e.out(su, w, np.zeros(3, np.int64) if good else Fq.rand(3, True, name, told) | 1)))
    def fold_batch(e, su, rid, g1, told): return e.fold(su, rid, same(e.true.get(("gates", rid, g1)), list(told)), told)
    def fold_run(e, su, name, rid, kid, told):
        at = e.at(su); good = all(same((star(e.true[rid, i], e.keys[kid].s1) - at(draw("R", ("umask", rid, i), 256))[:, 0]) % R17, v) for i, v in enumerate(told))
        return e.fold(su, name, good, told)
