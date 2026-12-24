"""Exact distances on a tiny engine under adaptive corruption (proofs/seed-engine-adaptive.md).

Run: python3 engine_adaptive_exact.py        (about three minutes)
Values lie in F_5. Pieces of seeds, pads and blinds are uniform unknowns. A run branches on a value only where a product or a public reply needs it,
so each leaf gives the adversary's whole view as a uniform point of an affine space, and distances between games are exact.
real: the protocol. late: sums are shifted when they close, and pads are set at a fall. B: a member of B shifts its own message, and nothing is set.
first: the first honest sender under a label shifts its message, nothing is set, and a party erases the keys of a round's pads when it sends.
Set-up, names, Fetch, Shift, folds and the link are left out. The round of approval is ideal, and so are tests unless a plan asks for real ones.
"""
import sys
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product
from multiprocessing import Pool

import numpy as np
from numba import njit

p, INF = 5, 5
INV = [0, 1, 3, 2, 4]
def into(o, b, k=1):
    for x, c in b.items():
        c = (o.get(x, 0) + k * c) % p
        if c: o[x] = c
        else: o.pop(x, 0)
    return o
def add(a, b, k=1): return into(dict(a), b, k)
def num(c): return {0: c % p} if c % p else {}
def scale(a, k): return {x: c * k % p for x, c in a.items()} if k % p else {}


@njit(cache=False)
def reduce_(A, p):
    r, piv = 0, np.zeros(min(A.shape), np.int64)
    for c in range(A.shape[1]):
        if r == len(A): break
        at = r
        while at < len(A) and A[at, c] == 0: at += 1
        if at == len(A): continue
        k = 1
        while k * A[at, c] % p != 1: k += 1
        row = A[at] * k % p; A[at] = A[r]; A[r] = row
        for i in range(len(A)):
            if i != r and A[i, c]: A[i] = (A[i] + (p - A[i, c]) * row) % p
        piv[r] = c; r += 1
    return A[:r], piv[:r]
def rref(A, m=p): R, piv = reduce_(np.ascontiguousarray(A % m, np.int64).copy(), m); return R, list(piv)
@lru_cache(None)
def checks(raw, shape):
    """Rows that vanish on the column space, in reduced form."""
    R, piv = rref(np.frombuffer(raw, np.int64).reshape(shape).T); n = shape[0]; free = [c for c in range(n) if c not in piv]
    K = np.zeros((len(free), n), np.int64)
    for i, c in enumerate(free): K[i, c] = 1; K[i, piv] = -R[:, c] % p
    return rref(K)[0] if free else K
@lru_cache(None)
def phi(U, j):
    """The point of j on the polynomial with value 1 at 0 and zeros on U. Party 5 stands at infinity and holds the top coefficient."""
    if j == 0: return 1
    out = 1
    for u in U:
        if u != INF: out = out * (-INV[u] if j == INF else 1 - j * INV[u]) % p
    return out
@lru_cache(None)
def weights(panel):
    d = len(panel) - 1; V = np.array([[int(i == d) if j == INF else pow(j, i, p) for j in panel] + [int(i == 0)] for i in range(d + 1)])
    return dict(zip(panel, map(int, rref(V)[0][:, -1])))


class Halt(Exception): pass


class Game:
    def __init__(g, prog, mode, plan, path):
        g.prog, g.mode, g.plan, g.path, g.at, g.mass = prog, mode, plan, path, 0, 1.0
        g.all = tuple(range(1, prog.N + 1)); g.sets = list(combinations(g.all, prog.f))
        g.ids, g.sub, g.seen, g.public, g.C = {}, {}, [], [], set()
        g.view, g.live, g.sent, g.set, g.carry, g.closed = dict.fromkeys(g.all, ()), set(g.all), {}, {}, {}, set()
        g.copy, g.settled, g.flags, g.began, g.memo, g.gone, g.tested = {}, None, set(), {}, {}, set(), set()

    def pick(g, k):
        if g.at == len(g.path): g.path.append([0, k])
        g.at += 1; g.mass /= k
        return g.path[g.at - 1][0]
    def var(g, *name): return {g.ids.setdefault(name, len(g.ids) + 1): 1}
    def norm(g, a):
        if g.sub.keys().isdisjoint(a): return a
        out = {x: c for x, c in a.items() if x not in g.sub}
        for x, c in a.items():
            if x in g.sub: into(out, g.sub[x], c)
        return out
    def force(g, a):
        a = g.norm(a); x = max(a, default=0)
        if x == 0: return a.get(0, 0)
        v = g.pick(p); g.sub[x] = new = scale(add(num(v), {y: c for y, c in a.items() if y != x}, -1), INV[a[x]])
        for y, b in g.sub.items():
            if x in b: g.sub[y] = add({z: e for z, e in b.items() if z != x}, new, b[x])
        return v
    def wire(g, name, j, owner=None):
        if (name, j) not in g.memo: g.memo[name, j] = {g.ids.setdefault((name, U), len(g.ids) + 1): phi(U, j) for U in g.sets if j not in U and owner not in U}
        return g.memo[name, j]
    def rows(g, r, j, view):
        if (r, j, view) not in g.memo: g.memo[r, j, view] = [g.force(d) for d in g.prog.rows(g, r, j, view)]
        return g.memo[r, j, view]
    def const(g, c, j): return {} if j == INF else num(c)
    def mul(g, a, b): return num(g.force(a) * g.force(b))
    def see(g, tag, a): g.seen.append((tag, a))

    def pad(g, a, b, label):
        key = (min(a, b), max(a, b), label)
        if key not in g.set:
            g.set[key] = {}
            if any((label[0], x) not in g.gone for x in g.C & {a, b}): g.see(("pad",) + key, g.var("pad", key))
        return add(g.var("pad", key), g.set[key]) if g.set[key] else g.var("pad", key)
    def label(g, r, view, v): return (r, view if g.plan.get("digest", 1) else None, v)
    def senders(g, r): return g.plan.get("senders", {}).get(r, g.prog.rounds[r][1] or g.all)
    def term(g, r, j, view, v=None):
        if v is None: a = g.prog.form(g, r, j, view) if j != INF or len(g.senders(r)) == g.prog.f + 1 else {}      # a wire has no coefficient above its degree
        else:
            a = {}
            for i, d in enumerate(g.rows(r, j, view)): into(a, g.wire(("blind", r, v, i), j), d)
        return scale(a, weights(g.senders(r))[j]) if j else a
    def message(g, r, j, view, v=None):
        a, lab = g.term(r, j, view, v), g.label(r, view, v)
        for l in g.senders(r):
            if l != j: into(a, g.pad(j, l, lab), 1 if j < l else -1)
        return a

    def shift(g, r, view, v):
        """The value that the outside process shows, less the true sum."""
        if r not in g.prog.marked or g.mode == "real" or v and not g.plan.get("mend", 1): return {}
        want = scale(g.wire(("blind", r, v, 0), 0), g.prog.false(g, view)) if v else g.prog.shown(g, r, view)
        return add(want, g.term(r, 0, view, v), -1)
    def close(g, r, view, v, fell=None):
        """In the late game: the shift of a label that closes now goes to the last sender, or under a pad of the party that falls."""
        lab = g.label(r, view, v); got = g.sent.get(lab, {})
        if lab in g.closed or any(j not in g.C and j not in got for j in g.senders(r)) or not set(got) - g.C: return {}
        g.closed.add(lab); g.note(r, view, v)
        if g.mode != "late" or fell and not g.plan.get("set", 1): return {}
        d, h = g.shift(r, view, v), max(set(got) - g.C) if fell else list(got)[-1]
        g.carry[lab] = (h, d)
        if fell: g.move(lab, h, fell, d)
        return d
    def move(g, lab, h, j, d):
        key = (min(h, j), max(h, j), lab); g.set[key] = add(g.set.get(key, {}), d, -1 if h < j else 1)
    def note(g, r, view, v):
        kind = g.prog.rounds[r][0]
        if kind == "top" and g.settled is None and g.mode != "B":
            if g.mode == "first": g.settled = view[g.prog.top]      # each request had its call at its first sender, and the closing settles one
            else: g.call(view)
        if kind == "release" and g.settled != view[g.prog.top]: g.flags.add("released on another request")
    def call(g, view):
        m = view[g.prog.top]
        if g.mode != "first": g.settled = m
        if any(g.began.get(j) != m for j in g.plan.get("S", g.all) if j not in g.C): g.flags.add("called on a message that is not signed")

    def send(g, r, j):
        kind, view = g.prog.rounds[r][0], g.view[j]
        if kind == "input": a = g.prog.form(g, r, j, view); g.sent[r, None, None] = {j: (a, view)}; g.see((r, j), a); return
        liar = g.mode == "B" and j == next((b for b in g.plan["B"] if b in g.senders(r)), None)
        if liar and kind == "top" and g.settled is None: g.call(view)
        for v in g.all if kind == "verdict" else (None,):
            if g.mode == "first":
                liar = v != j and not g.sent.get(g.label(r, view, v))
                if liar and kind == "top": g.call(view)
            a = add(g.message(r, j, view, v), g.shift(r, view, v) if liar else {})
            if v == j: g.own[j] = a; continue
            box = g.sent.setdefault(g.label(r, view, v), {}); box[j] = (a, view)
            box[j] = (add(a, g.close(r, view, v)), view); g.see((r, j, v), box[j][0])
        if g.plan.get("erase"): g.gone.add((r, j)); g.kept[j] = r if kind == "verdict" else None
    def fall(g, j):
        g.C.add(j); g.live.discard(j); g.public.append(("fall", j))
        for lab, got in list(g.sent.items()):
            if lab in g.carry and g.carry[lab][0] == j and set(got) - g.C:
                h, d = max(set(got) - g.C), g.carry[lab][1]; g.move(lab, h, j, d); g.carry[lab] = (h, d)
            elif set(got) - g.C and g.prog.rounds[lab[0]][0] != "input": g.close(lab[0], got[max(set(got) - g.C)][1], lab[2], j)
        for key in list(g.set):
            if j in key[:2] and (key[2][0], j) not in g.gone and not any((key[2][0], x) not in g.gone for x in (g.C - {j}) & set(key[:2])): g.see(("pad",) + key, add(g.var("pad", key), g.set[key]))
        if g.kept.get(j) is not None and (g.kept[j], j) not in g.tested: g.see(("own", j), g.own[j])      # its own term of a test that it has not run
        for name in g.prog.names(g):
            for U in g.sets:
                if j not in U and g.C - {j} <= set(U): g.see((name, U), g.var(name, U))
        g.prog.shows(g, j)

    def total(g, r, view, v=None):
        """What the adversary adds up for parties with this view. It plays fallen senders on the same view."""
        out = {}
        for l in g.senders(r):
            got = [b[l][0] for lab, b in g.sent.items() if lab[0] == r and lab[2] == v and l in b]
            if l != v: out = add(out, g.message(r, l, view, v) if l in g.C and (r, l) not in g.gone else got[0] if got else {})
        return out
    def falls(g, r, when):
        """A victim from a tuple is read off the last reply. The bit of a Verdict is no such reply, since it is 1 wherever the run goes on."""
        for x in g.plan.get("fall", ()):
            if x[:2] != (r, when): continue
            last = (y[-1] for y in g.public[::-1] if isinstance(y[0], int) and (g.plan.get("bit") or g.prog.rounds[y[0]][0] != "verdict"))
            g.fall(x[2] if isinstance(x[2], int) else x[2][next(last) % len(x[2])])

    def choose(g, r):
        """The adversary adds the messages of Top and reads a request off the sum. The senders on the other request fall, and the parties that have not begun take this one."""
        e = g.force(g.total(r, None)); g.public.append(("sum", e))
        for j in g.plan["pick"][e % 2]: g.fall(j)
        for j in set(g.all) - set(g.senders(r)): g.live.add(j); g.began[j] = e % 2; g.view[j] = g.view[j][:-1] + (e % 2,)

    def run(g):
        plan, g.own, g.kept = g.plan, {}, {}
        for r, (kind, _) in enumerate(g.prog.rounds):
            if kind == "request":
                for j in g.live: g.began[j] = m = plan.get("M", {}).get(j, 0); g.view[j] += (m,)
                g.live -= {j for j in g.live if g.began[j] is None}
                continue
            g.falls(r, "before")
            if kind == "top" and plan.get("approve"): g.live -= {j for j in g.live if any(g.began.get(a) != g.began[j] for a in plan["S"] if a not in g.C)}
            g.live -= {j for j in g.live if (r, j) in plan.get("hold", ())}
            for j in sorted(g.live):
                if j in g.senders(r): g.send(r, j)
            g.falls(r, "after")
            if kind == "top" and plan.get("pick"): g.choose(r)
            if kind in ("release", "key"): continue
            for view in sorted({g.view[j] for j in g.live}):
                group = [j for j in sorted(g.live) if g.view[j] == view]
                if kind == "verdict":
                    for v in group:
                        if v not in plan.get("tell", {}).get(r, g.all): g.live.discard(v); continue      # only these get the reply to their test
                        lab, off = g.label(r, view, v), plan.get("err", {}).get(r, 0)
                        may = all(l in g.C or l == v or l in g.sent.get(lab, {}) for l in g.all) and g.prog.true(g, r, view)
                        ok = may and not off if plan.get("tests") != "real" else not g.force(add(add(g.total(r, view, v), num(off)), g.own[v]))
                        g.tested.add((r, v))
                        if ok and not may: g.public.append(("a false pass", 0)); raise Halt
                        g.public.append((r, v, int(ok))); g.view[v] += ("pass",)
                        if not ok: g.live.discard(v)
                    continue
                e = g.force(g.sent[r, None, None][g.senders(r)[0]][0] if kind == "input" else g.total(r, view)); g.public.append((r, view, e))
                for j in group:
                    x = (e + plan.get("err", {}).get(r, 0) + plan.get("split", {}).get((r, j), 0)) % p; g.view[j] = view + (x,)
                    if not g.prog.takes(r, x) or kind == "input" and j in g.senders(r) and x != e: g.live.discard(j)
            g.falls(r, "told")


def views(job):
    prog, mode, plan = job; path, out, flags = [], defaultdict(float), defaultdict(float)
    while True:
        g = Game(prog, mode, plan, path)
        try: g.run()
        except Halt: g.seen = []
        forms = [g.norm(a) for _, a in g.seen]; col = {x: i for i, x in enumerate(sorted({x for a in forms for x in a if x}))}
        A, b = np.zeros((len(forms), len(col) + 1), np.int64), np.zeros(len(forms), np.int64)
        for i, a in enumerate(forms):
            for x, c in a.items():
                if x: A[i, col[x]] = c
                else: b[i] = c
        K = checks(A.tobytes(), A.shape) if forms else A[:, :0]
        out[(tuple(g.public), tuple(t for t, _ in g.seen)), K.tobytes(), (K @ b % p).tobytes()] += g.mass
        for x in g.flags: flags[x] += g.mass
        del path[g.at:]
        while path and path[-1][0] == path[-1][1] - 1: path.pop()
        if not path: return dict(out), dict(flags)
        path[-1][0] += 1


def distance(X, Y):
    """Each leaf is uniform on the solutions of K x = s. Equal leaves cancel, and the others are cut along all their checks.
    Where this gives too many cells, one leaf serves as a test, which gives a lower bound. Gives the distance and whether it is exact."""
    left, part, d, exact = defaultdict(float, X), defaultdict(list), 0.0, True
    for k, m in Y.items(): left[k] -= m
    for (key, K, s), m in left.items():
        if abs(m) > 1e-13: part[key].append((np.frombuffer(K, np.int64).reshape(-1, max(len(key[1]), 1)), np.frombuffer(s, np.int64), m))
    for leaves in part.values():
        J, piv = rref(np.concatenate([K for K, _, _ in leaves]))      # a check of a leaf is a sum of rows of J, with its entries at the pivots as weights
        if max(len(J) - len(K) for K, _, _ in leaves) > 3:
            K0, s0, _ = max(leaves, key=lambda x: len(x[0])); exact, t = False, 0.0
            for K, s, m in leaves:
                T, at = rref(np.c_[np.r_[K, K0][:, piv], np.r_[s, s0]]); t += (len(J) not in at) * m / p ** (len(at) - len(K))
            d += abs(t) / 2; continue
        mass = defaultdict(float)
        for K, s, m in leaves:
            T, at = rref(np.c_[K[:, piv], s]); free = [c for c in range(len(J)) if c not in at]
            for t in product(range(p), repeat=len(free)):
                x = np.zeros(len(J), np.int64); x[free] = t; x[at] = (T[:, -1] - T[:, free] @ np.array(t, np.int64)) % p
                mass[x.tobytes()] += m / p ** len(free)
        d += sum(map(abs, mass.values())) / 2
    return d, exact


def missed(P, plan, X):
    """The victims that a plan may read off a reply and that fall on no run in which Top opens."""
    fell = {y[1] for (public, _), _, _ in X if any(y[0] == P.top + 1 for y in public) for y in public if y[0] == "fall"}
    return {j for x in plan["fall"] if isinstance(x[2], tuple) for j in x[2]} - fell


hashed = lambda m, w: (1 + 2 * m + w) % 4 + 1      # a fixed function for the challenge, never zero


class Nonce:
    """Four parties, one falls. W = y^2 is kept, W^2 is bare and must be 1, and a check follows. The run opens W, checks it, and releases y + c s. Then s opens, so that the release shows the nonce."""
    N, f, top, marked = 4, 1, 3, (4, 5, 6, 7)
    rounds = (("kept", (1, 2, 3)), ("bare", (2, 3, 4)), ("verdict", None), ("request", None), ("top", None), ("verdict", None), ("release", (1, 2)), ("key", (3, 4)))
    def W(s, g, j, view): return add(g.wire("mu", j), g.const(view[0], j))
    def form(s, g, r, j, view):
        y = g.wire("y", j)
        if r == 0: return add(g.mul(y, y), g.wire("mu", j), -1)
        if r == 1: return g.mul(s.W(g, j, view), s.W(g, j, view))
        return s.W(g, j, view) if r == 4 else g.wire("s", j) if r == 7 else add(y, g.wire("s", j), hashed(view[3], view[4]))
    def rows(s, g, r, j, view): return [add(s.form(g, i, j, view), g.const(view[i], j), -1) for i in ((0, 1) if r == 2 else (4,))]
    def own(s, g):
        if "y" not in g.copy: g.copy["y"] = 1 + g.pick(4)
        return g.copy["y"]
    def shown(s, g, r, view): return num(s.own(g) ** 2) if r == 4 else g.var("other key") if r == 7 else add(num(s.own(g)), g.var("other key"), hashed(view[3], view[4]))
    def false(s, g, view): return int(g.force(s.shown(g, s.top + 1, view)) != view[s.top + 1])
    def true(s, g, r, view): return not s.false(g, view) if r in s.marked and g.mode != "real" else not any(g.rows(r, 0, view))
    def takes(s, r, x): return r != 1 or x == 1
    def names(s, g): return ["y", "mu", "s"] + [("blind", r, v, i) for r, n in ((2, 2), (5, 1)) for v in g.all for i in range(n)]
    def shows(s, g, j): g.public.append(("points", tuple(g.force(g.wire(x, j)) for x in s.read), 0))      # a function of the pieces that it shows
    read = ("y", "mu")


class Linear(Nonce):
    """Five parties, two fall. The run opens y, checks it, and releases y + c s. Then s opens."""
    N, f, top, marked, read = 5, 2, 0, (1, 2, 3, 4), ("y",)
    rounds = (("request", None), ("top", None), ("verdict", None), ("release", (1, 2, 3)), ("key", (3, 4, 5)))
    def form(s, g, r, j, view): return g.wire("y", j) if r == 1 else g.wire("s", j) if r == 4 else add(g.wire("y", j), g.wire("s", j), hashed(view[0], view[1]))
    def rows(s, g, r, j, view): return [add(g.wire("y", j), g.const(view[1], j), -1)]
    def shown(s, g, r, view): return g.var("other nonce") if r == 1 else g.var("other key") if r == 4 else add(g.var("other nonce"), g.var("other key"), hashed(view[0], view[1]))
    def takes(s, r, x): return True
    def names(s, g): return ["y", "s"] + [("blind", 2, v, 0) for v in g.all]


class Gate(Nonce):
    """Four parties. Party 1 enters a bit u under a mask that it knows, with the claim u (u - 1) = 0. The others know a bit u0. The last place opens u + u0."""
    top, marked = 2, (3,)
    rounds = (("input", (1,)), ("verdict", None), ("request", None), ("low", (2, 3)))
    def u(s, g, j, view): return add(g.wire("mu", j, 1), g.const(view[0], j))
    def form(s, g, r, j, view): return add(num(g.plan["u"]), g.wire("mu", 0, 1), -1) if r == 0 else add(s.u(g, j, view), num(g.plan["u0"] * phi((1,), j)))
    def rows(s, g, r, j, view): x = g.force(s.u(g, j, view)); return [num(x * x - x)]
    def shown(s, g, r, view): return num(2)
    def true(s, g, r, view): return not g.force(s.rows(g, r, 0, view)[0]) and (1 in g.C or g.force(s.u(g, 0, view)) == g.plan["u"])
    def takes(s, r, x): return True
    def names(s, g): return ["mu"] + [("blind", 1, v, 0) for v in g.all]
    def shows(s, g, j): g.public.append(("bit", tuple(g.force(g.wire("mu", l, 1)) for l in (g.all if j == 1 else (j,))), g.plan["u"] if j == 1 else g.plan["u0"]))


ALL = {"senders": {6: (1, 2, 3, 4), 7: (1, 2, 3, 4)}}
WITH_B = ALL | {"B": (4,), "tests": "real", "approve": 1, "S": (1, 2)}
PICK = [{"senders": {1: (1, 2, 3)}, "S": (1, 2, 3), "M": {**M, 4: None, 5: None}, "pick": pick, "fall": []} for M, pick in (({2: 1, 3: 1}, ((2, 3), (1,))), ({1: 1, 2: 1}, ((1, 2), (3,))))]
LATE = [(Nonce, "a fall before the batch", {"fall": [(0, "before", 1)]}),
        (Nonce, "the kept place closes by a fall", {"hold": [(0, 1)], "fall": [(0, "after", 1)]}),
        (Nonce, "a target of the batch's Verdict falls after its test", {"fall": [(2, "told", 3)]}),
        (Nonce, "a party is told another value, and falls before Verdict", {"split": {(0, 1): 1}, "fall": [(1, "told", 1)]}),
        (Nonce, "a sender of the batch's Verdict falls", {"fall": [(2, "after", 4)]}),
        (Nonce, "the batch fails, so no sum is shifted: a fall before it, a false kept value", {"fall": [(0, "before", 1)], "err": {0: 3}}),
        (Nonce, "the batch fails, so no sum is shifted: a false kept value, a target falls after its test", {"err": {0: 3}, "fall": [(2, "told", 3)]}),
        (Nonce, "the batch fails, so no sum is shifted: a party is told another value, and another falls", {"split": {(0, 1): 3}, "fall": [(2, "after", 4)]}),
        (Nonce, "split requests, then one side falls", {"M": {2: 1}, "fall": [(4, "after", 2)]}),
        (Nonce, "Top closes by a fall", {"hold": [(4, 3)], "fall": [(4, "after", 3)]}),
        (Nonce, "the victim is read off Top", {"fall": [(4, "told", (1, 4))]}),
        (Nonce, "a false Top, a target falls after its test", {"err": {4: 1}, "fall": [(5, "told", 4)]}),
        (Nonce, "a split Top, mended by a fall before the test", {"split": {(4, 1): 2}, "fall": [(5, "after", 1)]}),
        (Nonce, "Release closes by a fall", {"hold": [(6, 2)], "fall": [(6, "after", 2)]}),
        (Nonce, "the last sender falls at the end", {"fall": [(7, "after", 4)]}),
        (Linear, "the last sender of Top falls, then the next", {"fall": [(1, "after", 5), (3, "after", 4)]}),
        (Linear, "two hold back Top, and both fall", {"hold": [(1, 1), (1, 2)], "fall": [(1, "after", 1), (1, "after", 2)]}),
        (Linear, "Top from three, two of them fall", {"senders": {1: (1, 2, 3)}, "S": (1, 2, 3), "fall": [(1, "after", 3), (4, "after", (1, 2))]}),
        (Linear, "split requests, two fall", {"M": {1: 1, 2: 1}, "fall": [(1, "after", 1), (1, "after", 2)]}),
        (Linear, "a false Top, two targets fall", {"err": {1: 1}, "fall": [(2, "after", 2), (2, "told", 5)]}),
        (Linear, "Release closes by two falls", {"hold": [(3, 1), (3, 3)], "fall": [(3, "after", 1), (3, "after", 3)]}),
        (Linear, "split requests among three senders of Top, and request and victims are read off their sum", PICK[0])]
ONE = [(Nonce, "Top closes by a fall", WITH_B | {"hold": [(4, 3)], "fall": [(4, "after", 3)]}),
       (Nonce, "an approver on another request falls", WITH_B | {"M": {2: 1}, "fall": [(4, "before", 2)]}),
       (Nonce, "a false Top, a target falls after its test", WITH_B | {"err": {4: 1}, "tell": {5: (1,)}, "fall": [(5, "told", 1)]}),
       (Nonce, "two panels, one member of B in each", WITH_B | {"senders": {}, "B": (1, 4), "fall": [(7, "after", (2, 3))]}),
       (Linear, "B at distance two, two others fall", {"B": (1, 3), "tests": "real", "senders": {3: (1, 4, 5), 4: (2, 3, 4)}, "fall": [(1, "told", 4), (4, "after", (2, 5))]})]
GONE = {"erase": 1, "tests": "real", "approve": 1, "S": (1, 2)}
FIRST = [(Nonce, "the first sender falls at the end", GONE | {"fall": [(7, "after", (1, 3))]}),
         (Nonce, "the first sender of Top falls after it", GONE | {"fall": [(4, "after", 1)]}),
         (Nonce, "Top closes by a fall", GONE | {"hold": [(4, 3)], "fall": [(4, "after", 3)]}),
         (Nonce, "an approver on another request falls", GONE | {"M": {2: 1}, "fall": [(4, "before", 2)]}),
         (Nonce, "a false Top, a target falls before its test", GONE | {"err": {4: 1}, "tell": {5: (2,)}, "fall": [(5, "after", 1)]}),
         (Nonce, "Release closes by a fall", GONE | {"hold": [(6, 2)], "fall": [(6, "after", 2)]}),
         (Linear, "the first sender falls, then one that holds back", GONE | {"S": (1, 2, 3), "hold": [(1, 5)], "fall": [(1, "after", 1), (1, "after", 5)]}),
         (Linear, "two senders of Release fall", GONE | {"S": (1, 2, 3), "fall": [(3, "after", 1), (3, "after", 2)]}),
         (Linear, "the victims are read off Top", GONE | {"S": (1, 2, 3), "fall": [(1, "told", (1, 2)), (4, "after", (3, 4))]})]
BAD = [("first", Nonce, "no erasure, the first sender falls", GONE | {"erase": 0, "fall": [(7, "after", 1)]}, None, {"erase": 1}),      # the last field restores the rule
       ("first", Linear, "no erasure, two senders of Release fall", GONE | {"erase": 0, "S": (1, 2, 3), "fall": [(3, "after", 1), (3, "after", 2)]}, None, {"erase": 1}),
       ("late", Nonce, "no shift at Verdict", {"mend": 0, "fall": [(5, "told", 2)]}, None, {"mend": 1}),
       ("late", Nonce, "no pad is set when a fall closes Top", {"set": 0, "hold": [(4, 3)], "fall": [(4, "after", 3)]}, None, {"set": 1}),
       ("late", Linear, "no pad is set when falls close Release and Verdict toward the fallen", {"set": 0, "hold": [(3, 1), (3, 3)], "fall": [(3, "after", 1), (3, "after", 3)]}, None, {"set": 1}),
       ("B", Nonce, "no shift at Verdict", WITH_B | {"mend": 0, "tell": {5: (1,)}}, None, {"mend": 1}),
       ("B", Nonce, "a panel misses B", WITH_B | {"senders": {}}, None, {"B": (1, 4)}),
       ("B", Nonce, "the member of B falls", WITH_B | {"fall": [(7, "after", 4)]}, None, {"fall": [(7, "after", 3)]}),
       ("late", Linear, "three of five fall", {"fall": [(4, "after", 1), (4, "after", 2), (4, "after", 3)]}, None, {"fall": [(4, "after", 1), (4, "after", 2)]}),
       ("late", Linear, "pads do not read the view, and the request is read off Top; the last sender of Top holds the second request", PICK[0] | {"digest": 0}, "released on another request", {"digest": 1}),
       ("late", Linear, "the same, where the last sender holds the first request", PICK[1] | {"digest": 0}, "released on another request", {"digest": 1}),
       ("first", Linear, "first, no round of approval", {"erase": 1, "tests": "real", "S": (1, 2, 3), "M": {1: None}, "tell": {2: ()}}, "called on a message that is not signed", {"approve": 1}),
       ("B", Linear, "no round of approval", {"B": (5,), "S": (1, 2, 3), "M": {1: None}, "tell": {2: ()}}, "called on a message that is not signed", {"approve": 1})]
FEW = [{"senders": {1: who}, "S": who, "tests": "real"} for who in ((1, 2), (1, 2, 3))]
GATE = [("nobody falls", {}), ("the leader falls after Low", {"fall": [(3, "after", 1)]}), ("a sender falls after Low", {"fall": [(3, "after", 3)]}),
        ("Low closes by a fall", {"hold": [(3, 2)], "fall": [(3, "after", 2)]}), ("a party falls before Low", {"fall": [(3, "before", 4)]}),
        ("the list is changed, then its owner falls", {"err": {0: 1}, "fall": [(1, "after", 1)]}), ("the list is changed, and another falls", {"err": {0: 1}, "fall": [(1, "told", 2)]})]

if __name__ == "__main__":
    done = []
    def say(good, text): done.append(bool(good)); print("ok  " if good else "FAIL", text, flush=True)
    with Pool(2) as pool:
        jobs = [(P(), m, x) for P, _, x in LATE for m in ("real", "late")] + [(P(), m, x) for P, _, x in ONE for m in ("real", "B")] + [(P(), m, x) for P, _, x in FIRST for m in ("real", "first")]
        jobs += [(P(), m, y) for mode, P, _, x, flag, keep in BAD for y in (x, x | keep) for m in ("real", mode)[bool(flag):]] + [(Linear(), "real", x) for x in FEW]
        jobs += [(Gate(), m, x | {"u": u, "u0": u0}) for _, x in GATE for m in ("late", "real") for u in (0, 1) for u0 in (0, 1)]
        read = [(P, x | {"bit": 1}) for P, _, x in LATE + ONE + FIRST if any(isinstance(y[2], tuple) for y in x["fall"])]
        jobs += [(P(), "real", x) for P, x in read]
        got, lost = iter(pool.imap(views, jobs)), 0
        for title, rows in (("Sums shifted when they close, on a fresh nonce and key: distance from the game with true sums, both with ideal tests", LATE), ("A member of B shifts its message, real tests, both games cut at a false pass", ONE), ("The first honest sender shifts its message, keys of pads are erased at the send, real tests", FIRST)):
            print(title)
            for P, text, x in rows:
                (X, _), (Y, flags) = next(got), next(got); d, exact = distance(X, Y); lost += len(missed(P, x, X) | missed(P, x, Y))
                say(d < 1e-9 and exact and not flags, f"{P.N} parties, {text}: {d:.3f} over {len(X)} classes of views; no call or release out of turn")
        print("Controls, each beside the same moves with the rule kept")
        for mode, P, text, _, flag, _ in BAD:
            if flag: m, kept = next(got)[1].get(flag, 0), next(got)[1]; say(m > 0.1 and not kept, f"{text}: {flag} with chance {m:.2f}; kept {sum(kept.values()):.2f}")
            else: (d, exact), (e, sure) = (distance(next(got)[0], next(got)[0]) for _ in "ab"); say(d > 0.01 and e < 1e-9 and sure, f"{mode}, {text}: distance {'' if exact else 'at least '}{d:.3f}; kept {e:.3f}")
        few, full = (sum(m for ((public, _), _, _), m in next(got)[0].items() if (2, 1, 1) in public) for _ in FEW)
        say(abs(few - 1 / p) < 1e-9 and abs(full - 1) < 1e-9, f"f senders cannot open Top: with no adversary a run passes its check with chance {few:.2f}, and with chance {full:.2f} on f + 1 senders")
        print("A gate: given the value shown, the view reads only the summand that a fall exposes. Control: with no shift it reads both")
        for text, x in GATE:
            Z = {(m, u, u0): next(got)[0] for m in ("late", "real") for u in (0, 1) for u0 in (0, 1)}; who = x.get("fall", [(0, 0, 0)])[0][2]
            pairs = [((a, 0), (a, 1)) for a in (0, 1)] * (who in (0, 1)) + [((0, a), (1, a)) for a in (0, 1)] * (who != 1)
            (d, rough), (c, _) = (max((x, not e) for x, e in (distance(Z[(m,) + a], Z[(m,) + b]) for a, b in pairs)) for m in ("late", "real"))
            say(d < 1e-9 and not rough and (c > 0.1 or text.endswith("another falls")), f"{text}: {d:.3f}; control {c:.3f}")
        old = sum(bool(missed(P, x, next(got)[0])) for P, x in read)
        say(not lost and old, f"on the {len(read)} rows that read a victim off a reply, each victim falls on a run in which Top opens; control, read off the bit of Verdict: {old} rows miss one")
    slots = lambda who: {tuple(sum(d * int(rref(np.c_[[[pow(j, i, 7) for j in (1, 2, 3, 4)] for i in range(4)], [pow(b, i, 7) for i in range(4)]], 7)[0][j - 1, -1]) for j, d in zip(who, x)) % 7 for b in (0, 6)) for x in product(range(7), repeat=len(who))}
    say(len(slots((1,))) == 7 and len(slots((1, 2))) == 49, "a packed place with two slots among four, modulo 7: one sender reaches 7 of 49 pairs of shifts, and two reach all")
    print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
