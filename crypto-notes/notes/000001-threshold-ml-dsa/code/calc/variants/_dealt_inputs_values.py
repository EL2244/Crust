"""Values, the adversary's view and the wedge dealing for seed_dealt_inputs.py.

A value has a number modulo PRIME and a form of degree two at most in the values of streams. Each value that a party sends gives the adversary one equation.
World.reads() puts in all that known keys give, solves the linear equations, puts them into the others, and goes on until nothing new follows.
"""
from functools import lru_cache
from itertools import combinations

from _inputs_kit import PRIME as P, Net, flow, plain


class V:
    """A number with its form, a map from sorted tuples of variables to factors."""

    __slots__ = ("n", "c")

    def __init__(a, n=0, c=None): a.n, a.c = int(n) % P, ({(): int(n) % P} if c is None else c)
    def __add__(a, b):
        b = b if isinstance(b, V) else V(b)
        c = dict(a.c)
        for k, v in b.c.items():
            c[k] = (c.get(k, 0) + v) % P
        return V(a.n + b.n, c)
    def __mul__(a, b):
        if not isinstance(b, V):
            return V(a.n * b, {k: v * b % P for k, v in a.c.items()})
        c = {}
        for k, v in a.c.items():
            for l, w in b.c.items():
                if v and w:
                    m = tuple(sorted(k + l))
                    c[m] = (c.get(m, 0) + v * w) % P
        return V(a.n * b.n, c)
    def __neg__(a): return a * -1
    def __sub__(a, b): return a + -b
    def __rsub__(a, b): return -a + b
    __radd__, __rmul__ = __add__, __mul__


@lru_cache(None)
def weight(x, node, nodes):
    top = low = 1
    for m in nodes:
        if m != node:
            top, low = top * (x - m) % P, low * (node - m) % P
    return top * pow(low, -1, P) % P


def at(x, pts):
    """The value at x of the polynomial through pts, a map from numbers of parties to points."""
    nodes = tuple(j + 1 for j in pts)
    return sum(v * weight(x, j + 1, nodes) for j, v in pts.items())


def fits(pts, deg):
    who = list(pts)
    base = {j: pts[j] for j in who[:deg + 1]}
    return all((at(j + 1, base) - pts[j]) % P == 0 for j in who[deg + 1:])


def coins(n, *label):
    raw = flow(8 * n, "coins", label)
    return [int.from_bytes(raw[8 * i:8 * i + 8], "little") % P for i in range(n)]


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.ids, n.num, n.eqs, n.forms_on = {}, [], [], True

    def value(n, key, *label):
        """The residue that a key gives under a label. It is hidden while the key is."""
        k = key, repr(plain(label))
        x = int.from_bytes(flow(8, "value", *k), "little") % P
        if not n.forms_on:
            return V(x)
        if k not in n.ids:
            n.ids[k] = len(n.num)
            n.num.append((key, x))
        return V(x, {(n.ids[k],): 1})

    def out(n, x):
        """A message leaves: the adversary gets its numbers and byte strings."""
        if isinstance(x, V):
            n.eqs.append(x)
            return x.n
        if isinstance(x, dict):
            return {k: n.out(v) for k, v in x.items()}
        if isinstance(x, (list, tuple)):
            return type(x)(n.out(v) for v in x)
        if isinstance(x, bytes):
            n.known.add(x)
        return x

    def cover(n, pad, secret):
        """A string under a pad: each of the two gives the other."""
        n.rule((pad,), secret)
        n.rule((secret,), pad)
        return bytes(a ^ b for a, b in zip(pad, secret))

    def link(n, sk, pk, *label):
        """An ideal agreement on a key between the owner of sk and the owner of pk."""
        ends = sorted((sk, n.sks[pk]))
        k = flow(32, "link", ends, label)
        for e in ends:
            n.rule((e,), k)
        return k

    def reads(n, *goals):
        """The number of independent sums on the goals that the view fixes. Each sum that is counted has the value that the parties hold."""
        known = n.close()
        open_ = {i: x for i, (key, x) in enumerate(n.num) if key in known}

        def put(c, sub):
            out = {}
            for k, v in c.items():
                terms = [((), v)]
                for i in k:
                    s = sub.get(i)
                    terms = [(m + l, a * b % P) for m, a in terms for l, b in (s.items() if s is not None else (((i,), 1),))]
                for m, a in terms:
                    m = tuple(sorted(m))
                    out[m] = (out.get(m, 0) + a) % P
            return {k: v for k, v in out.items() if v}

        first = {i: {(): x} for i, x in open_.items()}
        rows = [put((e - e.n).c, first) for e in n.eqs]
        marks = [put((g - g.n).c, first) for g in goals]
        deep = {i for r in rows for k in r if len(k) > 1 for i in k} | {i for g in marks for k in g for i in k}
        sub = {}
        while True:
            flat, rows = [r for r in rows if r and max(map(len, r)) < 2], [r for r in rows if r and max(map(len, r)) > 1]
            new = False
            for r in flat:
                r = put(r, sub)
                free = [k for k in r if k]
                if free:
                    k = min(free, key=lambda k: (k[0] in deep, -k[0]))
                    inv = -pow(r.pop(k), -1, P)
                    one = {k[0]: {m: a * inv % P for m, a in r.items()}}
                    for i in [i for i, s in sub.items() if k in s]:
                        sub[i] = put(sub[i], one)
                    sub.update(one)
                    new = True
            if not new or not rows:
                break
            piv, left = {}, []
            for r in (put(r, sub) for r in rows):
                while r:
                    k = max(r, key=lambda k: (len(k), k[0] not in deep if len(k) == 1 else 0, k))
                    hide = [m for m in r if len(m) == 1 and m[0] not in deep]
                    k = max(hide) if hide else k
                    if not hide and len(k) < 2:
                        left.append(r)
                        break
                    if k not in piv:
                        inv = pow(r[k], -1, P)
                        piv[k] = {m: a * inv % P for m, a in r.items()}
                        break
                    t, p = r[k], piv[k]
                    r = {m: a for m in r.keys() | p.keys() for a in [(r.get(m, 0) - t * p.get(m, 0)) % P] if a}
            rows = list(piv.values()) + left
        piv, found = {}, 0
        for r in (put(g, sub) for g in marks):
            while r and max(r) in piv:
                t, p = r[max(r)], piv[max(r)]
                r = {m: a for m in r.keys() | p.keys() for a in [(r.get(m, 0) - t * p.get(m, 0)) % P] if a}
            if r and max(r):
                inv = pow(r[max(r)], -1, P)
                piv[max(r)] = {m: a * inv % P for m, a in r.items()}
            else:
                assert not r, "the solved sum is not the true one"
                found += 1
        return found


class Wedge:
    """One deal of a dealer to its receivers, where the parties of U subtract and keys lie on sets of a receivers."""

    made = {}

    def __new__(k, *a):
        if a not in k.made:
            k.made[a] = w = object.__new__(k)
            w.start(*a)
        return k.made[a]

    def start(w, receivers, U, a):
        w.rec, w.U, w.a, w.s = receivers, U, a, len(U)
        w.base = tuple(p for p in receivers if p not in U)
        nodes = tuple(b + 1 for b in w.base)
        w.col = {p: [-weight(u + 1, p + 1, nodes) % P for u in U] for p in w.base}
        w.col.update({p: [int(i == k) for i in range(w.s)] for k, p in enumerate(U)})
        w.memo, w.polys, w.sets = {(): {(): 1}}, list(combinations(range(w.s), a - 1)), list(combinations(receivers, a))

    def h(w, B):
        if B not in w.memo:
            w.memo[B] = o = {}
            for J, c in w.h(B[1:]).items():
                for i in set(range(w.s)) - set(J):
                    K = tuple(sorted(J + (i,)))
                    o[K] = (o.get(K, 0) + (-1) ** K.index(i) * w.col[B[0]][i] * c) % P
        return w.memo[B]

    def draft(w, p, J, val): return sum((val(B) * ((-1) ** B.index(p) * w.h(tuple(b for b in B if b != p)).get(J, 0)) for B in w.sets if p in B), V())
    def listed(w, val): return [sum((val(B) * w.h(B).get(K, 0) for B in w.sets), V()) for K in combinations(range(w.s), w.a)]
    def reads(w, p, J): return p in w.U and w.U.index(p) not in J and w.a <= w.s
    def own(w, x, J, val): return at(x, {b: w.draft(b, J, val) for b in w.base})

    def cut(w, p, J, D):
        """The coordinate of the list D that receiver p subtracts."""
        if not w.reads(p, J):
            return 0
        i = w.U.index(p)
        K = tuple(sorted(J + (i,)))
        return (-1) ** K.index(i) * D[list(combinations(range(w.s), w.a)).index(K)] % P
