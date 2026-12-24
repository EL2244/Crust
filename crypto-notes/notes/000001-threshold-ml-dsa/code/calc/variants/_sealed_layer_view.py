"""The view and small tools of sealed_layer_inputs.py. Values are linear forms over a small field. An image travels under the word "img" and shows nothing of its value."""
import copy
import itertools

from _inputs_kit import *

NEW, ZEROS = 100, bytes(48)      # a new party of a resharing has the number NEW + its index
point = lambda j: j % NEW
tr = lambda pk: H("tr", pk)
chal = lambda mu, W: int.from_bytes(H("challenge", mu, W)[:4], "little") % (PRIME - 1) + 1
xors = lambda xs: functools.reduce(xor, xs, ZEROS)


def weight(xs, i, x=0):
    w = 1
    for j in set(xs) - {i}:
        w = w * (x - j) * pow(i - j, -1, PRIME) % PRIME
    return w


def through(pts, x): return sum(v * weight(pts, i, x) for i, v in pts.items())


def fit(pts, deg):
    """The value at 0, or None if the points do not lie on one polynomial of this degree."""
    first = dict(list(pts.items())[:deg + 1])
    return through(first, 0) if len(pts) > deg and all(through(first, j) == v for j, v in pts.items()) else None


def followers(i, D, G, deg):
    order, at = (D, D.index(i) + 1) if i in G else (G, D.index(i) + 1)
    return [order[(at + k) % len(order)] for k in range(deg + 1)]


class View(Net):
    """True time, the log that the judges read, and seals."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.now, n.ids, n.under, n.pks = 0, itertools.count(1), {}, {}
        n.steps, n.tasks, n.stored, n.began, n.words, n.reports, n.starts = [], {}, {}, [], [], [], []

    def see(n, m):
        if isinstance(m, dict):
            for k, v in m.items():
                if k != "img":
                    n.see(v)
        else:
            n.show(m)
        return m

    def read(n, x):
        """A store or a memory that the adversary reads. The field pk stands for the public key, which is an image."""
        if isinstance(x, dict):
            [n.read(v) for k, v in x.items() if k != "pk"]
        elif isinstance(x, (list, tuple)):
            [n.read(v) for v in x]
        else:
            n.show(x)

    def mix(n, parents, *label, size=64):
        out = flow(size, "mix", parents, label)
        n.rule(parents, out)
        return out

    def total(n, tags):
        out = xors(tags)
        n.rule(tags, out)
        return out

    def encaps(n, ek, coins):
        ct, ss = super().encaps(ek, coins)
        if ek in n.sks:
            n.rule((n.sks[ek], ct), coins)
        return ct, ss

    def seal(n, K, x, *at, sign=1):
        """Adds a stream, or takes it off. Two strings at one place of one stream show their XOR, so each then gives the other."""
        if isinstance(x, dict):
            return {k: v if k == "img" else n.seal(K, v, *at, k, sign=sign) for k, v in x.items()}
        if isinstance(x, bytes):
            if sign == 1 and x != ZEROS:
                n.rule((K,), x)
                for y in n.under.setdefault((K, at), []):
                    n.rule((x,), y), n.rule((y,), x)
                n.under[K, at].append(x)
            return xor(x, flow(len(x), "stream", K, at))
        return x + sign * n.stream(K, 1, at)[0]

    def spans(n, form):
        """True if the view fixes this form."""
        known = n.close()
        live, pivots = {v for (k, _, _), v in n.var.items() if k not in known}, {}

        def cut(f):
            r = {k: v for k, v in f.c.items() if k in live}
            while r and (lead := max(r)) in pivots:
                t, p = r[lead], pivots[lead]
                r = {k: v for k in r.keys() | p.keys() for v in [(r.get(k, 0) - t * p.get(k, 0)) % PRIME] if v}
            return r
        for f in n.forms:
            if r := cut(f):
                inv = pow(r[max(r)], -1, PRIME)
                pivots[max(r)] = {k: v * inv % PRIME for k, v in r.items()}
        return not cut(form)
