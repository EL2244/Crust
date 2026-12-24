"""Values, codes, trees and proofs for plain_pads_inputs.py (proofs/enrolled-pads.md, sections 4 and 5).

A value is an array modulo a prime. In small runs a value modulo the first prime also carries, for each entry, a linear form in the values that streams gave, so that the rank of
the view decides whether the key shows. Values modulo a second prime carry no forms, so the rank says nothing on a second field. Hashes read the array only. Weights in an extension of degree sigma are sigma independent weights. A root hashes the list of all leaves.
"""
import functools
import hashlib

import numpy as np

from _inputs_kit import PRIME, Lin, Net, flow

NONE = np.zeros(0, np.int64)


class Val(tuple):
    """(x, ids, co, p): the array x, and for each entry the coefficients co on the variables ids."""

    def __new__(cls, it): return tuple.__new__(cls, it)
    x, ids, co, p = (property(lambda s, i=i: tuple.__getitem__(s, i)) for i in range(4))
    def __getitem__(s, i): return Val((s.x[i], s.ids, s.co[i], s.p))
    def bare(s): return val(s.x, s.p)
    def __neg__(s): return s * -1
    def __sub__(s, b): return s + -b
    def __mul__(s, k):
        k = np.asarray(k, np.int64) % s.p
        return Val((s.x * k % s.p, s.ids, s.co * k[..., None] % s.p, s.p))
    def __add__(s, b):
        if not isinstance(b, Val):
            return Val(((s.x + b) % s.p, s.ids, s.co, s.p))
        if not len(b.ids) or not len(s.ids):
            a, c = (s, b) if len(s.ids) else (b, s)
            return Val(((a.x + c.x) % s.p, a.ids, a.co, s.p))
        ids = np.union1d(s.ids, b.ids)
        co = np.zeros(s.x.shape + (len(ids),), np.int64)
        co[..., np.searchsorted(ids, s.ids)] = s.co
        co[..., np.searchsorted(ids, b.ids)] += b.co
        return Val(((s.x + b.x) % s.p, ids, co % s.p, s.p))
    def __matmul__(s, M): return Val((s.x @ M % s.p, s.ids, np.einsum("abk,bc->ack", s.co, M) % s.p, s.p))
    def left(s, M): return Val((M @ s.x % s.p, s.ids, np.einsum("ca,abk->cbk", M, s.co) % s.p, s.p))
    __radd__, __rmul__ = __add__, __mul__


def val(x, p): return Val((np.asarray(x, np.int64) % p, NONE, np.zeros(np.shape(x) + (0,), np.int64), p))


def glue(parts, axis):
    """Joins values along rows (0) or columns (1)."""
    ids = functools.reduce(np.union1d, [v.ids for v in parts])
    cos = []
    for v in parts:
        co = np.zeros(v.x.shape + (len(ids),), np.int64)
        co[..., np.searchsorted(ids, v.ids)] = v.co
        cos.append(co)
    return Val((np.concatenate([v.x for v in parts], axis), ids, np.concatenate(cos, axis), parts[0].p))


def flat(x):
    if isinstance(x, Val):
        return ("v", x.x.shape, hashlib.sha256(np.ascontiguousarray(x.x).tobytes()).digest())
    if isinstance(x, bytes) and len(x) > 256:
        return ("b", hashlib.sha256(x).digest())
    if isinstance(x, dict):
        return sorted(((k, flat(v)) for k, v in x.items()), key=lambda e: repr(e[0]))
    if isinstance(x, (set, frozenset)):
        return sorted(x)
    return [flat(y) for y in x] if isinstance(x, (list, tuple)) else int(x) if isinstance(x, np.integer) else x


def Hh(*a): return hashlib.shake_256(repr(flat(a)).encode()).digest(32)
def numbers(seed, count, p): return np.frombuffer(hashlib.shake_256(seed).digest(8 * count), np.uint64).__rshift__(np.uint64(8)).astype(np.int64) % p


def uniform(seed, count, p):
    """Values below p by rejection, as the specification reads them."""
    v = np.frombuffer(hashlib.shake_256(seed).digest(4 * (count + count // 8 + 64)), np.uint32).astype(np.int64) >> (32 - p.bit_length())
    return v[v < p][:count]


class World(Net):
    """The net of the kit, with values in place of bare forms. Forms are kept modulo PRIME only."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.memo, n.forms_on = {}, True

    def on(n, rule):
        """A rule that all readers share, or that says how a value is formed."""
        n.met.add(rule)
        return rule not in n.drop

    def draw(n, key, label, shape, p, place=None):
        count = int(np.prod(shape))
        x = uniform(flow(32, "draw", key, label if place is None else place), count, p).reshape(shape)
        if not n.forms_on or p != PRIME:
            return val(x, p)
        ids = np.array([n.var.setdefault((key, repr(label), i), len(n.var) + len(n.keyvars) + 1) for i in range(count)])
        order = np.argsort(ids)
        return Val((x, ids[order], np.eye(count, dtype=np.int64)[:, order].reshape(shape + (count,)), p))

    def key(n, shape, p, x=None):
        """Values of the signing key."""
        x = n.rng.integers(0, p, shape) if x is None else x
        if not n.forms_on or p != PRIME:
            return val(x, p)
        ids = np.array([next(iter(f.c)) for f in n.secret(int(np.prod(shape)))])
        return Val((x % p, ids, np.eye(len(ids), dtype=np.int64).reshape(shape + (len(ids),)), p))

    def show(n, x):
        if isinstance(x, Val):
            for row in x.co.reshape(-1, len(x.ids)) if len(x.ids) else ():
                n.forms.append(Lin({int(x.ids[i]): int(row[i]) for i in np.flatnonzero(row)}))
        elif isinstance(x, dict):
            n.show(list(x.values()))
        elif isinstance(x, (list, tuple, set, frozenset)):
            for y in x:
                n.show(y)
        else:
            super().show(x)
        return x

    def encaps(n, ek, coins):
        ct, ss = super().encaps(ek, coins)
        if ek in n.sks:
            n.rule((n.sks[ek], ct), coins)  # decapsulation gives the coins
        return ct, ss


def inv(a, p):
    a, r, e = np.asarray(a, np.int64) % p, np.ones(np.shape(a), np.int64), p - 2
    while e:
        r, a, e = r * a % p if e & 1 else r, a * a % p, e >> 1
    return r


def prod(a, p):
    r = np.ones(a.shape[1:], np.int64)
    for row in a:
        r = r * row % p
    return r


def lagrange(nodes, pts, p):
    """M with f(pts) = f(nodes) M for polynomials of degree below len(nodes)."""
    nodes, pts = np.array(nodes, np.int64), np.array(pts, np.int64)
    d = (nodes[None, :] - nodes[:, None]) % p
    np.fill_diagonal(d, 1)
    diff = (pts[None, :] - nodes[:, None]) % p
    hit = diff == 0
    safe = np.where(hit, 1, diff)
    M = inv(safe, p) * inv(prod(d, p), p)[:, None] % p * prod(safe, p)[None, :] % p
    M[:, hit.any(0)] = hit[:, hit.any(0)]
    return M


def weights(xs, at, p): return [int(w) for w in lagrange(xs, [at], p)[:, 0]]


def solve(A, b, p):
    """Some x with A x = b modulo p, for a value b with one row for each row of A."""
    A, n = np.array(A, np.int64) % p, len(A)
    T, cols = np.eye(n, dtype=np.int64), []
    for c in range(A.shape[1]):
        r = len(cols)
        piv = [i for i in range(r, n) if A[i, c]]
        if piv:
            A[[r, piv[0]]], T[[r, piv[0]]] = A[[piv[0], r]], T[[piv[0], r]]
            w = int(inv(A[r, c], p))
            A[r], T[r] = A[r] * w % p, T[r] * w % p
            for i in range(n):
                if i != r:
                    w = A[i, c]
                    A[i], T[i] = (A[i] - w * A[r]) % p, (T[i] - w * T[r]) % p
            cols.append(c)
    pick = np.zeros((A.shape[1], n), np.int64)
    pick[cols, range(len(cols))] = 1
    return b.left(pick @ T % p)


class Code:
    """spec = (fields, ell, t, n, kappa), with fields a tuple of (p, m, sigma). The domain is 1 to n, and the nodes of a row follow it."""

    def __init__(C, spec):
        C.spec, (C.fields, C.ell, C.t, C.n, C.kap) = spec, spec
        dom, nodes = np.arange(1, C.n + 1), np.arange(C.n + 1, C.n + C.kap + 1)
        C.enc = [lagrange(nodes, dom, p) for p, _, _ in C.fields]
        C.enc0 = [lagrange(nodes[:C.ell], dom, p) for p, _, _ in C.fields]
        C.head = [lagrange(dom[:C.kap], dom, p) for p, _, _ in C.fields]
        C.zinv = [inv(prod((dom[None, :] - nodes[:C.ell, None]) % p, p), p) for p, _, _ in C.fields]

    def zero(C): return [val(np.zeros((m, C.ell)), p) for p, m, _ in C.fields]


code = functools.lru_cache(None)(Code)
def sizes(spec): return spec[4] == spec[1] + 2 * spec[2] and spec[3] >= spec[4] + 2 * spec[1] and all(p > max(1024, spec[3] + spec[4]) for p, _, _ in spec[0])
def leaf(pre, a, salt, col): return hashlib.shake_256(pre + a.to_bytes(2, "little") + salt + col).digest(32)
def columns(words, n): return np.ascontiguousarray(np.concatenate(words).T).reshape(n, -1)


class Tree:
    """Rows as tables at the nodes, or as words on the domain."""

    def __init__(s, C, label, salts, tables=None, words=None):
        s.C, s.label, s.salts, s.tables, s.words = C, label, salts, tables, words
        cols, pre = columns([w.x for w in words] if words else [v.x @ E % v.p for v, E in zip(tables, C.enc)], C.n), Hh(label)
        s.leaves = b"".join(leaf(pre, a, salts[32 * a:32 * a + 32], cols[a].tobytes()) for a in range(C.n))
        s.root = Hh("top", s.leaves)

    def at(s, f, pts): return s.words[f][:, pts] if s.words else s.tables[f] @ s.C.enc[f][:, pts]
    def pad(s): return [v[:m, :s.C.ell] for v, (_, m, _) in zip(s.tables, s.C.fields)]
    def open(s, J, cols=True): return dict(cols=[s.at(f, J) for f in range(len(s.C.fields))] if cols else None, salts=[s.salts[32 * a:32 * a + 32] for a in J], leaves=s.leaves)


def tree(net, C, secret, label, rows=None, mask=False):
    """A pad tree, a tree on given rows, or a mask tree. Each field reads its own part of the stream."""
    k = (secret, Hh(label, rows, mask), C.spec)
    if k not in net.memo:
        h, tabs = net.F(secret, "stream", Hh(label)), []
        for f, (p, m, sig) in enumerate(C.fields):
            r = sig if mask else len(rows[f].x) if rows else m
            v = net.draw(h, ("table", f), (r, C.kap), p, None if net.on("part of the stream") else ("table", 0))
            tabs.append(glue([rows[f], v[:, C.ell:]], 1) if rows else v)
        net.memo[k] = Tree(C, label, flow(32 * C.n, "salts", h), tabs)
    return net.memo[k]


def opens(C, label, root, J, cols, o):
    raw, pre = columns([c.x for c in cols], len(J)), Hh(label)
    return len(o["leaves"]) == 32 * C.n and Hh("top", o["leaves"]) == root and all(leaf(pre, a, o["salts"][i], raw[i].tobytes()) == o["leaves"][32 * a:32 * a + 32] for i, a in enumerate(J))


def chi(C, w, f, what, rows):
    p, _, sig = C.fields[f]
    return numbers(Hh("weight", w, f, what), sig * rows, p).reshape(sig, rows)


def combine(net, C, w, f, words, rels, pts):
    """The sum of chi W and psi Phi / Z at the points. A relation is (terms, constant), and a term is (matrix on rows, name of a tree)."""
    p, m, sig = C.fields[f]
    acc = val(np.zeros((sig, len(pts))), p)
    for name in sorted(words):
        X = chi(C, w, f, ("tree", name), len(words[name].x))
        acc = acc + words[name].left(X)
    for key in sorted(rels):
        terms, const = rels[key]
        phi = const @ C.enc0[f][:, pts]
        for G, name in terms:
            phi = phi + words[name].left(G)
        acc = acc + (phi * C.zinv[f][pts]).left(chi(C, w, f, ("rel", key), len(phi.x)))
    return acc


def draw_J(C, *seed):
    J = []
    for a in numbers(Hh("columns", *seed), 40 * C.t, C.n):
        if int(a) not in J:
            J.append(int(a))
    return sorted(J[:C.t])


def poly_U(net, C, w, trees, rels, mask, pts=None):
    pts = list(range(C.kap)) if pts is None else pts
    return [mask.at(f, pts) + combine(net, C, w, f, {k: t.at(f, pts) for k, t in trees.items()}, rels[f], pts) for f in range(len(C.fields))]


def check_proof(net, C, w, J, roots, rels, mlabel, mroot, U, opened, mopen):
    """roots maps a name to (label, root, rows of each field), or to None if no root stands. The tests on U and on the columns."""
    if set(opened) != set(roots) or len(U) != len(C.fields):
        return False
    for f, (p, m, sig) in enumerate(C.fields):
        if U[f].x.shape != (sig, C.kap) and (net.on("degree of U") or U[f].x.shape != (sig, C.n)):
            return False
    for name, r in roots.items():
        cols = opened[name]["cols"]
        if any(c.x.shape != (r[2][f] if r else C.fields[f][1], len(J)) for f, c in enumerate(cols)):
            return False
        if r and net.on("columns under roots") and not opens(C, r[0], r[1], J, cols, opened[name]):
            return False
    M = []
    for f in range(len(C.fields)):
        at = U[f].bare() @ C.head[f][:, J] if U[f].x.shape[1] == C.kap else U[f].bare()[:, J]
        rel = {k: (terms, const.bare()) for k, (terms, const) in rels[f].items()}
        M.append(at - combine(net, C, w, f, {k: o["cols"][f].bare() for k, o in opened.items()}, rel, J))
    if mopen["cols"] and not net.on("mask formed in each field"):
        M[1:] = mopen["cols"][1:]
    return not net.on("mask under its root") or opens(C, mlabel, mroot, J, M, mopen)
