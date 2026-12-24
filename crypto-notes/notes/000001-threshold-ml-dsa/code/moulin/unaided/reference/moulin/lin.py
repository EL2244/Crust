"""Formulas of section 5.1: a value of a program is a constant plus variables times public factors.
An Expr holds a vector of formulas as a node of a linear DAG over the variables, and a constant vector.
Each party evaluates the DAG on its shares; the final check runs the adjoint to weigh the variables."""
import numpy as np
from .field import P, mul, NTT_P, INTT_P

import itertools
_ids = itertools.count()


class Node:
    __slots__ = ("id", "n", "parents", "fwd", "adj")

    def __init__(self, n, parents, fwd, adj):
        self.id, self.n, self.parents, self.fwd, self.adj = next(_ids), n, parents, fwd, adj


def modp(x):
    return np.asarray(x, dtype=np.int64) % P


class Expr:
    """node (or None for a public value) and const, a vector of length n modulo P."""

    def __init__(self, node, const):
        self.node, self.const = node, modp(const)

    @property
    def n(self):
        return len(self.const)

    @staticmethod
    def var(ids):
        ids = np.asarray(ids, dtype=np.int64).ravel()
        nd = Node(len(ids), [], None, None)
        nd.fwd = ("var", ids)
        return Expr(nd, np.zeros(len(ids), dtype=np.int64))

    @staticmethod
    def public(c):
        return Expr(None, c)

    def scale(self, f):
        f = np.broadcast_to(modp(f), (self.n,)).copy()
        if self.node is None:
            return Expr(None, mul(self.const, f))
        nd = Node(self.n, [self.node], ("scale", f), None)
        return Expr(nd, mul(self.const, f))

    def __add__(self, o):
        if not isinstance(o, Expr):
            return Expr(self.node, self.const + np.broadcast_to(modp(o), (self.n,)))
        assert o.n == self.n, (o.n, self.n)
        nodes = [x for x in (self.node, o.node) if x is not None]
        if not nodes:
            return Expr(None, self.const + o.const)
        if len(nodes) == 1:
            return Expr(nodes[0], self.const + o.const)
        nd = Node(self.n, nodes, ("add",), None)
        return Expr(nd, self.const + o.const)

    __radd__ = __add__

    def __neg__(self):
        return self.scale(P - 1)

    def __sub__(self, o):
        return self + (-o if isinstance(o, Expr) else (-np.asarray(o)) % P)

    def take(self, idx):
        idx = np.asarray(idx, dtype=np.int64).ravel()
        if self.node is None:
            return Expr(None, self.const[idx])
        nd = Node(len(idx), [self.node], ("take", idx), None)
        return Expr(nd, self.const[idx])

    def __getitem__(self, k):
        return self.take(np.arange(self.n)[k])

    def linear(self, f, ft, n_out):
        """A public linear map f from n values to n_out values, with adjoint ft on arrays (lanes, n_out) -> (lanes, n)."""
        c = modp(f(self.const))
        if self.node is None:
            return Expr(None, c)
        nd = Node(n_out, [self.node], ("lin", f, ft), None)
        return Expr(nd, c)


def concat(exprs):
    exprs = [e for e in exprs if e.n]
    const = np.concatenate([e.const for e in exprs]) if exprs else np.zeros(0, dtype=np.int64)
    if all(e.node is None for e in exprs):
        return Expr(None, const)
    nodes, offs, at = [], [], 0
    for e in exprs:
        nd = e.node if e.node is not None else None
        nodes.append(nd)
        offs.append((at, at + e.n))
        at += e.n
    real = [nd for nd in nodes if nd is not None]
    nd = Node(at, real, ("cat", [(nd, a, b) for nd, (a, b) in zip(nodes, offs)]), None)
    return Expr(nd, const)


def ssum(exprs):
    out = exprs[0]
    for e in exprs[1:]:
        out = out + e
    return out


# ---- transforms along blocks of 256: the slots NTT_P and its inverse, with their adjoints

def ntt_blocks(e):
    """NTT_P on each consecutive block of 256 values."""
    f = lambda x: NTT_P(np.asarray(x).reshape(x.shape[:-1] + (-1, 256)) % P).reshape(x.shape)
    ft = lambda g: ntt_adj(g)
    return e.linear(f, ft, e.n)


def ntt_adj(g):
    """V^T w = 256 INTT(w reversed) on each block."""
    b = np.asarray(g).reshape(g.shape[:-1] + (-1, 256))
    return mul(INTT_P(b[..., ::-1] % P), 256).reshape(g.shape)


def intt_blocks(e):
    f = lambda x: INTT_P(np.asarray(x).reshape(x.shape[:-1] + (-1, 256)) % P).reshape(x.shape)
    ft = lambda g: intt_adj(g)
    return e.linear(f, ft, e.n)


def intt_adj(g):
    """(V^-1)^T y = (V^T)^-1 y = NTT(y / 256) reversed, on each block."""
    b = np.asarray(g).reshape(g.shape[:-1] + (-1, 256)) % P
    return NTT_P(mul(b, pow(256, -1, P)))[..., ::-1].reshape(g.shape)


# ---- evaluation at one party and the adjoint

def evaluate(exprs, shares, lead, memo=None):
    """Shares of a list of Exprs, from the party's shares of all variables (flat). lead adds constants."""
    memo = {} if memo is None else memo
    need = []
    for e in exprs:
        if e.node is not None:
            need.append(e.node)
    order = _topo(need)
    for nd in order:
        if nd.id in memo:
            continue
        memo[nd.id] = _fwd(nd, memo, shares)
    out = []
    for e in exprs:
        v = memo[e.node.id] if e.node is not None else np.zeros(e.n, dtype=np.int64)
        out.append((v + (e.const if lead else 0)) % P)
    return out


def _topo(roots):
    seen, order, stack = set(), [], []
    for r in roots:
        stack.append((r, False))
    while stack:
        nd, done = stack.pop()
        if done:
            order.append(nd)
            continue
        if nd.id in seen:
            continue
        seen.add(nd.id)
        stack.append((nd, True))
        for p in nd.parents:
            if p.id not in seen:
                stack.append((p, False))
    return order


def _fwd(nd, memo, shares):
    k = nd.fwd[0]
    if k == "var":
        return shares[nd.fwd[1]] % P
    if k == "scale":
        return mul(memo[nd.parents[0].id], nd.fwd[1])
    if k == "add":
        return sum(memo[p.id] for p in nd.parents) % P
    if k == "take":
        return memo[nd.parents[0].id][nd.fwd[1]]
    if k == "lin":
        return modp(nd.fwd[1](memo[nd.parents[0].id]))
    if k == "cat":
        parts = []
        for p, a, b in nd.fwd[1]:
            parts.append(memo[p.id] if p is not None else np.zeros(b - a, dtype=np.int64))
        return np.concatenate(parts)
    raise ValueError(k)


def adjoint(weighted, n_vars, lanes):
    """weighted: list of (Expr, weights (lanes, n)). Returns weights (lanes, n_vars) on the variables."""
    grads = {}
    roots = []
    for e, w in weighted:
        if e.node is None:
            continue
        g = grads.get(e.node.id)
        grads[e.node.id] = (g + w) % P if g is not None else modp(w)
        roots.append(e.node)
    order = _topo(roots)
    W = np.zeros((lanes, n_vars), dtype=np.int64)
    for nd in reversed(order):
        g = grads.pop(nd.id, None)
        if g is None:
            continue
        k = nd.fwd[0]
        if k == "var":
            for l in range(lanes):
                np.add.at(W[l], nd.fwd[1], g[l])          # fewer than 2^19 terms meet in one variable
            continue
        if k == "scale":
            _push(grads, nd.parents[0], mul(g, nd.fwd[1]))
        elif k == "add":
            for p in nd.parents:
                _push(grads, p, g)
        elif k == "take":
            z = np.zeros((lanes, nd.parents[0].n), dtype=np.int64)
            for l in range(lanes):
                np.add.at(z[l], nd.fwd[1], g[l])
            _push(grads, nd.parents[0], z % P)
        elif k == "lin":
            _push(grads, nd.parents[0], modp(nd.fwd[2](g)))
        elif k == "cat":
            for p, a, b in nd.fwd[1]:
                if p is not None:
                    _push(grads, p, g[:, a:b])
    W %= P
    return W


def _push(grads, nd, g):
    cur = grads.get(nd.id)
    grads[nd.id] = (cur + g) % P if cur is not None else modp(g)


def dot(e, w):
    """One value: sum of w times e."""
    w = modp(w)
    f = lambda x: (mul(np.asarray(x) % P, np.broadcast_to(w, np.shape(x))).sum(axis=-1, keepdims=True)) % P
    ft = lambda g: mul(np.broadcast_to(np.asarray(g)[..., :1], np.shape(g)[:-1] + (len(w),)) % P, np.broadcast_to(w, np.shape(g)[:-1] + (len(w),)))
    return e.linear(f, ft, 1)


def dense_blocks(e, M):
    """Apply a public matrix M (r, c) to each consecutive block of c values."""
    M = modp(M)
    r, c = M.shape

    def f(x):
        x = np.asarray(x) % P
        b = x.reshape(x.shape[:-1] + (-1, c))
        out = np.zeros(b.shape[:-1] + (r,), dtype=np.int64)
        for k in range(c):
            out = (out + mul(b[..., k:k + 1], M[:, k])) % P
        return out.reshape(x.shape[:-1] + (-1,))

    def ft(g):
        g = np.asarray(g) % P
        b = g.reshape(g.shape[:-1] + (-1, r))
        out = np.zeros(b.shape[:-1] + (c,), dtype=np.int64)
        for k in range(r):
            out = (out + mul(b[..., k:k + 1], M[k, :])) % P
        return out.reshape(g.shape[:-1] + (-1,))
    return e.linear(f, ft, e.n // c * r)
