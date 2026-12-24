#!/usr/bin/env python3
"""scalar.py: two alternatives for scalar multiplication in the field, written in the word operations of bench/ablations/scalar, run on hard and random inputs, and counted.
An operation is one node: a word product, an addition or subtraction with or without carry, a shift. A 128-bit addition is two. Loads and stores are left out."""
import os
import random
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + "/../../../bench/ablations/scalar")
import gen
from dag import Block, M64
from f384 import F384, P, R
rng = random.Random(1)


def run(b, words):
    m = type("M", (), {})(); m.regs, m.rsp = {r: 0 for r in range(16)}, 0
    m.mem = {8 * i: w for i, w in enumerate(words)}; b.run(m)
    return m.mem


def tally(b):
    b.prune(); ops = [n for n in b.nodes if n.op != "store"]
    return len(ops), sum(n.op in ("mul", "smul") for n in ops), sum(n.cin is not None for n in ops)


# ---- P-384: a second copy a' = a 2^192, so that a c = a (c0, c1, c2) + a' (c3, c4, c5) has nine words and a carry
def p384(make, inputs, top, value):
    F, b = F384("f33", row="pair"), Block("p384")
    r = make(F, b, *[F.load(b, 48 * i, top) for i in range(inputs)]); F.store(b, r, 1000); n = tally(b)
    for t in range(3000):
        a, c = (F.value(F.sample(rng, top, t % 3)) for _ in range(2))
        xs = [a, c, a * (1 << 192) % P + rng.choice((0, P)) * (a * (1 << 192) % P + P <= top)][:inputs]
        m = run(b, [w for x in xs for w in F.words(x)]); z = F.value([m[1000 + 8 * i] for i in range(6)])
        assert z <= r.top and (z - value(a, c)) % P == 0
    return n


def usual(F, b, a, c): return F.fused(b, [(1, a, c)], [], False, True)


def with_copy(F, b, a, c, copy):
    w, top = [None] * 15, 0
    for i in range(3):
        for x, y in ((a, c.w[i]), (copy, c.w[3 + i])): top += x.top * M64 << 64 * i; F.row(b, w, i, x.w, y, top)
    r, k = F.fold(b, w[:6], w[6:9] + [w[9] or b.const(0)], 0)
    return F.finish(b, r, k, 0, R + (1 << 330), 0, False, False)


def make_copy(F, b, a):
    """The fold of F384 on (0, 0, 0, a0, a1, a2) + h d, h = (a3, a4, a5); the empty words take h + y^2 h in one chain."""
    h = a.w[3:]; s, c = b.chain([h[0]] + a.w[:2], [h[2], h[1], h[2]]); g = b.word(c); e = F.times_x(b, h)
    u, c = b.chain([h[0]] + e[:-1], e, sub=True); u.append(b.sub(e[-1], 0, c, zero=True))
    r, k = b.chain([h[1]] + s + [a.w[2]], u[1:] + [g])
    return F.finish(b, [u[0]] + r, k, 0, R + (1 << 330), 0, False, False)


# ---- P-521 on nine limbs of 58 bits, in three pieces, y = 2^174, y^3 = 2: the nine 128-bit columns, before carry propagation, which both methods share
Q, W = (1 << 521) - 1, 58


class Wide:
    """128-bit sums, modulo 2^128."""
    def __init__(s, b): s.b, s.n = b, 0
    def add(s, u, v, sub=False): s.n += 1; return s.b.chain(list(u), list(v), sub=sub, end="drop")
    def shift(s, u, k): s.n += 1; return [s.b.op("shl", u[0], imm=k), s.b.op("shld", u[1], u[0], imm=k)]
    def sum(s, us):
        t = us[0]
        for u in us[1:]: t = s.add(t, u)
        return t


def toeplitz(b, w, a, x):
    """Six block products. Signed differences."""
    d = {l: a[l] if l >= 0 else None for l in range(-8, 9)}
    twice = lambda l: d[l] or d.__setitem__(l, b.lea(a[9 + l], a[9 + l])) or d[l]
    s = {l: b.add(b.add(twice(l - 3), twice(l)), twice(l + 3)) for l in (3, 4, 5)}
    for l in range(2, -6, -1): s[l] = b.add(s[l + 3], a[l + 6])
    for l in range(-5, 0): twice(l)
    b.matrix = len(b.nodes)
    piece = lambda i: x[3 * i:3 * i + 3]
    diff = lambda i, j: [b.sub(u, v) for u, v in zip(piece(i), piece(j))]
    block = lambda t, at, v, signed: [w.sum([b.mul(t(at + r - c), v[c], signed=signed) for c in range(3)]) for r in range(3)]
    A, B, C = block(twice, -3, diff(1, 2), True), block(twice, 0, diff(0, 2), True), block(twice, 3, diff(0, 1), True)
    S = [block(s.get, 3 * i - 3, piece(2 - i), False) for i in range(3)]
    return ([w.add(w.add(S[0][r], A[r]), B[r]) for r in range(3)] + [w.add(w.add(S[1][r], C[r]), A[r], True) for r in range(3)]
            + [w.add(w.add(S[2][r], C[r], True), B[r], True) for r in range(3)]), 1


def toom_transposed(b, w, a, x, given=False):
    """Toom-3 at 0, 1, -1, 2 and infinity in the Toeplitz form: the interpolation falls on the single words of the matrix operand.
    The result is six times the product, which avoids the division by three; elements would be held divided by six.
    The factors 3 and 6 go into the vector operand, or into the matrix operand if that is given."""
    d = {l: a[l] if l >= 0 else b.lea(a[9 + l], a[9 + l]) for l in range(-8, 9)}
    thrice = lambda s: b.lea(s, s, 2); scale = [thrice, thrice, None, None, lambda s: thrice(b.lea(s, s))]
    m = [{} for _ in range(5)]
    for l in range(-2, 3):
        t0, t1, t2, t3, t4 = (d[l + 3 * k] for k in range(-2, 3)); e = b.sub(t2, t3); m[3][l] = b.sub(t3, t1)
        m[0][l], m[1][l], m[2][l] = b.lea(m[3][l], b.sub(t0, t2), 2), b.lea(e, t1, 2), b.lea(e, b.sub(t2, t1), 2)
        m[4][l] = b.lea(b.sub(t2, t4), m[3][l], 2)                                              # with the sign turned
    if given: m = [{l: f(s) for l, s in t.items()} if f else t for f, t in zip(scale, m)]
    b.matrix = len(b.nodes)
    p0, p1, p2 = x[6:], x[3:6], x[:3]; e = [b.add(s, t) for s, t in zip(p0, p2)]
    v = [p0, [b.add(s, t) for s, t in zip(e, p1)], [b.sub(s, t) for s, t in zip(e, p1)], [b.lea(b.lea(s, t, 2), u, 4) for s, t, u in zip(p0, p1, p2)], p2]
    if not given: v = [[f(s) for s in t] if f else t for f, t in zip(scale, v)]
    at0, at1, atm, at2, inf = ([w.sum([b.mul(m[k][r - c], v[k][c], signed=True) for c in range(3)]) for r in range(3)] for k in range(5))
    out = [[], [], []]
    for r in range(3):
        u = w.shift(at2[r], 1); t = w.add(at1[r], u); e = w.add(t, atm[r])                      # t = at1 + 2 at2, e = t + atm
        out[0].append(w.add(w.add(e, at0[r]), at2[r], True)); out[1].append(w.add(t, atm[r], True)); out[2].append(w.add(w.add(e, u), inf[r], True))
    return out[0] + out[1] + out[2], 6


def p521(method):
    b = Block("p521"); b.matrix = "-"; w = Wide(b); top = (1 << W) - 1
    a, x = ([b.mem(72 * j + 8 * i, top=top) for i in range(9)] for j in range(2))
    columns, factor = method(b, w, a, x)
    for i, (lo, hi) in enumerate(columns): b.store(lo, 1000 + 16 * i); b.store(hi, 1008 + 16 * i)
    n = tally(b); value = lambda v: sum(t << W * i for i, t in enumerate(v))
    for t in range(2000):
        v = [rng.choice((0, top, rng.getrandbits(W))) if t % 2 else rng.getrandbits(W) for _ in range(18)] if t else [top] * 18
        m = run(b, v); z = [m[1000 + 16 * i] | m[1008 + 16 * i] << 64 for i in range(9)]
        assert (value(z) - factor * value(v[:9]) * value(v[9:])) % Q == 0
    return n[0], n[1], w.n, b.matrix


if __name__ == "__main__":
    print("P-384                          operations  word products  with a carry in")
    u = p384(usual, 2, R - 1, lambda a, c: a * c)
    t, k = p384(with_copy, 3, R - 1, lambda a, c: a * c), p384(make_copy, 1, R - 1, lambda a, c: a << 192)
    for name, n in (("two folds", u), ("one fold, given the copy", t), ("forming the copy", k)): print(f"{name:30} {n[0]:10} {n[1]:14} {n[2]:16}")
    for uses in (1, 2, 3, 4): print(f"saved at {uses} use(s) of a copy: {uses * (u[0] - t[0]) - k[0]} operations, {uses * (u[2] - t[2]) - k[2]} with a carry in")
    for name, red in (("two folds", "f33"), ("Montgomery", "m2s")): print(f"test kernel, {name}: {gen.make(f'product-chain/{red},row=pair/inl')[2].cost} operations with the six stores")
    print("\nP-521, before the carries      operations  word products  128-bit additions and shifts  operations on the matrix operand  with a word product as two")
    for name, f in (("Toeplitz", toeplitz), ("Toom-3, Toeplitz form", toom_transposed),
                    ("the same, for a given matrix", lambda *v: toom_transposed(*v, given=True))): n = p521(f); print(f"{name:30} {n[0]:10} {n[1]:14} {n[2]:29} {n[3]:>33} {n[0] + n[1]:27}")
