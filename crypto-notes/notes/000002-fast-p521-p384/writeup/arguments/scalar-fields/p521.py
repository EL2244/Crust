#!/usr/bin/env python3
"""Multiplication modulo 2^521 - 1 on nine limbs of 58 bits, up to the nine columns: four methods, run on random limbs and counted.
A word product costs 2, an addition, subtraction or small multiple of a word 1, an addition or subtraction of 128-bit sums 2.
The first product of a column needs no addition. Loads, stores and the carries that follow are the same for all and are not counted."""
import random
p = 2**521 - 1
class Count(dict):
    def tick(s, kind, n): s[kind] = s.get(kind, 0) + n
    def word(s, side, v): s.tick(side, 1); assert -2**63 <= v < 2**64; return v
    def mul(s, x, y): s.tick("products", 2); return x * y
    def acc(s, *terms): s.tick("sums", 2 * (len(terms) - 1)); return sum(terms)
    def wide(s, kind, v): s.tick(kind, 2); return v
def diagonals(c, a, low): return {l: a[l] if l >= 0 else c.word("matrix", 2 * a[l + 9]) for l in range(low, 9)}
def school(c, a, b):
    d = diagonals(c, a, -8)
    return [c.acc(*[c.mul(d[k - j], b[j]) for j in range(9)]) for k in range(9)], 1
def block9(c, M, v): return [c.acc(*[c.mul(M(r - j), v[j]) for j in range(3)]) for r in range(3)]
def joined(c, b, block):
    """One three-way Toeplitz split. block(kind, at, v): the 3 x 3 block of diagonals d (kind 0) or of their sums w (kind 1) centred at 'at', times v."""
    diff = lambda i, j: [c.word("vector", b[i + y] - b[j + y]) for y in range(3)]
    A, B, C = (block(0, at, diff(i, j)) for at, i, j in ((-3, 3, 6), (0, 0, 6), (3, 0, 3)))
    S = [block(1, 3 * g - 3, b[6 - 3 * g:9 - 3 * g]) for g in range(3)]
    join = lambda s, x, y: c.wide("joins", c.wide("joins", s + x) + y)
    return [join(S[0][r], A[r], B[r]) for r in range(3)] + [join(S[1][r], C[r], -A[r]) for r in range(3)] + [join(S[2][r], -B[r], -C[r]) for r in range(3)], 1
def sums(c, a, d, top):
    "w[l] = d[l-3] + d[l] + d[l+3] for |l| <= top; below the first three, w[l] = w[l+3] + a[l+6]"
    w = {l: c.word("matrix", c.word("matrix", d[l - 3] + d[l]) + d[l + 3]) for l in range(top - 2, top + 1)}
    for l in range(top - 3, -top - 1, -1): w[l] = c.word("matrix", w[l + 3] + a[l + 6])
    return w
def toeplitz(c, a, b):
    d = diagonals(c, a, -5); M = d, sums(c, a, d, 5)
    return joined(c, b, lambda kind, at, v: block9(c, lambda l: M[kind][at + l], v))
def nested(c, a, b):
    """Each block is split again. It needs the sums of three neighbouring entries, D of d and W of w, which are sliding windows."""
    m, x = lambda u: c.word("matrix", u), lambda u: c.word("vector", u)
    d = diagonals(c, a, -5); w = sums(c, a, d, 4)
    W = {3: m(m(w[2] + w[3]) + w[4])}; W[4] = m(W[3] - a[8])
    for k in range(2, -5, -1): W[k] = m(W[k + 1] + a[k + 5])
    D = {k: m(W[k - 6] - W[k - 3]) for k in (2, 3, 4)}
    for k in (-4, -2, 0): t = m(d[k] + d[k + 1]); D[k], D[k + 1] = m(t + d[k - 1]), m(t + d[k + 2])
    def block(kind, at, v):
        M, S = (d, w)[kind], (D, W)[kind]
        A, B, C = c.mul(M[at - 1], x(v[1] - v[2])), c.mul(M[at], x(v[0] - v[2])), c.mul(M[at + 1], x(v[0] - v[1]))
        return [c.acc(c.mul(S[at - 1], v[2]), A, B), c.acc(c.mul(S[at], v[1]), C, -A), c.acc(c.mul(S[at + 1], v[0]), -B, -C)]
    return joined(c, b, block)
def toom(free):
    """Toom-3 at 0, 1, -1, -2 and infinity over Z[u]/(u^3 - 2), u = t^3. free: divisions, shifts and multiples of sums cost nothing.
    Otherwise six times the product is returned, without divisions."""
    def run(c, a, b):
        vec = lambda f, *x: [c.word("operands", f(*t)) for t in zip(*x)]
        def points(a):
            A0, A1, A2 = a[0::3], a[1::3], a[2::3]; e = vec(lambda x, y: x + y, A0, A2); m = vec(lambda x, y: x - y, e, A1)
            return [A0, vec(lambda x, y: x + y, e, A1), m, vec(lambda x, y: 2 * x - y, vec(lambda x, y: x + y, m, A2), A0), A2]
        def ring(x, y):
            d = {0: x[0], 1: x[1], 2: x[2], -1: c.word("operands", 2 * x[2]), -2: c.word("operands", 2 * x[1])}
            return block9(c, d.get, y)
        add = lambda x, y, s=1: [c.wide("joins", u + s * v) for u, v in zip(x, y)]
        turn = lambda x: [c.wide("joins", 2 * x[2]), x[0], x[1]]
        X, Y = points(a), points(b)
        if free:
            v0, v1, vm, w, vi = (ring(x, y) for x, y in zip(X, Y))
            r3 = [u // 3 for u in add(w, v1, -1)]; r1 = [u // 2 for u in add(v1, vm, -1)]; r2 = add(vm, v0, -1)
            r3 = add([u // 2 for u in add(r2, r3, -1)], vi, 2); r2 = add(add(r2, r1), vi, -1); r1 = add(r1, r3, -1)
            C, k = [add(v0, turn(r3)), add(r1, turn(vi)), r2], 1
        else:
            three = lambda x: vec(lambda u: 3 * u, x)
            Y[0], Y[2], Y[4] = three(Y[0]), three(Y[2]), vec(lambda u: 2 * u, three(Y[4]))
            V0, v1, Vm, w, Vi = (ring(x, y) for x, y in zip(X, Y))
            D = add(Vm, V0, -1); r3 = add(add(add(D, add(w, v1, -1), -1), Vi), Vi); S = add(add(add(v1, v1), v1), Vm, -1)
            C, k = [add(add(V0, V0), turn(r3)), add(add(S, r3, -1), turn(Vi)), add(add(add(D, D), S), Vi, -1)], 6
        return [C[i % 3][i // 3] for i in range(9)], k
    return run
value = lambda x: sum(v << 58 * i for i, v in enumerate(x))
rng = random.Random(1)
for name, f in (("schoolbook 81", school), ("Toeplitz 54", toeplitz), ("nested Toeplitz 36", nested),
                ("Toom-3 45, divisions free", toom(True)), ("Toom-3 45, six times the product", toom(False))):
    for _ in range(2000):
        a, b = ([rng.choice((rng.getrandbits(w), 0, 2**w - 1)) for w in [58] * 8 + [57]] for _ in "ab"); c = Count(); cols, k = f(c, a, b)
        assert (value(cols) - k * value(a) * value(b)) % p == 0 and all(0 <= v < 2**128 for v in cols)
    print(f"{name}: {sum(c.values())} operations ({', '.join(f'{n} {v}' for n, v in c.items())})")
