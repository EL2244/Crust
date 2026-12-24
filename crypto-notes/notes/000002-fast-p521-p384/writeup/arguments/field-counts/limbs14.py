#!/usr/bin/env python3
"""Operations of a P-384 multiplication in AVX2 on fourteen limbs of 28 bits, one element a lane, by signed 32-bit multiplications without a fused addition.
The program is run on random and extreme limbs, with 64-bit wrap-around, and checked modulo p. Loads, stores and copies are free."""
import random

p, W, M = 2**384 - 2**128 - 2**96 + 2**32 - 1, 28, 2**64
TOP = [2**W + 2**17] * 13 + [2**21]                      # limbs in and out
value = lambda a: sum(x << W * i for i, x in enumerate(a))
STEP = 2**47                                             # columns 1 to 14 receive a term 2^12 h, h < 2^34, with a minus sign
rest = -value([0] + [STEP] * 14) % p
BIAS = [rest >> W * i & 2**W - 1 for i in range(14)] + [0]
BIAS = [x + STEP * (i > 0) for i, x in enumerate(BIAS)]; assert value(BIAS) % p == 0


def run(a, b, levels):
    n = dict(columns=0, fold=0, carry=0)
    def op(kind, x): n[kind] += 1; return x % M
    signed = lambda x: x - M * (x >= M // 2)
    def mul(x, y): assert all(-2**31 <= signed(t) < 2**31 for t in (x, y)); return op("columns", signed(x) * signed(y))
    def total(kind, *terms):                             # terms (sign, word); None is zero
        terms = sorted((t for t in terms if t[1] is not None), key=lambda t: -t[0]); assert terms[0][0] > 0
        s = terms[0][1]
        for sign, x in terms[1:]: s = op(kind, s + sign * x)
        return s
    def product(a, b, depth):
        k = len(a)
        if depth == 0: return [total("columns", *((1, mul(a[i], b[c - i])) for i in range(k) if 0 <= c - i < k)) for c in range(2 * k - 1)]
        h = (k + 1) // 2
        gap = lambda x: [op("columns", x[i] - x[h + i]) if h + i < k else x[i] for i in range(h)]
        P, Q, D = product(a[:h], b[:h], depth - 1), product(a[h:], b[h:], depth - 1), product(gap(a), gap(b), depth - 1)
        at = lambda x, i: x[i] if i < len(x) else None
        U = [total("columns", (1, at(P, h + j)), (1, at(Q, j))) for j in range(h)]
        return (P[:h] + [total("columns", (1, U[j]), (1, P[j]), (-1, D[j])) for j in range(h)] +
                [total("columns", (1, U[j]), (1, at(Q, h + j)), (-1, at(D, h + j))) for j in range(h)] + Q[h:])[:2 * k - 1]
    c = product(a, b, levels); assert value(c) == value(a) * value(b)
    c = [op("fold", x + y) for x, y in zip(c, BIAS)] + c[15:] + [None]
    def split(i, kind, bits=W):                          # column i keeps its low bits and hands the rest on
        assert c[i] < M // 2
        up, c[i] = op(kind, c[i] >> bits), op(kind, c[i] % 2**bits); return up
    def fold(i):                                         # x^14 = 2^8 - 2^12 x + 2^20 x^3 + 2^24 x^4
        assert c[i] < 2**34
        for d, s, sign in ((0, 8, 1), (1, 12, -1), (3, 20, 1), (4, 24, 1)): c[i - 14 + d] = op("fold", c[i - 14 + d] + sign * op("fold", c[i] << s))
    def hand_on(first, last):
        ups = [split(i, "fold") for i in range(first, last)]
        for i, u in zip(range(first + 1, last + 1), ups): c[i] = u if c[i] is None else op("fold", c[i] + u)
    hand_on(23, 27)                                      # columns 24 to 27 fold partly into columns 14 to 17, and so come first
    for i in range(24, 28): fold(i)
    hand_on(14, 23)
    for i in range(14, 24): fold(i)
    c[13] = op("carry", c[13] + split(12, "carry")); u = split(13, "carry", 20)      # 2^384 = 1 - 2^4 x + 2^12 x^3 + 2^16 x^4
    c[0] = op("carry", c[0] + u)
    for d, s, sign in ((1, 4, -1), (3, 12, 1), (4, 16, 1)): c[d] = op("carry", c[d] + sign * op("carry", u << s))
    for i in range(13): c[i + 1] = op("carry", c[i + 1] + split(i, "carry"))
    assert value(c[:14]) % p == value(a) * value(b) % p and all(x <= t for x, t in zip(c, TOP))
    return n


if __name__ == "__main__":
    rng = random.Random(1)
    pick = lambda hard: [rng.choice((0, 1, t, t, rng.randint(0, t))) if hard else rng.randint(0, t) for t in TOP]
    print(f"{'levels':8}{'columns':>9}{'fold':>6}{'carry':>7}{'operations':>12}")
    for levels in range(3):
        for i in range(2000): n = run(pick(i % 2), pick(i % 2), levels)
        n = run(TOP, TOP, levels)
        print(f"{levels:<8}{n['columns']:9}{n['fold']:6}{n['carry']:7}{sum(n.values()):12}")
