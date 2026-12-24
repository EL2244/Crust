# Terms and checks for Gyre under state reset and cloning, with adaptive corruption (proofs/resets-lift-gyre.md).
# Command, from code/: python3 calc/security/resets-lift-gyre.py
# Part 1 prints the factors of the search for a 32-byte key, and part 2 the chances of section 7.
# Part 3 plays the decoding of Proposition 5 on the values of round 4, and part 4 that of Proposition 6 on rows.
# Both work on values at 0 and hold no shares. Controls: a second view under masks of its own, and rows with too few squares.
import random
from itertools import product
from math import log2, sqrt

import numpy as np

q = 8380417
inv = lambda a, p=q: pow(a % p, p - 2, p)
rng = random.Random(1)

print("1. factor of DQ / 2^256 in the bound, with all advantages set to 0")
x, xk, ek = 2, 4 * sqrt(2), 8
print(f"   static: one process each {(2 * x) ** 2}, with clones {(3 * x) ** 2}")
for name, outer, inner in (("one process each", 0, 1), ("with clones", 1, 1), ("with clones and sealed rounds", 1, 2)):
    print(f"   adaptive, {name}: {(outer * x + sqrt(ek + (xk + inner * x) ** 2)) ** 2:.1f}")

print("2. chances")
print(f"   a uniform matrix lacks full column rank at some root: 2^{log2(256 * (q ** 5 - 1) / (q - 1) / q ** 6):.2f}")
print(f"   signed sums of 12 weights {3 ** 12}, roots to choose from {(q - 1) // 2}")
row = lambda k, p=q: ((1 + p ** -0.5) ** k - 1) ** 2
places = (23 * (1280 + 14) + 3) + (15 * 1280 + 3)
rows = lambda n: places // n + 4
print(f"   places of bits behind the nonce and the wide mask: {places}")
for k, n in ((1, 3), (2, 5), (8, 17), (33, 67), (42, 85)):
    print(f"   {k} unknown dealers, {n} values a row: some row has a second solution with chance at most {rows(n) * row(k):.4f}")
print(f"   the largest over 1 to 42 unknown dealers: {max(rows(2 * k + 1) * row(k) for k in range(1, 43)):.4f}")


def low_root(a):
    return min(a, q - a)


def split_view(shared):
    half = inv(2)
    while True:
        a = [rng.randrange(1, q) for _ in range(27)]
        bit = [int(v == low_root(v)) for v in a]
        R = sum(b << i for i, b in enumerate(bit[:23]))
        if R < q:
            break
    s, u, rest = [low_root(v) for v in a], sum(b << i for i, b in enumerate(bit[23:])), rng.randrange(q)
    draw = lambda i: s[i] * inv(rng.randrange(1, (q + 1) // 2)) % q
    t = [1] * 27
    for j in range(7):
        hi, lo = 2 * j + 10, 2 * j + 9
        while t[hi] == 1:
            t[hi] = draw(hi)
        barred = {1, t[hi], (2 - t[hi]) % q, 2 * inv(1 + t[hi]) % q, (2 * inv(t[hi]) - 1) % q}
        while t[lo] in barred:
            t[lo] = draw(lo)
    light, weight, sums = list(range(9)) + [23, 24, 25, 26], {}, np.zeros(1, dtype=np.int64)
    for i in light:
        scale = (1 << i) if i < 23 else -(1 << (i - 23))
        while True:
            t[i] = draw(i)
            weight[i] = scale * (t[i] - 1) % q
            if not (sums == weight[i]).any():
                break
        if i != light[-1]:
            sums = np.concatenate([sums, (sums + weight[i]) % q, (sums - weight[i]) % q])
    bent = lambda i, b: (t[i] * b + (1 - t[i]) * half) % q
    false = [bent(i, b) for i, b in enumerate(bit)]
    number = lambda v: (rest + sum(v[23 + i] << i for i in range(4)) - sum(v[i] << i for i in range(23))) % q
    masks = [rng.randrange(q) for _ in range(7)]
    other = masks if shared else [rng.randrange(q) for _ in range(7)]
    p1 = [(bit[2 * j + 10] * bit[2 * j + 9] - masks[j]) % q for j in range(7)]
    p2 = [(false[2 * j + 10] * false[2 * j + 9] - other[j]) % q for j in range(7)]
    D1, D2 = number(bit), number(false)
    found = {}
    for j in range(7):
        hi, lo = 2 * j + 10, 2 * j + 9
        fit = [(b, c) for b, c in product((0, 1), repeat=2) if (b * c - bent(hi, b) * bent(lo, c) - p1[j] + p2[j]) % q == 0]
        if len(fit) != 1:
            return False
        found[hi], found[lo] = fit[0]
    want = (D1 - D2 - sum((bent(i, b) - b) << i for i, b in found.items())) % q
    fit = [e for e in product((0, 1), repeat=13) if sum(weight[i] * (b - half) for i, b in zip(light, e)) % q == want]
    if len(fit) != 1:
        return False
    found.update(zip(light, fit[0]))
    return sum(found[i] << i for i in range(23)) == R and sum(found[23 + i] << i for i in range(4)) == u


print("3. two views of round 4: the mask R and the digit u of one coefficient")
for shared, name in ((True, "under one set of masks"), (False, "control, under masks of its own")):
    print(f"   {name}: found {sum(split_view(shared) for _ in range(40))} of 40")


def solve(M, v, p):
    M, n = [r[:] + [w] for r, w in zip(M, v)], len(v)
    for c in range(n):
        k = next(r for r in range(c, n) if M[r][c] % p)
        M[c], M[k] = M[k], M[c]
        z = inv(M[c][c], p)
        M[c] = [w * z % p for w in M[c]]
        for r in range(n):
            if r != c:
                M[r] = [(w - M[r][c] * y) % p for w, y in zip(M[r], M[c])]
    return [r[-1] for r in M]


def second_solution(points, n, p):
    k = len(points)
    V = [[pow(i, g, p) for i in points] for g in range(n)]
    a = [rng.randrange(p) for _ in range(n)]
    for flip in product((0, 1), repeat=k):
        d = solve(V[:k], [-2 * a[g] * flip[g] % p for g in range(k)], p)
        w = [sum(V[g][i] * d[i] for i in range(k)) % p for g in range(n)]
        if any(d) and all(w[g] in (0, -2 * a[g] % p) for g in range(n)):
            return True
    return False


print("4. rows with a second solution")
for p, points, n, runs in ((131, (2, 5), 4, 4000), (131, (1, 4, 6), 6, 4000), (q, (3, 7, 8, 11, 12, 20, 21, 25), 16, 30)):
    hits = sum(second_solution(points, n, p) for _ in range(runs))
    print(f"   modulus {p}, {len(points)} unknown, {n} squares: {hits} of {runs}, bound {row(len(points), p) * runs:.2f}")
print(f"   control, modulus {q}, 3 unknown, 3 squares: {sum(second_solution((1, 4, 6), 3, q) for _ in range(30))} of 30")
