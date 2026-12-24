"""One level of the extractor, on a small code over GF(2^64), with its multiplications counted.

Given the rows of an oracle and the positions at which they agree with codewords, recover the messages.
The counts are compared with the formulas that costs.py uses.
"""
import random
from math import isqrt

import costs

count = 0


def mul(a, b):
    global count
    count += 1
    r = 0
    while b:
        low = b & -b
        r ^= a * low
        b ^= low
    for _ in range(2):  # X^64 = X^4 + X^3 + X + 1
        hi, r = r >> 64, r & (1 << 64) - 1
        r ^= hi ^ hi << 1 ^ hi << 3 ^ hi << 4
    return r


def inv(a):
    r = 1
    for _ in range(63):  # a^(2^64 - 2)
        a = mul(a, a)
        r = mul(r, a)
    return r


def cantor_basis(size):
    """b_0 = 1 and b_i^2 + b_i = b_(i-1), by elimination over GF(2)."""
    pivots = {}
    for i in range(64):
        image, pre = mul(1 << i, 1 << i) ^ 1 << i, 1 << i
        while image and image.bit_length() in pivots:
            a, b = pivots[image.bit_length()]
            image, pre = image ^ a, pre ^ b
        if image:
            pivots[image.bit_length()] = image, pre
    basis = [1]
    while len(basis) < size:
        target, pre = basis[-1], 0
        while target:
            a, b = pivots[target.bit_length()]
            target, pre = target ^ a, pre ^ b
        basis.append(pre)
    return basis


BASIS = cantor_basis(16)
W = [0]
for b in BASIS:
    W += [w ^ b for w in W]  # W[x] is the evaluation point w_x


def fft(f, start, inverse=False):
    """Coefficients to values at w_start, w_(start+1), ..., or back; start is a multiple of len(f)."""
    f, bits = f[:], len(f).bit_length() - 1
    for i in range(bits) if inverse else reversed(range(bits)):
        for j in range(0, len(f), 2 << i):
            s = W[start + j >> i]
            for x in range(j, j + (1 << i)):
                y = x + (1 << i)
                if inverse:
                    f[y] ^= f[x]
                    f[x] ^= mul(s, f[y])
                else:
                    f[x] ^= mul(s, f[y])
                    f[y] ^= f[x]
    return f


def locator(start, size, good):
    """Coefficients, 2 * size of them, of the product of Z - w_x over the bad positions of a block."""
    if size == 1:
        return [1, 0] if start in good else [W[start], 1]
    halves = [locator(s, size // 2, good) + [0] * size for s in (start, start + size // 2)]
    a, b = (fft(h, 0) for h in halves)
    return fft([mul(x, y) for x, y in zip(a, b)], 0, inverse=True)


def decode(rows, good, n, dim):
    m, bits = (dim - 1).bit_length(), costs.block_bits(n, dim)
    size = 1 << bits
    start = max(range(0, n, size), key=lambda s: sum(x in good for x in range(s, s + size)))
    lam = locator(start, size, good)[:size]
    here, away = fft(lam, start), fft(lam, start ^ size)[: 1 << m]
    prefix = [1]
    for v in away:
        prefix.append(mul(prefix[-1], v))
    t, inverses = inv(prefix[-1]), []
    for v, p in zip(reversed(away), reversed(prefix[:-1])):
        inverses.append(mul(t, p))
        t = mul(t, v)
    inverses.reverse()
    out = []
    for row in rows:
        values = [mul(here[i], row[start + i] if start + i < n else 0) for i in range(size)]
        values = fft(fft(values, start, inverse=True), start ^ size)
        out.append(fft([mul(v, u) for v, u in zip(values, inverses)], start ^ size, inverse=True))
    return out


rng = random.Random(1)
print("length  dimension  agreement  block  recovered  multiplications  formula")
for n, dim, rows in ((44 * 16, 26, 3), (23 * 64, 39, 2), (107 * 8, 196, 2)):
    m = (dim - 1).bit_length()
    messages = [[rng.getrandbits(64) for _ in range(dim)] + [0] * ((1 << m) - dim) for _ in range(rows)]
    words = [sum((fft(f, s) for s in range(0, n, 1 << m)), [])[:n] for f in messages]
    agree = isqrt(n * (dim - 1)) + 1
    good = set(x * n // agree for x in range(agree))  # spread evenly, the worst case for the choice of block
    oracle = [[v if x in good else rng.getrandbits(64) for x, v in enumerate(w)] for w in words]
    count = 0
    ok = decode(oracle, good, n, dim) == messages
    formula = costs.interpolate(n, dim, rows)
    assert ok and count == formula
    print(f"{n:6d}  {dim:9d}  {agree:9d}  {1 << costs.block_bits(n, dim):5d}  {ok!s:>9}  {count:15d}  {formula:7d}")
