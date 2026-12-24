"""Appendix E: sizes, and the arithmetic of the signature check on integers.

The adder ring is followed from the text of E.4, term by term, with its bounds
and offsets. This models its arithmetic, and builds no constraints.
"""
import random
from fractions import Fraction
from math import log2

random.seed(1)
q = 8380417

# E.1 and E.3: sizes. The region's blocks are inputs, as authority/bench.out counts them.
words = 8 * 8 * 4 * 23
size = 8 + 32 + 64 + 8 * words
blocks, chunks = -(-size // 64), -(-size // 1024)
key_calls = blocks + chunks - 1
print(f"key digest: {words} words, {size} bytes, {blocks} + {chunks - 1} = {key_calls} calls")
print(f"entries with two encodings: {64 * 256 * (2**23 - q) / q:.1f} on average")
for r, region in ((1, 215), (2, 430), (3, 644), (4, 859)):
    calls = (16 + 2 + 1 + 96 + 3 + 2) + r * (key_calls + 1 + 4 + 3)
    print(f"r = {r}: {calls} hash calls, {calls + region} blocks")

# E.4: the probability of Out, for a uniform stream of 128 bytes after the signs.
dist = [Fraction(1)] + [Fraction(0)] * 59
for _ in range(128):
    take = [p * Fraction(197 + t, 256) for t, p in enumerate(dist)]
    dist = [dist[t] - take[t] + (take[t - 1] if t else 0) for t in range(60)]
print(f"Pr[Out] = 2^{log2(sum(dist)):.1f}")

# E.2: v against FIPS 204's UseHint, around every multiple of gamma and at random.
gamma = (q - 1) // 32


def use_hint(h, w):
    low = w % (2 * gamma)
    low -= 2 * gamma * (low > gamma)
    high, low = (0, low - 1) if w - low == q - 1 else ((w - low) // (2 * gamma), low)
    return (high + h * (1 if low > 0 else -1)) % 16


cases = [(k * gamma + d) % q for k in range(33) for d in range(-40, 41)]
cases += [random.randrange(q) for _ in range(20000)]
for w in cases:
    both = (-16 * w % q, -16 * w % q - q)
    assert sorted(abs(v) > (q - 1) // 2 for v in both) == [False, True]
    assert all(v % 16 == use_hint(abs(v) > (q - 1) // 2, w) for v in both)
print(f"v mod 16 = UseHint on {len(cases)} residues")

# E.4: the adder ring. A term is (integer, bound, offset).
HALF, M = pow(2, -1, q), 2**26 - 1


def complement(t):
    top = 2 ** t[1].bit_length() - 1
    return (top - t[0], top, top - t[2])


def Sum(terms):
    assert all(0 <= t[0] <= t[1] for t in terms)
    return tuple(map(sum, zip(*terms)))


def tables(wire, lam, start=0):
    out, length = [], wire[1].bit_length()
    for p in range(start, length, 4):
        n = min(4, length - p)
        d = wire[0] >> p & (2**n - 1)
        t = d >> (n - 1)
        y = (d ^ -t) & (2 ** (n - 1) - 1)
        alpha, omega = lam * 2**p * HALF, (2**23 - 1) * HALF
        T = ((2 * y + 1 - 2**n) * alpha + omega) % q
        out.append((T ^ (t * (2**23 - 1)), 2**23 - 1, (omega - (2**n - 1) * alpha) % q))
    return out


def Reduce(wire):
    terms = [(wire[0] % 2**23, 2**23 - 1, wire[2])] + tables(wire, 1, 23)
    C = q - sum(t[2] for t in terms) % q
    return Sum(terms + [(C, q, C)])


def Product(a, y):
    assert a[1] < 2**26 and a[2] % q == 0 and y[2] % q == 0
    y3 = Sum([y, (2 * y[0], 2 * y[1], 0)])
    n, out = y3[1].bit_length(), []
    for g in range(13):
        b0, b1 = a[0] >> 2 * g & 1, a[0] >> 2 * g + 1 & 1
        w = y[0] if b0 != b1 else y3[0]
        bits = (w ^ ((1 - b1) * (2**n - 1))) + (b1 << n)
        out += [(4**g * bits, 4**g * (2 ** (n + 1) - 1), 4**g * 2**n), (4**g * (1 - b1), 4**g, 0)]
    return out


def Close(wire):
    assert wire[1] < 2**27 and wire[2] % q == 0
    return wire[0] % 2**23 == ((wire[0] >> 23) + 1) * q % 2**23


def transform(f, e=256):
    """The wires of f modulo Y^len(f) - 1753^e, at each root 1753^x, keyed by x."""
    if len(f) == 1:
        return {e: f[0]}
    zeta, m, plus, minus = pow(1753, e // 2, q), len(f) // 2, [], []
    for a, b in zip(f[:m], f[m:]):
        X, bound, o = Sum(tables(b, zeta))
        p = (X, 2 ** bound.bit_length() - 1, (o + zeta * b[2]) % q)
        plus.append(Sum([a, p]))
        minus.append(Sum([a, complement(p)]))
    return {**transform(plus, e // 2), **transform(minus, e // 2 + 256)}


def evaluate(f, x):
    point, total = pow(1753, x, q), 0
    for coefficient in reversed(f):
        total = (total * point + coefficient) % q
    return total


def wires(f, offset, bits):
    return [(c + offset, 2**bits - 1, offset) for c in f]


z = [[random.randrange(-2**19, 2**19) for _ in range(256)] for _ in range(7)]
z.append([random.randrange(-1, 2) for _ in range(256)])
v = [random.randrange(-q, q) for _ in range(256)]
zhat = [transform(wires(f, 2**19, 20)) for f in z[:7]] + [transform(wires(z[7], 1, 2))]
vhat = transform(wires(v, 2**23, 24))
accepted = refused = 0
for x in range(1, 512, 2):
    Z = [Reduce(h[x]) for h in zhat]
    eta = Sum([t for j in (0, 2, 4, 6) for t in Product(Z[j], Z[j + 1])])
    # A row of the key that satisfies the ring equation here, found by direct evaluation.
    zx = [evaluate(f, x) for f in z]
    row = [random.randrange(q) for _ in range(7)]
    rest = 16 * sum(a * b for a, b in zip(row, zx)) + evaluate(v, x)
    row.append(-rest * pow(16 * zx[7], -1, q) % q)
    for error in (0, random.randrange(1, q)):
        k = [(8 * (a + error * (j == 7)) % q, 2**23 - 1, 0) for j, a in enumerate(row)]
        xi = (sum((2 * k[j + 1][0] - M) * k[j][0] for j in (0, 2, 4, 6)) % q, 2**23 - 1, 0)
        terms = [vhat[x], complement(eta), complement(xi)]
        for j in (0, 2, 4, 6):
            terms += Product(Sum([k[j + 1], Z[j]]), Sum([k[j], Z[j + 1]]))
        last = Sum(terms)
        ok = Close(Reduce(last))
        accepted += ok and not error
        refused += bool(error) and not ok
print(f"adder ring: {accepted} of 256 true equations accepted, {refused} of 256 false ones refused")
print("log2 of the bounds: transform %.2f, Z %.2f, eta %.2f, last Sum %.2f, its Reduce %.2f" % tuple(
    log2(t[1]) for t in (max(vhat.values(), key=lambda t: t[1]), Z[0], eta, last, Reduce(last))))
