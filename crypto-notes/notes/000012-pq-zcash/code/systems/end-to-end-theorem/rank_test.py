"""How often the key proof's rank test refuses: the estimate 2^(32 - 16 (32 - t)), against samples at t = 29 and 30.

The test refuses x_1..x_t exactly when a nonzero binary sequence of length 32 satisfies the linear
recurrence whose characteristic polynomial is the product of the X + x_i.
"""
import numpy as np

MODULUS = 0x1100B  # x^16 + x^12 + x^3 + x + 1, with x a generator
EXP = np.zeros(2 * 65535 + 1, dtype=np.int64)
value = 1
for i in range(65535):
    EXP[i] = EXP[i + 65535] = value
    value <<= 1
    value ^= MODULUS if value >> 16 else 0
LOG = np.zeros(65536, dtype=np.int64)
LOG[EXP[:65535]] = np.arange(65535)


def mul(a, b):
    return np.where((a == 0) | (b == 0), 0, EXP[LOG[a] + LOG[b]])


ALL = np.arange(65536)
BASIS = [1]  # e_0 = 1 and e_u^2 + e_u = e_(u-1)
for _ in range(15):
    BASIS.append(int(np.flatnonzero(mul(ALL, ALL) ^ ALL == BASIS[-1])[0]))


def span(index, coordinates):
    return sum_xor(np.where(index >> bit & 1, BASIS[u], 0) for bit, u in enumerate(coordinates))


def sum_xor(terms):
    total = 0
    for term in terms:
        total = total ^ term
    return total


def points(rng, t, samples, layout):
    """One point in each of t strata of 256 points; coordinates 15, 11 and 7 are 1, 0 and 0."""
    inner, outer = layout
    return [BASIS[15] ^ span(np.array(s), outer) ^ span(rng.integers(0, 256, samples), inner) for s in range(t)]


def dependent(vectors):
    """For each sample, whether the given vectors of at most 64 bits are linearly dependent."""
    vectors, found = list(vectors), False
    for i, v in enumerate(vectors):
        found = found | (v == 0)
        low = v & (~v + np.uint64(1))
        for j in range(i + 1, len(vectors)):
            vectors[j] = vectors[j] ^ np.where(vectors[j] & low, v, np.uint64(0))
    return found


def refuses(xs):
    product = [np.ones_like(xs[0])]  # coefficients, from the constant term up
    for x in xs:
        product = [mul(x, product[0])] + [low ^ mul(x, high) for low, high in zip(product, product[1:])] + [product[-1]]
    t = len(xs)
    return dependent(sum_xor(product[j - k].astype(np.uint64) << np.uint64(16 * k)
                             for k in range(32 - t) if 0 <= j - k <= t) for j in range(32))


def refuses_directly(xs):
    """The test as the prover runs it: the rank of the map from 480 bits to 16 t."""
    rows, power = [], [1] * len(xs)
    for _ in range(32):
        rows += [sum(int(mul(BASIS[u], p)) << 16 * i for i, p in enumerate(power)) for u in range(15)]
        power = [int(mul(p, x)) for p, x in zip(power, xs)]
    rank = 0
    while rows:
        pivot = rows.pop()
        if pivot:
            rank += 1
            rows = [r ^ pivot if r & pivot & -pivot else r for r in rows]
    return rank < 16 * len(xs)


LAYOUTS = {"low coordinates inside a stratum": ((0, 1, 2, 3, 4, 5, 6, 8), (9, 10, 12, 13, 14)),
           "high coordinates inside a stratum": ((5, 6, 8, 9, 10, 12, 13, 14), (0, 1, 2, 3, 4))}
rng = np.random.default_rng(1)
xs = points(rng, 30, 40, LAYOUTS["low coordinates inside a stratum"])
short = refuses(xs)
agree = sum(refuses_directly([int(x[i]) for x in xs]) == short[i] for i in range(40))
print(f"the two forms of the test agree on {agree} of 40 samples at t = 30, of which {short.sum()} are refused")
for t, samples in ((30, 10 ** 5), (29, 4 * 10 ** 6)):
    independent = np.prod([1 - 2.0 ** (i - 16 * (32 - t)) for i in range(32)])
    for name, layout in LAYOUTS.items():
        count = sum(int(refuses(points(rng, t, 10 ** 5, layout)).sum()) for _ in range(samples // 10 ** 5))
        print(f"t = {t}, {name}: {count} of {samples} refused; {samples * (1 - independent):.0f} for a random map")
print("estimate, log2:", *(f"t = {t}: {32 - 16 * (32 - t)};" for t in (23, 25, 26, 27)))
