"""Prices and recodings shared by the counts. A price is a number of field multiplications, squarings included."""
import os, re
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..")
from recoder import CURVES, width
import recoder

HALF_BITS = {"p384": 192, "p521": 260}                      # G' = [2^h]G


def cost(name):
    """Multiplications on the cost line of a formula of the catalogue; D, a sum of two products, counts as two."""
    text = open(os.path.join(ROOT, "formulas", "catalogue", name + ".formula")).read()
    return sum(int(x) * (1 + (k == "D")) for x, k in re.findall(r"(\d+)([MSD])\b", re.search(r"^cost\s+(.*)$", text, re.M).group(1)))


# In tangent coordinates an addition gives the next tangent, and the doubling before it does not have to.
DOUBLE = cost("doubling/dbl-tangent-4m4s")
CHAIN = cost("addition/madd-neg-tangent-half-10m3s") + cost("doubling/dbl-tangent-last-3m3s") - DOUBLE
TRIPLE = cost("doubling/tpl-jac-7m7s")
# Affine, with a shared inversion at three multiplications for each inverted value.
SUM, BOTH, TWICE = 3 + 3, 3 + cost("public/sum-diff-affine"), 3 + 4
INVERSION = 78                                              # scalar code, chapter 3
# The doubling in seven has more sums, which are cheap on P-521 only (chapter 2). Its addition takes 11 too.
DOUBLING = {"p384": DOUBLE, "p521": cost("doubling/dbl-tangent-uvf-4m3s")}
ROOT_COST = {"p384": 381 + 13, "p521": 519}
JOINT_TABLE = cost("public/joint-table-with-roots")
assert (DOUBLE, DOUBLING["p521"], CHAIN, cost("addition/madd-tangent-neg-7m4s"), TRIPLE, BOTH, JOINT_TABLE) == (8, 7, 11, 11, 14, 9, 139)


def value(digits):
    return sum(d << p for p, d in digits)


def booth(k, w):
    """Sliding windows from the low end."""
    d = recoder.booth(k, w)
    assert value(d) == k
    return d


def digit(k, p, q):
    """The odd digit of k from position p to the next position q."""
    return (k >> p | 1) - ((k >> q | 1) << q - p)


def at_places(k, places):
    return [(p, digit(k, p, q)) for p, q in zip(places, places[1:])] + [(places[-1], k >> places[-1] | 1)]


def cheapest_places(ks, entries, price):
    """Positions shared by the numbers ks, whose lowest set bits agree, at the least sum of price(p); k takes odd multiples from a table of so many entries."""
    start, top = (ks[0] & -ks[0]).bit_length() - 1, max(abs(k) for k in ks).bit_length()
    best, after = {}, {}
    for p in range(top, start - 1, -1):
        if all(abs(k >> p | 1) < 2 * e for k, e in zip(ks, entries)):
            best[p], after[p] = price(p), None
        else:
            q = min((q for q in range(p + 1, min(p + 40, top) + 1) if all(abs(digit(k, p, q)) < 2 * e for k, e in zip(ks, entries))), key=best.get)
            best[p], after[p] = price(p) + best[q], q
    places = [start]
    while after[places[-1]] is not None:
        places.append(after[places[-1]])
    for k, e in zip(ks, entries):
        d = at_places(k, places)
        assert value(d) == k and all(x % 2 and abs(x) < 2 * e for _, x in d)
    return places


def joint(u, v):
    """Positions of the digits (i, j) in -3..3, not both even; the rule of figures/src/08-columns.py."""
    d, p, U, V = {}, 0, u, v
    near = lambda x: (x + 4) % 8 - 4
    odd = lambda x: next(t for t in (1, -1, 3, -3) if (x - t) % 8 == 4)
    while u or v:
        if (u | v) & 1:
            i, j = near(u), near(v)
            if i == -4: i, j = 0, odd(v)
            elif j == -4: i, j = odd(u), 0
            d[p] = (i, j); u -= i; v -= j
        u >>= 1; v >>= 1; p += 1
    assert sum(i << p for p, (i, j) in d.items()) == U and sum(j << p for p, (i, j) in d.items()) == V
    return sorted(d)


def halfway(c, k):
    """The two pairs (u, v) with u = v k (mod n) at which Euclid's algorithm passes the root of n."""
    (a, s), (b, t) = (c.n, 0), (k, 1)
    while b * b > c.n:
        q = a // b
        (a, s), (b, t) = (b, t), (a - q * b, s - q * t)
    return a, s, b, t


def half_size(c, rnd):
    """|u|, v and the odd scalar of G of a check with half-size scalars."""
    u, v = halfway(c, rnd.randrange(1, c.n))[2:]
    w = rnd.randrange(1, c.n)
    return u, abs(v), w if w & 1 else c.n - w


def mean(rows):
    return [sum(col) / len(rows) for col in zip(*rows)]
