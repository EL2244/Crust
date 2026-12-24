"""The field and the rounds shared by the small copies of the four inner protocols.

The toys replace the fields of Section 2 by F = GF(256), K = GF(16) and B = GF(4).
A Claim follows the verifier's value v through the rounds of Section 2, and plays
the prover: honest while the claim is true, and a greedy cheater once it is false.

The toys reach draw and lie through the module (gf.draw, gf.lie), so that
degenerate_coins.py can replace them.
"""

import functools
import random

# Logarithms to the base 3, modulo the AES polynomial 0x11b.
EXP = [0] * 510
LOG = [0] * 256
_x = 1
for _i in range(255):
    EXP[_i] = EXP[_i + 255] = _x
    LOG[_x] = _i
    _x ^= (_x << 1) ^ (0x11B if _x & 128 else 0)
    _x &= 255


def mul(*factors):
    total = 0
    for u in factors:
        if not u:
            return 0
        total += LOG[u]
    return EXP[total % 255]


def inv(a):
    """The inverse of a nonzero a. It returns 1 at a = 0."""
    return EXP[255 - LOG[a]]


def power(a, n):
    if n == 0:
        return 1
    return EXP[LOG[a] * n % 255] if a else 0


def xor_sum(values):
    total = 0
    for u in values:
        total ^= u
    return total


def inner(*tables):
    """The sum, over positions, of the product of the tables' entries."""
    return xor_sum(mul(*entries) for entries in zip(*tables))


# The Cantor basis: beta_0 = 1 and beta_i^2 + beta_i = beta_(i-1).
CANTOR = [1]
for _i in range(7):
    CANTOR.append(next(b for b in range(256) if mul(b, b) ^ b == CANTOR[-1]))


def omega(a):
    """Point number a."""
    return xor_sum(CANTOR[i] for i in range(8) if a >> i & 1)


def eq(r, index):
    """eq(r, index), with r[j] on bit j of the index."""
    return mul(1, *[1 ^ u ^ (index >> j & 1) for j, u in enumerate(r)])


def draw():
    """A uniform element of F."""
    return random.randrange(256)


# Polynomials are lists of coefficients, lowest first.


def poly_mul(a, b):
    product = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, w in enumerate(b):
            product[i + j] ^= mul(u, w)
    return product


def poly_eval(h, y):
    value = 0
    for c in reversed(h):
        value = mul(value, y) ^ c
    return value


@functools.lru_cache(None)
def lagrange_basis(points):
    basis = []
    for a in points:
        numerator, denominator = [1], 1
        for b in points:
            if a != b:
                numerator = poly_mul(numerator, [b, 1])
                denominator = mul(denominator, a ^ b)
        basis.append([mul(c, inv(denominator)) for c in numerator])
    return basis


def coefficients(function, degree):
    """Interpolate function, and test at one more random point that the degree is right."""
    points = tuple(range(1, degree + 2))
    values = [function(a) for a in points]
    basis = lagrange_basis(points)
    h = [xor_sum(mul(values[i], p[k]) for i, p in enumerate(basis)) for k in range(degree + 1)]
    t = random.randrange(degree + 2, 256)
    assert poly_eval(h, t) == function(t), 'degree'
    return h


def lie(degree, functional, defect):
    """The cheater's error: a polynomial with as many distinct nonzero roots as its
    degree, on which the linear map with functional[i] = L(Y^i) takes the value defect."""
    while True:
        p = [1]
        for root in random.sample(range(1, 256), degree):
            p = poly_mul(p, [root, 1])
        value = inner(p, functional)
        if value:
            return [mul(c, defect, inv(value)) for c in p]


def radix_constants(m):
    """The constants a_j of a radix round on m points: nonzero, with sum 1."""
    if m & 1:
        return [1] * m
    return [1] * (m - 2) + [omega(2), omega(3)]


def lagrange_at(m, y):
    """L_j(y) for the points omega(j), j < m."""
    return [poly_eval(p, y) for p in lagrange_basis(tuple(omega(j) for j in range(m)))]


def radix_public(m, y):
    """L_j(y) / a_j, the weights that fold the public table of a radix round."""
    return [mul(c, inv(a)) for c, a in zip(lagrange_at(m, y), radix_constants(m))]


def fold(table, weights):
    """Fold the top digit of a table's index by the given weights."""
    size = len(table) // len(weights)
    return [xor_sum(mul(c, table[d * size + i]) for d, c in enumerate(weights)) for i in range(size)]


class Rejected(Exception):
    """The verifier refuses a challenge, or the prover gives up."""


class Claim:
    """The verifier's side of a claim, as move (Z) holds it.

    value is the public part and weights[i] the weight on pad i. pads[i] is the
    committed pad, next_pad the first unused one, and degrees lists the degrees of
    the rounds so far. A sent value is a pair (what was sent, its pad or None).
    """

    def __init__(self, pads=None):
        self.value = 0
        self.weights = {}
        self.next_pad = 0
        self.pads = pads
        self.degrees = []
        self.padding = pads is not None

    def read(self):
        """The value with the pads read from the table."""
        return self.value ^ xor_sum(mul(c, self.pads[i]) for i, c in self.weights.items())

    def scale(self, k):
        self.value = mul(self.value, k)
        self.weights = {i: mul(c, k) for i, c in self.weights.items()}

    def send(self, x):
        if not self.padding:
            return x, None
        self.next_pad += 1
        return x ^ self.pads[self.next_pad - 1], self.next_pad - 1

    def add(self, k, sent):
        """Add k times a sent value."""
        public, pad = sent
        self.value ^= mul(k, public)
        if pad is not None:
            self.weights[pad] = self.weights.get(pad, 0) ^ k

    def interpolate(self, true_value, true_poly, degree, functional, implied, shift=0):
        """Move (I). Returns the challenge y.

        true_value is what the table gives the claim now, and true_poly(y) is y^shift
        times what it gives after the round. functional[i] = L(Y^i). The coefficient
        numbered implied has functional 1, so v fixes it and it is not sent.
        """
        h = coefficients(true_poly, degree)
        assert inner(h, functional) == true_value, 'lambda(g)'
        defect = self.read() ^ true_value
        if defect:
            h = [a ^ b for a, b in zip(h, lie(degree, functional, defect))]
        sent = [self.send(c) if i != implied else None for i, c in enumerate(h)]
        y = draw()
        self.degrees.append(degree)
        if shift and not y:
            raise Rejected
        unshift = power(inv(y), shift) if shift else 1
        self.scale(mul(power(y, implied), unshift))
        for i in range(degree + 1):
            if i != implied:
                self.add(mul(unshift, power(y, i) ^ mul(functional[i], power(y, implied))), sent[i])
        return y

    def eq_round(self, true_value, true_poly, r):
        return self.interpolate(true_value, true_poly, 2, [1, r, r], 0)

    def sum_round(self, true_value, true_poly, degree):
        return self.interpolate(true_value, true_poly, degree, [0] + [1] * degree, 1)

    def cross_round(self, true_value, true_poly):
        return self.interpolate(true_value, true_poly, 2, [0, 1, 0], 1)

    def radix_round(self, true_value, true_poly, m, tables):
        degree = tables * (m - 1)
        functional = [
            xor_sum(mul(a, power(omega(j), i)) for j, a in enumerate(radix_constants(m))) for i in range(degree + 1)
        ]
        return self.interpolate(true_value, true_poly, degree, functional, 0)


def pass_rate(run, count, *args):
    """How often run(*args) is accepted, beside the bound from its rounds' degrees.

    run returns (accepted, degrees). A rejected challenge counts as a failure.
    """
    passed, degrees = 0, []
    for _ in range(count):
        try:
            accepted, degrees = run(*args)
        except Rejected:
            continue
        passed += accepted
    survive = 1
    for d in degrees:
        survive *= 1 - d / 256
    return '%d/%d = %.3f (1-prod(1-d/q) = %.3f)' % (passed, count, passed / count, 1 - survive)
