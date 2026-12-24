"""Boolean circuits that count their gates while they run.

A wire is an integer that holds one bit for each of several test inputs, called lanes,
or one of the constants True and False, which cost nothing. The gates that a circuit
uses depend only on which wires are constant, so one run gives its size.
"""

from collections import defaultdict

KARATSUBA_FROM = 14  # shorter integers are multiplied bit by bit


class Circuit:
    def __init__(self, lanes, hints=None):
        self.lanes, self.ones = lanes, (1 << lanes) - 1
        self.ands = self.xors = 0
        self.accepts = self.ones  # the lanes in which every requirement holds
        self.hints = hints  # replaces the honest prover in exhaustive tests

    # ---- wires

    def input(self, values, n):
        """n wires that hold one integer per lane, least significant bit first."""
        return [sum((x >> i & 1) << lane for lane, x in enumerate(values)) for i in range(n)]

    def words(self, values, n):
        """Wires that hold the same n-bit words in every lane."""
        return [self.input([x] * self.lanes, n) for x in values]

    def hint(self, n, honest):
        """n wires that the prover supplies. honest() gives its value in each lane."""
        return self.hints(n) if self.hints else self.input(honest(), n)

    def raw(self, a):
        return self.ones if a is True else int(a)

    def read(self, bits):
        return [sum((self.raw(b) >> lane & 1) << i for i, b in enumerate(bits)) for lane in range(self.lanes)]

    def inv(self, a):
        return not a if isinstance(a, bool) else a ^ self.ones

    def xor(self, a, b):
        if isinstance(a, bool):
            a, b = b, a
        if isinstance(b, bool):
            return self.inv(a) if b else a
        self.xors += 1
        return a ^ b

    def and_(self, a, b):
        if isinstance(a, bool):
            a, b = b, a
        if isinstance(b, bool):
            return a if b else False
        self.ands += 1
        return a & b

    def require_equal(self, xs, ys):
        for a, b in zip(xs, ys, strict=True):
            self.accepts &= ~(self.raw(a) ^ self.raw(b))

    def xor_all(self, xs, ys):
        n = max(len(xs), len(ys))
        return [self.xor(a, b) for a, b in zip(pad(xs, n), pad(ys, n))]

    def select(self, bit, if0, if1):
        return [self.xor(a, self.and_(bit, self.xor(a, b))) for a, b in zip(if0, if1)]

    # ---- integers

    def total(self, *terms, const=0):
        """The sum of terms (x, shift, sign), where x is a list of bits or a Sum."""
        out = Sum(const)
        for x, shift, sign in terms:
            if not isinstance(x, Sum):
                x = Sum(0, {i: [b] for i, b in enumerate(x)})
            out.const += sign * x.const << shift
            for i, column in x.columns.items():
                for b in column:
                    if isinstance(b, bool):
                        out.const += sign * b << i + shift
                    elif sign > 0:
                        out.columns[i + shift].append(b)
                    else:  # -b = (1 - b) - 1
                        out.columns[i + shift].append(self.inv(b))
                        out.const -= 1 << i + shift
        return out

    def value(self, s):
        """The integer that a Sum stands for, in each lane."""
        return [
            s.const + sum((b >> lane & 1) << i for i, column in s.columns.items() for b in column)
            for lane in range(self.lanes)
        ]

    def resolve(self, s, width):
        """The bits of a Sum modulo 2^width. Each full or half adder takes one AND gate."""
        bits, carries = [], []
        for i in range(width):
            column = [True] * (s.const >> i & 1) + s.columns.get(i, []) + carries
            carries = []
            while len(column) > 1:
                a, b = column.pop(), column.pop()
                if i == width - 1:
                    column.append(self.xor(a, b))
                elif column:
                    c = column.pop()
                    ac = self.xor(a, c)
                    carries.append(self.xor(self.and_(ac, self.xor(b, c)), c))
                    column.append(self.xor(ac, b))
                else:
                    carries.append(self.and_(a, b))
                    column.append(self.xor(a, b))
            bits.append(column[0] if column else False)
        return bits

    def add(self, x, y):
        """Addition of two words, modulo 2 to their length."""
        return self.resolve(self.total((x, 0, 1), (y, 0, 1)), len(x))

    def product(self, a, b, width=None):
        """The product of two unsigned integers, as a Sum that is right modulo 2^width."""
        if width is not None:
            a, b = a[:width], b[:width]
            if len(a) + len(b) <= width:
                width = None
        if len(a) < len(b):
            a, b = b, a
        if len(b) < KARATSUBA_FROM:
            out = Sum(0)
            for i, x in enumerate(a):
                for j, y in enumerate(b):
                    if width is None or i + j < width:
                        out.columns[i + j].append(self.and_(x, y))
            return self.total((out, 0, 1))
        left = lambda shift: None if width is None else width - shift
        if 2 * len(a) >= 3 * len(b):  # cut the longer factor into pieces
            n = len(b)
            return self.total(*[(self.product(a[i : i + n], b, left(i)), i, 1) for i in range(0, len(a), n)])
        h = len(a) // 2
        a0, a1, b0, b1 = a[:h], a[h:], b[:h], b[h:]
        if width is not None:
            return self.total(
                *[
                    (self.product(x, y, left(s)), s, 1)
                    for x, y, s in ((a0, b0, 0), (a0, b1, h), (a1, b0, h), (a1, b1, 2 * h))
                    if s < width
                ]
            )
        low = self.resolve(self.product(a0, b0), 2 * h)
        high = self.resolve(self.product(a1, b1), len(a1) + len(b1))
        both = [
            self.resolve(self.total((x0, 0, 1), (x1, 0, 1)), max(len(x0), len(x1)) + 1)
            for x0, x1 in ((a0, a1), (b0, b1))
        ]
        return self.total((low, 0, 1), (high, 2 * h, 1), (self.product(*both), h, 1), (low, h, -1), (high, h, -1))

    def require_congruent(self, s, bound, rest, prime):
        """Require s = rest modulo prime = 2^k - c, given 0 <= s <= bound and k bits of rest.

        The prover supplies a quotient q, and the circuit checks s + c q = rest + 2^k q.
        Both sides are below 2^width for every q, so the check holds over the integers.
        """
        k = prime.bit_length()
        c = (1 << k) - prime
        width = next(w for w in range(k + 1, 4 * k) if bound + c * ((1 << w - k) - 1) < 1 << w)
        q = self.hint(width - k, lambda: [max(x - r, 0) // prime for x, r in zip(self.value(s), self.read(rest))])
        s = self.total((s, 0, 1), *[(q, i, d) for i, d in signed_digits(c)])
        self.require_equal(self.resolve(s, width), pad(rest, k) + q)

    def reduce(self, s, bound, prime):
        """k bits, supplied by the prover, that are congruent to s."""
        t = self.hint(prime.bit_length(), lambda: [x % prime for x in self.value(s)])
        self.require_congruent(s, bound, t, prime)
        return t

    # ---- binary fields

    def polynomial_product(self, a, b):
        """Karatsuba's product of polynomials over GF(2) with len(a) = len(b) coefficients."""
        n = len(a)
        if n == 1:
            return [self.and_(a[0], b[0])]
        if n == 3:  # six products
            d = [self.and_(x, y) for x, y in zip(a, b)]
            cross = lambda i, j: self.xor(self.and_(self.xor(a[i], a[j]), self.xor(b[i], b[j])), self.xor(d[i], d[j]))
            return [d[0], cross(0, 1), self.xor(cross(0, 2), d[1]), cross(1, 2), d[2]]
        h = n // 2
        assert n == 2 * h
        low = self.polynomial_product(a[:h], b[:h])
        high = self.polynomial_product(a[h:], b[h:])
        mid = self.polynomial_product(self.xor_all(a[:h], a[h:]), self.xor_all(b[:h], b[h:]))
        mid = self.xor_all(mid, self.xor_all(low, high))
        return self.xor_all(low + [False] + high, [False] * h + mid)

    def polynomial_reduce(self, p, modulus):
        n = modulus.bit_length() - 1
        taps = [i for i in range(n) if modulus >> i & 1]
        p = list(p)
        for i in range(len(p) - 1, n - 1, -1):
            for t in taps:
                p[i - n + t] = self.xor(p[i - n + t], p[i])
        return p[:n]

    def field_product(self, a, b, modulus):
        return self.polynomial_reduce(self.polynomial_product(a, b), modulus)

    def field_square(self, a, modulus):
        return self.polynomial_reduce([b for x in a for b in (x, False)], modulus)


class Sum:
    """An integer as a constant plus columns of bits that have not been added yet."""

    def __init__(self, const, columns=()):
        self.const, self.columns = const, defaultdict(list, columns)


def pad(bits, n):
    return list(bits) + [False] * (n - len(bits))


def constant(x, n):
    return [bool(x >> i & 1) for i in range(n)]


def signed_digits(c):
    """c as few terms (i, +1 or -1), each standing for a multiple of 2^i."""
    out, i = [], 0
    while c:
        if c & 1:
            out.append((i, 2 - c % 4))
            c -= 2 - c % 4
        c, i = c >> 1, i + 1
    return out
