"""The field F = R/gR, of order p or p^2. A word is a + b theta; its digits are a and b, and b = 0 if N = p."""
import numpy as np

from core import adjugate, ints, times_x, uniform


class Word:
    __slots__ = ('F', 'a', 'b')

    def __init__(self, F, a, b=0):
        self.F, self.a, self.b = F, a % F.p, b % F.p

    def __add__(self, o):
        o = self.F(o)
        return Word(self.F, self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        o = self.F(o)
        return Word(self.F, self.a - o.a, self.b - o.b)

    def __mul__(self, o):
        o = self.F(o)
        return Word(self.F, self.a * o.a + self.F.theta2 * self.b * o.b, self.a * o.b + self.b * o.a)

    def __truediv__(self, o):
        o = self.F(o)
        return self * Word(self.F, o.a, -o.b) * pow(o.a * o.a - self.F.theta2 * o.b * o.b, -1, self.F.p)

    def __neg__(self):
        return Word(self.F, -self.a, -self.b)

    def __rsub__(self, o):
        return -self + o

    def __rtruediv__(self, o):
        return self.F(o) / self

    def __eq__(self, o):
        o = self.F(o)
        return (self.a, self.b) == (o.a, o.b)

    def __int__(self):
        """The encoding of the word as an integer in [0, N)."""
        return self.a + self.F.p * self.b

    def __deepcopy__(self, memo):
        return self

    __radd__, __rmul__, __hash__ = __add__, __mul__, None


class Field:
    def __init__(self, terms, d):
        self.terms, self.d = terms, d
        self.g = ints([terms.get(i, 0) for i in range(d)])
        self.N, adj = adjugate(self.g.tolist())
        self.adj = np.array(adj, dtype=object)
        # If g is a polynomial in X^2, theta is the image of X and theta^2 lies in the prime field.
        self.degree = 1 if any(i % 2 for i in terms) else 2
        self.p, sub = adjugate(self.g.tolist()[::self.degree])
        root = -sub[-1] * pow(sub[0], -1, self.p) % self.p
        self.theta2 = root if self.degree == 2 else 0
        self.powers = np.array([pow(root, i, self.p) for i in range(d // self.degree)], dtype=object)
        self.theta = Word(self, 0, 1) if self.degree == 2 else None
        assert self.p ** self.degree == self.N and self.phi(self.g) == 0

    def __call__(self, x):
        """Integers are read in the prime field."""
        return x if isinstance(x, Word) else Word(self, x)

    def decode(self, x):
        return Word(self, *divmod(x, self.p)[::-1])

    def phi(self, x):
        x = x.astype(object)
        return Word(self, *(int(x[i::self.degree] @ self.powers) for i in range(self.degree)))

    def times_g(self, x):
        return sum(c * times_x(x, i) for i, c in self.terms.items())

    def rep(self, r):
        """The short representative r - g round(r / g)."""
        y = r.a * self.adj + (r.b * times_x(self.adj, 1) if r.b else 0)
        return ints(self.times_g(y - (2 * y + self.N) // (2 * self.N) * self.N) // self.N)

    def words(self, state, count):
        return [self.decode(x) for x in uniform(state, self.N, count)]

    def digits(self, state, count):
        return [Word(self, x) for x in uniform(state, self.p, count)]

    def digit_form(self, b):
        """The multiplier lambda such that digit b of mu is the trace of lambda mu."""
        return 1 / (2 * self.theta) if b else self(1) / 2

    def trace(self, x):
        return Word(self, self.degree * x.a)
