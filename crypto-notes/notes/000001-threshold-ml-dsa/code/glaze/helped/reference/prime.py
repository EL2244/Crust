"""Section 2 of specs/glaze-helped-dealt.md: the fields F_p and K, their bytes, and their values from streams."""
import numpy as np

from base import cut, le, num

p = 2**80 - 93


def residue(s):
    while (x := num(s.read(10))) >= p:
        pass
    return x


def residues(s, n): return [residue(s) for _ in range(n)]
def enc(values): return b"".join(le(int(v) % p, 10) for v in values)


def dec(data):
    values = [num(x) for x in cut(data, 10)]
    assert len(data) % 10 == 0 and all(v < p for v in values)
    return values


def array(values):
    """An array of exact integers."""
    return np.array(values, dtype=object)


def times(M, x):
    """The product modulo p of a matrix M of small integers and an array x of residues, on limbs of 20 bits."""
    M, x = np.asarray(M, np.int64), x % p
    assert int(np.abs(M).sum(axis=-1).max()) < 2**43
    return sum((M @ (x >> b & 2**20 - 1).astype(np.int64)).astype(object) << b for b in range(0, 80, 20)) % p


def weights(points, at=0):
    """The Lagrange weights of the points in interpolation at the value at."""
    out = []
    for x in points:
        n = d = 1
        for y in points:
            if y != x:
                n, d = n * (at - y) % p, d * (x - y) % p
        out.append(n * pow(d, -1, p) % p)
    return out


class K:
    """An element a + bX + cX^2 with X^3 = 3. The three parts may be arrays of one shape, which then hold many elements."""
    __array_ufunc__ = None

    def __init__(s, a=0, b=None, c=None): s.c = (a % p, 0 * a if b is None else b % p, 0 * a if c is None else c % p)
    def __add__(s, t): return K(*(x + y for x, y in zip(s.c, K.of(t).c)))
    def __sub__(s, t): return K(*(x - y for x, y in zip(s.c, K.of(t).c)))
    def __rsub__(s, t): return K.of(t) - s
    def __neg__(s): return K(*(-x for x in s.c))
    def __getitem__(s, i): return K(*(x[i] for x in s.c))
    def __len__(s): return len(s.c[0])
    def __eq__(s, t): return all(np.all(x == y) for x, y in zip(s.c, K.of(t).c))
    def __repr__(s): return f"K{s.c}"

    def __mul__(s, t):
        if not isinstance(t, K):
            return K(*(x * t for x in s.c))
        (a, b, c), (d, e, f) = s.c, t.c
        return K(a * d + 3 * (b * f + c * e), a * e + b * d + 3 * c * f, a * f + b * e + c * d)

    __radd__, __rmul__, __hash__ = __add__, __mul__, None

    def sum(s): return K(*(x.sum(axis=0) for x in s.c))
    def __bytes__(s): return enc(np.stack([array(x) for x in s.c], axis=-1).ravel())

    @staticmethod
    def of(x): return x if isinstance(x, K) else K(x)

    @staticmethod
    def read(s): return K(*residues(s, 3))

    @staticmethod
    def rows(x):
        """Elements from an array of residues, three rows for each."""
        x = array(x)
        return K(x[0::3], x[1::3], x[2::3])

    @staticmethod
    def many(s, n): return K.rows(residues(s, 3 * n))

    @staticmethod
    def dec(data): return K.rows(dec(data))

    @staticmethod
    def join(parts):
        """The parts one after the other along the first axis."""
        return K(*(np.concatenate([K.of(x).c[n] for x in parts]) for n in range(3)))
