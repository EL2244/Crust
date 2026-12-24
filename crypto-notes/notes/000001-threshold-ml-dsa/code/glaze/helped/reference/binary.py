"""Section 2 of specs/glaze-helped-dealt.md: the fields B and L, and the ring L (x) B of section 6.
A value of B is a number below 32. An element of L is an array of five words, where bit z of word c is the coefficient of y^c Z^z."""
import numpy as np
from numba import guvectorize

U = np.uint64


def _product(a, b):
    r = 0
    for c in range(4, -1, -1):
        r = (r << 1) ^ (0b100101 if r & 16 else 0) ^ (a if b >> c & 1 else 0)
    return r


MUL = np.array([[_product(a, b) for b in range(32)] for a in range(32)], np.uint8)
INV = np.argmax(MUL == 1, axis=1).astype(np.uint8)
THETA = (23, 25, 9, 22, 11)


def power(x, e): return 1 if e == 0 else int(MUL[x, power(x, e - 1)])


TR = np.array([power(x, 1) ^ power(x, 2) ^ power(x, 4) ^ power(x, 8) ^ power(x, 16) for x in range(32)], np.uint8)
assert all(TR[MUL[THETA[c], x]] == x >> c & 1 for c in range(5) for x in range(32))


def lagrange(points, at):
    """The weights in B of the points in interpolation at the point at."""
    out = []
    for x in points:
        w = 1
        for u in points:
            w = w if u == x else MUL[MUL[w, at ^ u], INV[x ^ u]]
        out.append(int(w))
    return out


def weights(T): return lagrange(range(1, T + 1), 0)


def add(x, axis=0): return np.bitwise_xor.reduce(np.asarray(x), axis=axis)


def planes(x):
    """Planes 0 to 4 of an array in B, on a new first axis."""
    return np.stack([np.asarray(x, np.uint8) >> c & 1 for c in range(5)])


def coefficients(x):
    """The elements of L whose coefficients of Z^0 to Z^50 lie on the last axis of x."""
    return add(np.moveaxis(planes(x), 0, -2).astype(U) << np.arange(51, dtype=U), -1)


def parse(data, clear=False):
    """The elements of L in a string of bytes, one in each row. The last bit of each is zero or is cleared."""
    b = np.unpackbits(np.frombuffer(data, np.uint8).reshape(-1, 32), axis=1, bitorder="little")
    assert clear or not b[:, 255].any()
    return add(b[:, :255].reshape(-1, 5, 51).astype(U) << np.arange(51, dtype=U), -1)


def read(s, count): return parse(s.read(32 * count), True)


def travel(x):
    b = (np.asarray(x, U).reshape(-1, 5, 1) >> np.arange(51, dtype=U) & U(1)).astype(np.uint8).reshape(-1, 255)
    return np.packbits(b, axis=1, bitorder="little").tobytes()


def node(m):
    """Values of B as elements of L."""
    return np.moveaxis(planes(m), 0, -1).astype(U)


@guvectorize(["void(uint64, uint64[:], uint64[:])"], "(),(c)->(c)")
def _scale(x, a, out):
    out[:] = 0
    for e in range(4, -1, -1):
        out[0], out[1], out[2], out[3], out[4] = out[4], out[0], out[1] ^ out[4], out[2], out[3]
        for c in range(5):
            out[c] ^= a[c] * (x >> U(e) & U(1))


def scale(x, a):
    """Values x of B times elements a of L."""
    return _scale(np.asarray(x, U), a)


@guvectorize(["void(uint64[:], uint64[:], uint64[:])"], "(c),(c)->(c)")
def mul(a, b, out):
    """The product in L: nine words for y^0 to y^8 by Horner's rule in Z, then reduced by y^5 = y^2 + 1."""
    r = np.zeros(9, U)
    for z in range(50, -1, -1):
        for c in range(9):
            r[c] = (r[c] << U(1) & U(2**51 - 1)) ^ (r[c] >> U(50)) * U(0b1001011)
        for e in range(5):
            bit = b[e] >> U(z) & U(1)
            for c in range(5):
                r[c + e] ^= a[c] * bit
    for c in range(8, 4, -1):
        r[c - 3] ^= r[c]
        r[c - 5] ^= r[c]
    out[:] = r[:5]


def lagrange_in_L(count, s):
    """The weights of the nodes 0 to count - 1 in interpolation at the element s of L."""
    out = []
    for x in range(count):
        w = node(1)
        for u in range(count):
            w = w if u == x else scale(INV[x ^ u], mul(w, s ^ node(u)))
        out.append(w)
    return np.array(out)


# An element of L (x) B has the shape (5, 5): row t is u_t.
def tensor(w, x):
    """w (x) x for elements w of L and values x of B."""
    return w[..., None, :] * node(x)[..., None]


def tensor_sum(w, x):
    """The sum of w (x) x over two lists."""
    return np.array([add(w[p == 1]) for p in planes(x)])


def flip(u): return np.swapaxes(u, -1, -2)


def trace_of_product(x, u, v):
    """T(x u v) for a value x of B on the right factor: the sum of Tr(x y^(t + r)) u_t v_r."""
    form = np.array([[TR[MUL[x, power(2, t + r)]] for r in range(5)] for t in range(5)], U)
    return add(mul(u, add(form[..., None] * v[..., None, :, :], -2)), -2)
