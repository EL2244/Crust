"""Fields, codes and a list decoder for the toy of the batch proof. F_p has 31 bits, and E = F_p[x]/(x^4 - 11)."""
import functools

import numpy as np

p, NU, GEN = 2013265921, 11, 31
MIX = np.array([[(NU if i + j > 3 else 1) * ((i + j) % 4 == k) for k in range(4)] for i in range(4) for j in range(4)], np.int64)


class E:
    """An element of E."""

    __slots__ = ("c",)

    def __init__(a, c=0): a.c = tuple(int(x) % p for x in c) if isinstance(c, (tuple, list, np.ndarray)) else (int(c) % p, 0, 0, 0)
    def __add__(a, b): b = e(b).c; return E((a.c[0] + b[0], a.c[1] + b[1], a.c[2] + b[2], a.c[3] + b[3]))
    def __neg__(a): return E((-a.c[0], -a.c[1], -a.c[2], -a.c[3]))
    def __sub__(a, b): return a + -e(b)
    def __rsub__(a, b): return -a + b
    def __mul__(a, b):
        if not isinstance(b, E):
            return E([x * int(b) for x in a.c])
        (a0, a1, a2, a3), (b0, b1, b2, b3) = a.c, b.c
        return E((a0 * b0 + NU * (a1 * b3 + a2 * b2 + a3 * b1), a0 * b1 + a1 * b0 + NU * (a2 * b3 + a3 * b2),
                  a0 * b2 + a1 * b1 + a2 * b0 + NU * a3 * b3, a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0))
    __radd__, __rmul__ = __add__, __mul__
    def __pow__(a, n):
        out = E(1)
        while n:
            out, a, n = out * a if n & 1 else out, a * a, n >> 1
        return out
    def inv(a):
        b = a * E((a.c[0], -a.c[1], a.c[2], -a.c[3]))                 # lies in F_p[x^2]
        n = (b.c[0] * b.c[0] - NU * b.c[2] * b.c[2]) % p
        return E((a.c[0], -a.c[1], a.c[2], -a.c[3])) * E((b.c[0], 0, -b.c[2], 0)) * pow(n, p - 2, p)
    def __truediv__(a, b): return a * e(b).inv()
    def __eq__(a, b): return a.c == e(b).c
    def __hash__(a): return hash(a.c)
    def __bool__(a): return any(a.c)
    @property
    def v(a): return np.array(a.c, np.int64)


def e(x): return x if isinstance(x, E) else E(x)
def arr(xs): return np.array([e(x).c for x in xs], np.int64).reshape(-1, 4)
def lift(v): return np.stack([np.asarray(v, np.int64) % p] + [np.zeros(np.shape(v), np.int64)] * 3, -1)


def mul(a, b):
    """The product of arrays over E, with the coordinates on the last axis. An element or an integer is spread."""
    if isinstance(b, (int, np.integer)):
        return a % p * (int(b) % p) % p
    a, b = (a.v if isinstance(a, E) else a % p), (b.v if isinstance(b, E) else b % p)
    t = a[..., :, None] * b[..., None, :] % p
    return t.reshape(t.shape[:-2] + (16,)) @ MIX % p


def scale(a, v): return a * (np.asarray(v, np.int64)[..., None] % p) % p      # E times F_p, place by place
def total(a): return E(a.reshape(-1, 4).sum(0))
def dot(a, b): return total(mul(a, b))
def fdot(a, v): return total(scale(a, v))


def tensor(pairs, first=1):
    """The table of products of the factors at 0 and at 1, with bit 0 as the lowest."""
    out = e(first).v[None]
    for a, b in pairs:
        out = np.concatenate([mul(out, e(a)), mul(out, e(b))])
    return out


def eq_table(r, first=1): return tensor([(1 - x, x) for x in r], first)
def power_pairs(z, bits): return [(E(1), e(z) ** (1 << i)) for i in range(bits)]
def powers(z, count, first=1): return tensor(power_pairs(z, max(count - 1, 0).bit_length()), first)[:count]
def fold(t, r): h = len(t) // 2; return (t[:h] + mul((t[h:] - t[:h]) % p, r)) % p


def eq(a, b):
    out = E(1)
    for x, y in zip(a, b, strict=True):
        out = out * (x * y + (1 - x) * (1 - e(y)))
    return out


@functools.cache
def interp(n):
    """The matrix from values at 0..n-1 to coefficients."""
    return solve(np.array([[pow(i, j, p) for j in range(n)] for i in range(n)]), np.eye(n, dtype=np.int64))[0]


def coefficients(values): return [E(r) for r in matmul(interp(len(values)), arr(values))]


def matmul(a, b):
    a, b = np.asarray(a, np.int64) % p, np.asarray(b, np.int64) % p
    return ((a >> 16) @ b % p * 65536 + (a & 65535) @ b) % p if a.shape[-1] <= 1 << 15 else None


def solve(a, b):
    """One solution x of a x = b over F_p and a basis of the kernel as columns, or None if there is none."""
    a, b = np.asarray(a, np.int64) % p, np.asarray(b, np.int64).reshape(len(a), -1) % p
    m, n, piv, r = np.concatenate([a, b], 1), a.shape[1], [], 0
    for c in range(n):
        rows = np.nonzero(m[r:, c])[0] if r < len(m) else []
        if len(rows):
            m[[r, r + rows[0]]] = m[[r + rows[0], r]]
            m[r] = m[r] * pow(int(m[r, c]), p - 2, p) % p
            f = m[:, c].copy()
            f[r] = 0
            m = (m - f[:, None] * m[r]) % p
            piv.append(c)
            r += 1
    if m[r:, n:].any():
        return None
    x, free = np.zeros((n, b.shape[1]), np.int64), [c for c in range(n) if c not in piv]
    x[piv] = m[:r, n:]
    k = np.zeros((n, len(free)), np.int64)
    k[free, range(len(free))] = 1
    k[piv] = -m[:r, free] % p
    return x, k


def root(k): return pow(GEN, (p - 1) >> k, p)


@functools.cache
def points(length, rate):
    """Point 2^length s + i is w^(s + 2^rate rev(i))."""
    w, rev = root(length + rate), [int(format(i, "0%db" % length)[::-1], 2) for i in range(1 << length)]
    return np.array([pow(w, s + (r << rate), p) for s in range(1 << rate) for r in rev], np.int64)


def vandermonde(xs, count):
    out = np.ones((len(xs), count), np.int64)
    for j in range(1, count):
        out[:, j] = out[:, j - 1] * xs % p
    return out


@functools.cache
def code(length, rate, count): return vandermonde(points(length, rate), count)


def encode(length, rate, columns):
    """The values of columns of coefficients at all points: one row for each point."""
    out = np.zeros((1 << length + rate, len(columns)), np.int64)
    for n in {len(c) for c in columns}:
        at = [i for i, c in enumerate(columns) if len(c) == n]
        out[:, at] = matmul(code(length, rate, n), np.stack([columns[i] for i in at], 1))
    return out


def horner(v, xs): return matmul(vandermonde(np.atleast_1d(xs), len(v)), v)


def roots_of(f):
    """The roots in F_p of a polynomial of low degree, given by its coefficients."""
    def trim(a):
        while a and a[-1] == 0:
            a = a[:-1]
        return a
    def mod(a, b):
        a, i = a[:], pow(b[-1], p - 2, p)
        while len(a) >= len(b):
            q = a[-1] * i % p
            a = [(x - q * y) % p for x, y in zip(a, [0] * (len(a) - len(b)) + b)][:-1]
        return trim(a)
    def times(a, b, m):
        out = [0] * (len(a) + len(b))
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i + j] = (out[i + j] + x * y) % p
        return mod(trim(out), m)
    def power(a, n, m):
        out = [1]
        while n:
            out, a, n = times(out, a, m) if n & 1 else out, times(a, a, m), n >> 1
        return out
    def gcd(a, b):
        while b:
            a, b = b, mod(a, b)
        return a
    def less(a, k):
        a = a + [0] * (k + 1 - len(a))
        return trim(a[:k] + [(a[k] - 1) % p] + a[k + 1:])
    def split(g, s):
        if len(g) <= 2:
            return [-g[0] * pow(g[1], p - 2, p) % p] if len(g) == 2 else []
        d = gcd(g, less(power([s, 1], (p - 1) // 2, g), 0))
        if len(d) in (0, 1, len(g)):
            return split(g, s + 1)
        found = split(d, s + 1)
        for r in found:
            q, c = [], 0
            for x in reversed(g):
                c = (x + c * r) % p
                q.append(c)
            g = q[-2::-1]
        return found + split(g, s + 1)
    f = trim([int(x) % p for x in f])
    return split(f if len(f) <= 2 else gcd(f, less(power([0, 1], p, f), 1)), 1)


def sudan(xs, ys, degree, agree):
    """All polynomials of at most this degree that meet at least agree of the points: Koetter's interpolation at multiplicity 1, then the search of Roth and Ruckenstein."""
    top = (agree - 1) // degree
    assert sum(agree - j * degree for j in range(top + 1)) > len(xs)
    g, lead, xp = np.zeros((top + 1, top + 1, agree + 1), np.int64), [j * degree for j in range(top + 1)], vandermonde(xs, agree + 1)
    g[range(top + 1), range(top + 1), 0] = 1
    for x, y, row in zip(xs.tolist(), ys.tolist(), xp):
        live = [j for j in range(top + 1) if lead[j] < agree]
        d = {j: sum(int(t) * pow(y, k, p) for k, t in enumerate((g[j] * row % p).sum(1) % p)) % p for j in live}
        hit = [j for j in live if d[j]]
        if hit:
            s = min(hit, key=lambda j: (lead[j], j))
            for j in hit:
                if j != s:
                    g[j] = (g[j] * d[s] - g[s] * d[j] % p) % p
            g[s] = (np.roll(g[s], 1, 1) - g[s] * x) % p
            lead[s] += 1
    q, out = g[min(range(top + 1), key=lambda j: lead[j])], []
    assert min(lead) < agree
    todo = [(np.pad(q, ((0, 0), (0, top * (degree + 1)))), [])]
    while todo:
        q, f = todo.pop()
        q = np.roll(q, -int(np.nonzero(q.any(0))[0][0]), 1)
        if len(f) > degree:
            out.append(np.array(f, np.int64))
            continue
        for c in roots_of(q[:, 0]):
            r = q.copy()
            for i in range(top):
                for j in range(top - 1, i - 1, -1):
                    r[j] = (r[j] + c * r[j + 1]) % p
            todo.append((np.stack([np.roll(r[j], j) for j in range(top + 1)]), f + [c]))
    return [f for f in out if (matmul(xp[:, :degree + 1], f[:, None])[:, 0] == ys).sum() >= agree]
