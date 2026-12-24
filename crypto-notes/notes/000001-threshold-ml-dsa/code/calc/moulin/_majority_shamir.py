"""Small tools that the programs of this folder share: fields, Shamir sharing, masks.

Nothing here is fast or constant time. It serves toy runs with the real moduli and short vectors.
"""
import hashlib

q = 8380417
P = 240 * q * 2**13 + 1
# Extension fields: F_P[Z]/(Z^4 - 7) and F_q[Z]/(Z^8 - 5). An element is a list of coefficients.
EXT = {P: (4, 7), q: (8, 5)}


def inv(a, m):
    return pow(a % m, -1, m)


def weight(points, i, x, m):
    """Lagrange weight of point i, for the value at x."""
    w = 1
    for j in points:
        if j != i:
            w = w * (x - j) * inv(i - j, m) % m
    return w


def at(values, x, m):
    """Value at x of the polynomial through the scalar values {point: value}."""
    return sum(v * weight(values, i, x, m) for i, v in values.items()) % m


def at_vec(values, x, m):
    """The same for vectors."""
    w = {i: weight(values, i, x, m) for i in values}
    n = len(next(iter(values.values())))
    return [sum(w[i] * v[k] for i, v in values.items()) % m for k in range(n)]


def fits(values, f, m):
    """Do the scalar values lie on one polynomial of degree at most f?"""
    base = dict(list(values.items())[: f + 1])
    return all(at(base, i, m) == v % m for i, v in values.items())


def share(x, f, points, m, rng):
    """Shares of the scalar x at degree f."""
    c = [x % m] + [rng.randrange(m) for _ in range(f)]
    return {i: sum(a * pow(i, e, m) for e, a in enumerate(c)) % m for i in points}


def share_vec(x, f, points, m, rng):
    cols = [share(v, f, points, m, rng) for v in x]
    return {i: [c[i] for c in cols] for i in points}


def add(a, b, m):
    return [(x + y) % m for x, y in zip(a, b)]


def sub(a, b, m):
    return [(x - y) % m for x, y in zip(a, b)]


def scale(k, a, m):
    return [k * x % m for x in a]


def total(vectors, m):
    vectors = list(vectors)
    return [sum(c) % m for c in zip(*vectors)]


def ext_mul(a, b, m):
    d, g = EXT[m]
    out = [0] * d
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            if i + j < d:
                out[i + j] += x * y
            else:
                out[i + j - d] += g * x * y
    return [v % m for v in out]


def ext_inv(a, m):
    d, _ = EXT[m]
    e, r = m**d - 2, [1] + [0] * (d - 1)
    while e:
        if e & 1:
            r = ext_mul(r, a, m)
        a = ext_mul(a, a, m)
        e >>= 1
    return r


def ext_times(vec, a, m):
    """A vector of extension elements, laid end to end, times one element."""
    d, _ = EXT[m]
    return [c for k in range(0, len(vec), d) for c in ext_mul(vec[k : k + d], a, m)]


def ext_inner(x, y, m):
    d, _ = EXT[m]
    return total((ext_mul(x[k : k + d], y[k : k + d], m) for k in range(0, len(x), d)), m)


def digest(*parts):
    return hashlib.shake_256(repr(parts).encode()).digest(32)


def stream(key, label, n, m):
    b = hashlib.shake_256(key + repr(label).encode()).digest(16 * n)
    return [int.from_bytes(b[16 * k : 16 * k + 16], "little") % m for k in range(n)]


def pair_keys(points, rng):
    return {(i, j): rng.randbytes(32) for i in points for j in points if i < j}


def mask(i, group, keys, label, n, m):
    """Party i's zero-sum mask over the group. The masks cancel only if all use one label."""
    out = [0] * n
    for j in group:
        if j != i:
            s = stream(keys[min(i, j), max(i, j)], label, n, m)
            out = add(out, s, m) if i < j else sub(out, s, m)
    return out


def negacyclic(c, s, m):
    n = len(c)
    return [sum(c[j] * s[(k - j) % n] * (1 if k >= j else -1) for j in range(n)) % m for k in range(n)]


def solve(rows, rhs, m):
    """Solves a square linear system modulo a prime, or gives None if it is singular."""
    n = len(rows)
    a = [r[:] + [b] for r, b in zip(rows, rhs)]
    for c in range(n):
        p = next((r for r in range(c, n) if a[r][c] % m), None)
        if p is None:
            return None
        a[c], a[p] = a[p], a[c]
        a[c] = scale(inv(a[c][c], m), a[c], m)
        for r in range(n):
            if r != c and a[r][c]:
                a[r] = sub(a[r], scale(a[r][c], a[c], m), m)
    return [r[n] for r in a]


class Report:
    """Prints one line for each experiment and fails if a count is not the expected one."""

    def __init__(self):
        self.bad = 0

    def line(self, name, runs, experiment, expect):
        hits = sum(bool(experiment()) for _ in range(runs))
        ok = hits == runs if expect else hits == 0
        self.bad += not ok
        print(f"  {name}: {hits} of {runs}" + ("" if ok else "   UNEXPECTED"))

    def end(self):
        if self.bad:
            raise SystemExit(f"{self.bad} unexpected result(s)")
        print("all results are as expected")
