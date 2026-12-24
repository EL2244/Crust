# Path refresh over a tree of block roots: skyline size, path lifting, last-leaf path, first paths, table refresh.
import hashlib, random
from math import log2

random.seed(1)


def cut(t, rho, L):
    w = rho // 2
    out = []
    hi = t
    for l in range(L + 1):
        n = t >> l
        B = max(0, (n + 1) // 2 - w) << (l + 1)
        assert B <= hi and hi % (1 << l) == 0
        out += [(l, i) for i in range(B >> l, hi >> l)]
        hi = B
    assert hi == 0
    return out


def size(t, rho, L):
    w = rho // 2
    c = 0
    hi = t
    for l in range(L + 1):
        B = max(0, ((t >> l) + 1) // 2 - w) << (l + 1)
        c += (hi - B) >> l
        hi = B
    return c


print("== skyline")
for rho, L in ((2, 8), (4, 10), (8, 12), (16, 12)):
    m = max(size(t, rho, L) for t in range((1 << L) + 1))
    print("rho", rho, "L", L, "max", m, "bound", rho + rho // 2 * (L - int(log2(rho))))
print(
    "rho 512 L 24: nodes, bound, bytes at 32 and 48",
    max(size(t, 512, 24) for t in [2**24, 2**24 - 1] + [random.randrange(2**24) for _ in range(200000)]),
    512 + 256 * 15,
    4352 * 32,
    4352 * 48,
)
H = lambda l, a, b: hashlib.sha256(bytes([l]) + a + b).digest()


def lift(rho, L):
    T = 1 << L
    leaf = [hashlib.sha256(b"%d" % i).digest() for i in range(T)]
    Z = [b"\0" * 32]
    for l in range(L):
        Z.append(H(l + 1, Z[l], Z[l]))
    memo = {}

    def val(l, i, t):
        if i << l >= t:
            return Z[l]
        if l == 0:
            return leaf[i]
        k = (l, i, min(t, (i + 1) << l))
        if k not in memo:
            memo[k] = H(l, val(l - 1, 2 * i, t), val(l - 1, 2 * i + 1, t))
        return memo[k]

    av = {}
    for t in range(1, T + 1):
        S = {n: val(n[0], n[1], t) for n in cut(t, rho, L)}
        c = {}

        def f(l, i):
            if (l, i) in c:
                return c[l, i]
            if (l, i) in S:
                v = S[l, i]
            elif i << l >= t:
                v = Z[l]
            elif l == 0:
                v = None
            else:
                a = f(l - 1, 2 * i)
                b = f(l - 1, 2 * i + 1)
                v = None if a is None or b is None else H(l, a, b)
            c[l, i] = v
            return v

        assert f(L, 0) == val(L, 0, t)
        av[t] = {
            (l, i) for l in range(L) for i in range(1, T >> l, 2) if f(l, i) is not None and f(l, i) == val(l, i, t)
        }
    n = bad = tight = 0
    for p in range(T):
        for t0 in range(p + 1, T + 1):
            al = t0 - p
            need = [(l, (p >> l) + 1) for l in range(L) if not (p >> l) & 1 and ((p >> l) + 2) << l > t0]
            lim = t0 + (rho - 1) * (al + 1) // 2
            for t in range(t0, min(T, lim) + 1):
                n += 1
                bad += not all(x in av[t] for x in need)
            if lim + 1 <= T and not all(x in av[lim + 1] for x in need):
                tight += 1
    print("rho", rho, "L", L, "triples", n, "failures", bad, "pairs failing one block later", tight)


for rho, L in ((2, 7), (4, 7), (8, 8), (16, 8)):
    lift(rho, L)
for al in (1, 48, 1152, 16128):
    a = 511 * (al + 1) // 2
    print("age", al, "absence blocks", a, "days %.1f" % (a * 75 / 86400))
print("== last-leaf path, first path, table refresh")


def last_leaf(L):
    T = 1 << L
    leaf = [hashlib.sha256(b"%d" % i).digest() for i in range(T)]
    Z = [b"\0" * 32]
    for l in range(L):
        Z.append(H(l + 1, Z[l], Z[l]))
    memo = {}

    def val(l, i, t):
        if i << l >= t:
            return Z[l]
        if l == 0:
            return leaf[i]
        k = (l, i, min(t, (i + 1) << l))
        if k not in memo:
            memo[k] = H(l, val(l - 1, 2 * i, t), val(l - 1, 2 * i + 1, t))
        return memo[k]

    n = bad = 0
    for t0 in range(1, T + 1):
        x = t0 - 1
        for t in range(t0, T + 1):
            kn = {}
            c = leaf[x]
            for l in range(L):
                sv = val(l, (x >> l) ^ 1, t)
                kn[l, x >> l] = c
                kn[l, (x >> l) ^ 1] = sv
                c = H(l + 1, sv, c) if (x >> l) & 1 else H(l + 1, c, sv)
            assert c == val(L, 0, t)
            for q in range(t0):
                n += 1
                bad += any(
                    (val(l, (q >> l) ^ 1, t0) if (((q >> l) ^ 1) + 1) << l <= t0 else kn.get((l, (q >> l) ^ 1)))
                    != val(l, (q >> l) ^ 1, t)
                    for l in range(L)
                )
    print("last-leaf path L", L, "triples", n, "failures", bad)


last_leaf(7)
al = lambda t, l, w=256: 2 * max(0, ((t >> l) + 1) // 2 - w)
for age in (1, 511, 512, 513):
    print(
        "first path at age",
        age,
        sum(all(((q >> l) ^ 1) >= al(q + age, l) for l in range(24)) for q in range(10**6, 10**6 + 4096)),
        "of 4096",
    )
print(
    "refresh failures",
    sum(al(t0 + 511 * 1024, 10) > t0 >> 10 for t0 in range(10**6, 10**6 + 8192)),
    "days %.0f" % (511 * 1024 / 1152),
)
for tps in (100, 50000):
    print(
        tps,
        "transactions/s: outputs per block",
        tps * 150,
        "bytes",
        tps * 150 * 32,
        "depth",
        (tps * 150 - 1).bit_length(),
        "GB/day %.2f" % (tps * 150 * 32 * 1152 / 1e9),
    )
print("== index inequalities on small cases")
for rho in (2, 4, 8):
    w = rho // 2
    for p in range(300):
        for t in range(p + 1, p + rho):
            assert all(al(t, l, w) <= min(p >> l, (p >> l) ^ 1) for l in range(10))
        for t in range(p + rho + 1, p + 50):
            assert max(p, p ^ 1) < al(t, 0, w)
        for l in range(5):
            for t in range(p, p + (rho - 1) * 2**l + 1):
                assert al(t, l, w) <= p >> l
print("first-path and refresh ranges hold")
