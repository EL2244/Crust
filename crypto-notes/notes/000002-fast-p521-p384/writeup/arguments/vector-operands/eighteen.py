#!/usr/bin/env python3
"""P-521 in eighteen signed limbs of 29 bits: what bounds the factors, in units of 2^28."""
from fractions import Fraction as Q

N = 18
add = lambda u, v, s=1: {i: c for i in {*u, *v} if (c := u.get(i, 0) + s * v.get(i, 0))}
twice = lambda u: add(u, u)
norm = lambda u: sum(map(abs, u.values()))
limb = [{i: 1} for i in range(N)]
print("widest column of the product: weight", max(sum(2 if i > k else 1 for i in range(N)) for k in range(N)), "; 2^63 / 2^56 = 128; 128 / 35 = %.3f" % (128 / 35))


def schoolbook(): return [(limb[i], limb[(k - i) % N], i > k) for k in range(N) for i in range(N)]


def toeplitz3():
    """Differences on the vector's side (a), sums on the matrix's side (b); the factor 2 is in the matrix."""
    T = lambda d: limb[d] if d >= 0 else twice(limb[d + N])
    S = lambda d: add(add(T(d - 6), T(d)), T(d + 6))
    x = lambda k, l=None: [limb[6 * k + j] if l is None else add(limb[6 * k + j], limb[6 * l + j], -1) for j in range(6)]
    blocks = [(lambda d: T(d - 6), x(1, 2)), (T, x(0, 2)), (lambda d: T(d + 6), x(0, 1)), (lambda d: S(d - 6), x(2)), (S, x(1)), (lambda d: S(d + 6), x(0))]
    return [(v[j], f(r - j), False) for f, v in blocks for r in range(6) for j in range(6)]


def tower():
    part = lambda r: [[limb[r + 3 * i + 6 * l] for l in range(3)] for i in range(2)]
    less = lambda x, y: [[add(p, q, -1) for p, q in zip(u, v)] for u, v in zip(x, y)]
    out = []
    for x in [part(r) for r in range(3)] + [less(part(r), part(s)) for r, s in ((0, 1), (0, 2), (1, 2))]:
        y = x                                            # the same forms, up to sign, in the other factor's limbs
        wy1 = [twice(y[1][2]), y[1][0], y[1][1]]
        for u, v in (([add(p, q) for p, q in zip(*x)], y[0]), (x[1], [add(p, q, -1) for p, q in zip(wy1, y[0])]), (x[0], [add(p, q, -1) for p, q in zip(y[1], y[0])])):
            out += [(u[i], v[j], i + j >= 3) for i in range(3) for j in range(3)]
    return out


for name, pairs in (("schoolbook", schoolbook()), ("one three-way split", toeplitz3()), ("tower", tower())):
    # An operand holds 8 units. A wrapped product doubles whichever operand has room.
    fits = lambda m, n: all(norm(u) * m <= 8 and norm(v) * n <= 8 and (not wrap or 2 * norm(u) * m <= 8 or 2 * norm(v) * n <= 8) for u, v, wrap in pairs)
    grid = [Q(k, 12) for k in range(1, 97)]
    m, n = max(((m, n) for m in grid for n in grid if fits(m, n)), key=lambda x: (x[0] * x[1], x[0]))
    print(f"{name}: {len(pairs)} limb products; operands grow by up to {max(norm(u) for u, _, _ in pairs)} and {max(norm(v) for _, v, _ in pairs)}; "
          f"they fit 32 bits up to factors of {m} and {n} units, product {float(m * n):.2f}; the {'columns' if m * n > Q(128, 35) else 'operands'} bind first")
