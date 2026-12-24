#!/usr/bin/env python3
"""trees.py: a tree of four points with the y-coordinates formed at each level and left unformed, counted and run on P-384."""
import random
p = 2**384 - 2**128 - 2**96 + 2**32 - 1
b = 0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef
rnd = random.Random(1)
count = {"products": 0}


def dot(*pairs):
    """A sum of products under one reduction."""
    count["products"] += len(pairs)
    return sum(x * y for x, y in pairs) % p


def mul(x, y): return dot((x, y))


def point():
    while True:
        x = rnd.randrange(p)
        f = (x**3 - 3 * x + b) % p
        y = pow(f, (p + 1) // 4, p)
        if y * y % p == f:
            return x, y


def add(P, Q):
    l = (Q[1] - P[1]) * pow(Q[0] - P[0], -1, p) % p
    x = (l * l - P[0] - Q[0]) % p
    return x, (l * (P[0] - x) - P[1]) % p


def tree(P, form, x_only=False):
    """Inputs and results hold n = 2y. Returns X, H, l, ZZ, ZZZ with x = X / ZZ and n = H / ZZZ - l."""
    (x0, n0), (x1, n1), (x2, n2), (x3, n3) = [(x, 2 * y) for x, y in P]
    h0, h1 = x1 - x0, x3 - x2
    E = mul(h0, h1); W = 4 * mul(E, E); T = mul(W, E) * 2       # scale 2E: W is its square and T its cube
    half = (p + 1) // 2
    m0, m1 = mul(h1, n1 - n0), mul(h0, n3 - n2)
    w0, w1 = mul(W, x0 + x1), mul(W, x2 + x3)
    X0, X1 = mul(m0, m0) - w0, mul(m1, m1) - w1
    s0, s1 = (n0 + n1) * half, (n2 + n3) * half
    u0, u1 = w0 - 2 * X0, w1 - 2 * X1
    if form == "formed":
        N0, N1 = dot((m0, u0), (-T, s0)), dot((m1, u1), (-T, s1))
        m, S = N1 - N0, N0 + N1
    else:                                                        # N_i = m_i u_i - T s_i is not formed
        H0, H1 = mul(m0, u0), mul(m1, u1)
        m, S = H1 - H0 - mul(T, s1 - s0), H0 + H1
    h = X1 - X0
    W2 = 4 * mul(h, h)
    w = mul(W2, X0 + X1)
    X = mul(m, m) - w
    ZZ = mul(W, W2)
    if x_only:
        return X, None, None, ZZ, None
    T2 = 2 * mul(W2, h)
    ZZZ = mul(T, T2)
    H = dot((m, w - 2 * X), (-T2 * half, S))
    if form == "formed":
        return X, H, 0, ZZ, ZZZ
    l = -(s0 + s1) * half % p
    if form == "open":
        return X, H, l, ZZ, ZZZ
    return X, H - mul(ZZZ, l), 0, ZZ, ZZZ


print("form                                                         products")
for name, run in [("y formed at each level; X, Y, ZZ, ZZZ", lambda P: tree(P, "formed")),
                  ("y unformed below, formed at the end; X, Y, ZZ, ZZZ", lambda P: tree(P, "closed")),
                  ("y unformed, left open for a sequential addition", lambda P: tree(P, "open")),
                  ("y formed; X and ZZ only", lambda P: tree(P, "formed", True)),
                  ("y unformed; X and ZZ only", lambda P: tree(P, "open", True))]:
    for _ in range(50):
        P = [point() for _ in range(4)]
        count["products"] = 0
        X, H, l, ZZ, ZZZ = run(P)
        x, y = add(add(P[0], P[1]), add(P[2], P[3]))
        assert (X - x * ZZ) % p == 0 and (H is None or (H - (2 * y + l) * ZZZ) % p == 0), name
    print("%-60s %8d" % (name, count["products"]))
