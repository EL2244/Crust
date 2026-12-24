#!/usr/bin/env python3
"""Finite checks behind three remarks of chapter 6."""
from itertools import combinations, product


def digits(k, w, D):
    """Lowest digit of either parity, the D - 1 digits above it odd; each with its weight."""
    r = 1 << w
    d0 = (k + r) % (2 * r)
    d0 = 2 * r if d0 == 0 else d0 - 2 * r if d0 > r else d0
    u, out = (k - d0) // r, [d0]
    for i in range(1, D - 1):
        d = u % (2 * r) - r
        out.append(d * r**i); u = (u - d) // r
    assert u % 2 and abs(u) < r
    return out + [u * r**(D - 1)]


def trees(s):
    """All ways to add the digits of s two operands at a time, each as its list of additions, the last one first."""
    if len(s) == 1: yield []; return
    for m in range(len(s) - 1):
        for rest in combinations(s[1:], m):
            a = (s[0],) + rest; b = tuple(x for x in s if x not in a)
            for ta, tb in product(list(trees(a)), list(trees(b))): yield [(a, b)] + ta + tb


def orders(w, D):
    bad = {}
    vals = [digits(k, w, D) for k in range(1, 1 << w * D)]
    def fails(a, b):
        if (a, b) not in bad:
            bad[a, b] = any(abs(sum(v[i] for i in a)) == abs(sum(v[i] for i in b)) for v in vals)
        return bad[a, b]
    total = safe = 0
    for t in trees(tuple(range(D))):
        rule = D - 1 in t[0][0] and all(max(a + b) >= len(a + b) for a, b in t[1:])
        ok = not any(fails(a, b) for a, b in t)
        assert ok == rule
        total += 1; safe += ok
    print(f"lowest digit of either parity, {D} digits of {w} bits: {safe} of {total} orders are safe, those that meet both conditions")


def tripled():
    """Four lanes; the lowest digit of the top lane counts three times. All higher teeth add a multiple of 32 to R +- A."""
    seen = set()
    for e in product((1, -1), repeat=4):
        r = 3 * e[3]
        for a in e[2::-1]: seen |= {(r + a) % 32, (r - a) % 32}; r = 2 * r + a
    assert 0 not in seen
    print("tripled lowest digit: R +- A modulo 32 takes the values", sorted(seen))


p = 1009
def chord(P, Q, g, Z=1):
    """The sum of (X, N = 2 Y) over Z and an entry, with the free factor g; returns the sum and the factor of the denominator."""
    (X1, N1), X2, N2 = P, Q[0] * Z**2, Q[1] * Z**3
    t, M = (X1 - X2) * g % p, (N1 - N2) * g % p
    X = (M * M * pow(4, -1, p) - (X1 + X2) * t * t) % p
    return (X, (M * (X1 * t * t - X) - N1 * t**3) % p), t

def tangent(P):
    """The doubling on the curve with a = 0."""
    X1, t = P
    M = 6 * X1 * X1 % p
    X = (M * M * pow(4, -1, p) - 2 * X1 * t * t) % p
    return (X, (M * (X1 * t * t - X) - t**4) % p), t

def lift(P, t): return P[0] * t * t % p, P[1] * t**3 % p

def chain(es):
    R, Z = es[0], 1
    for e in es[1:]:
        R, t = tangent(R); Z = Z * t % p
        R, t = chord(R, e, 1, Z); Z = Z * t % p
    return Z

def cusp():
    pts = [(x, 2 * y) for x in range(p) for y in range(1, p // 2) if (y * y - x**3 + 3 * x - 5) % p == 0][:6]
    neg = lambda P: (P[0], -P[1] % p)
    for name, other in (("opposite", neg(pts[0])), ("equal", pts[0])):
        pairs = [(pts[0], other), (pts[1], pts[2]), (pts[3], pts[4])]
        h = [a[0] - b[0] for a, b in pairs]
        es = [chord(a, b, h[i - 1] * h[i - 2])[0] for i, (a, b) in enumerate(pairs)]
        Z = [chain(es[i:] + es[:i]) for i in range(3)]
        assert es[1] == es[2] == (0, 0) and (es[0][1]**2 - 4 * es[0][0]**3) % p == 0 and Z == [0, 0, 0]
        print(f"{name} operands in the level that makes three entries: entries {es}, final Z = 0 in every order")
    E, _ = chord(pts[0], neg(pts[0]), 1)
    D, t = tangent(E); E = lift(E, t)
    E3, t = chord(D, E, 1); E, D = lift(E, t), lift(D, t)
    E5, t = chord(E3, D, 1); es = [lift(E, t), lift(E3, t), E5]
    assert chain(es)
    print(f"opposite operands one level below a table of 1, 3, 5 times their sum: entries {es}, final Z = {chain(es)}")


if __name__ == "__main__":
    for w, D in ((2, 4), (2, 6), (3, 5), (5, 3)): orders(w, D)
    tripled()
    cusp()
