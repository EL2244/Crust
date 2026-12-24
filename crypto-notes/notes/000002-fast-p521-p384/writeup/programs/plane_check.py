#!/usr/bin/env python3
"""Finite checks behind the argument that the slope plane is forced (appendix D).  Standard library only.

Part 1: degrees of doubling maps and of the curves of constant j, by restriction to a random line mod 2^61-1.
Part 2: all mass distributions on the skeleton [0,1/2] of the Tate curve with energy <= 1 (d = 1, 2 or 6 | d),
        found twice (from the inequality sum chi <= 0, and by a search that does not use it), and the test U >= 0.
"""
import random
from fractions import Fraction as Fr
from functools import reduce
from math import gcd as igcd

# ---------- part 1: polynomials in one variable mod p, lowest coefficient first ----------
p = (1 << 61) - 1
random.seed(1)
def tr(a):
    a = [x % p for x in a]
    while a and a[-1] == 0: a.pop()
    return a
def add(*v): return tr([sum(a[i] for a in v if i < len(a)) for i in range(max(map(len, v)))])
def sc(c, a): return tr([c * x for x in a])
def mul2(a, b):
    r = [0] * max(0, len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i + j] += x * y
    return tr(r)
def mul(*v): return reduce(mul2, v)
def rem(a, b):
    a = a[:]; iv = pow(b[-1], -1, p)
    while len(a) >= len(b):
        c = a[-1] * iv % p; k = len(a) - len(b)
        a = tr([x - c * b[i - k] if i >= k else x for i, x in enumerate(a)])
    return a
def gcd(a, b):
    while b: a, b = b, rem(a, b)
    return a
def degree(forms):                     # degree of a map on a random line = top degree less the common factor
    return max(map(len, forms)) - len(reduce(gcd, forms))
def line(): return [[random.randrange(p), random.randrange(p)] for _ in range(3)]
def ev(f, v): return add([0], *[mul([c], *[x for e, x in zip(m, v) for _ in range(e)]) for m, c in f.items()])
def D(f, k): return {tuple(e - (i == k) for i, e in enumerate(m)): c * m[k] for m, c in f.items() if m[k]}
def tangent_map(A, B):                 # P -> third point of the tangent, on the member of the pencil <A, B> through P
    v = line(); a, b = ev(A, v), ev(B, v)
    comb = lambda F, G, u: add(mul(b, ev(F, u)), sc(-1, mul(a, ev(G, u))))
    g = [comb(D(A, k), D(B, k), v) for k in range(3)]; r = [random.randrange(p) for _ in range(3)]
    w = [add(sc(r[(i + 2) % 3], g[(i + 1) % 3]), sc(-r[(i + 1) % 3], g[(i + 2) % 3])) for i in range(3)]
    q = add(*[mul(w[i], w[j], comb(D(D(A, i), j), D(D(B, i), j), v)) for i in range(3) for j in range(3)])
    return degree([add(sc(2, mul(comb(A, B, w), v[i])), sc(-1, mul(q, w[i]))) for i in range(3)])
def jdeg(a, b): return degree([mul(a, a, a), add(sc(4, mul(a, a, a)), sc(27, mul(b, b)))])

rnd = lambda: {(i, j, 3 - i - j): random.randrange(p) for i in range(4) for j in range(4 - i)}
print("degree of doubling, general pencil of cubics:", tangent_map(rnd(), rnd()))
print("degree of doubling, Weierstrass pencil with b free:", tangent_map({(0, 2, 1): 1, (3, 0, 0): -1, (1, 0, 2): -5}, {(0, 0, 3): 1}))
print("degree of doubling, Hesse pencil:", tangent_map({(3, 0, 0): 1, (0, 3, 0): 1, (0, 0, 3): 1}, {(1, 1, 1): 1}))
X, L, Z = line()                       # line model: y^2 = x^3 + l x + l, x = X/Z, l = L/Z
f = add(mul(X, X, X), mul(L, X, Z), mul(L, Z, Z))
N = add(mul(X, X, X, X), sc(-2, mul(L, X, X, Z)), sc(-8, mul(L, X, Z, Z)), mul(L, L, Z, Z))
print("line model: degree", degree([N, mul(f, L), mul(f, Z)]), " d =", jdeg(mul(L, Z), mul(L, Z, Z)))
print("pencil with b fixed (a cover of degree 3): d =", jdeg(mul(L, Z), mul(Z, Z, Z)))
s, t, e = line(); w = add(e, t); F = add(mul(s, e), sc(-1, mul(w, w)))
s1, t1 = mul(e, e, e, s), mul(F, F); e1 = add(mul(t, t, F), sc(-1, s1), sc(-1, t1))
l = add(s, e, sc(2, t)); x = sc(3, add(mul(l, l), sc(4, mul(s, t)))); y = sc(108, mul(s, t, add(s, w)))   # P over scale 6
a = add(sc(6, mul(l, y)), sc(-3, mul(x, x))); b = add(mul(y, y), sc(-1, mul(x, x, x)), sc(-1, mul(a, x)))
print("slope plane: degree", degree([s1, t1, e1]), " d =", jdeg(a, b))

# ---------- part 2: potentials on the skeleton ----------
H = Fr(1, 2)
def profile(d, nu, xi):
    """nu: {s: mass}; xi: one more unit of mass at distance 1/2 off the end s = 1/2.
    Returns the energy and U at the atoms, with the constant fixed by energy + 2 * int U dnu = 1."""
    pts = sorted(set(nu) | {Fr(0), H}); slope = u = en = Fr(0); U = {}
    for a_, b_ in zip(pts, pts[1:]):
        U[a_] = u; slope += nu.get(a_, 0); end = slope - 2 * d * (b_ - a_)
        en += (slope ** 3 - end ** 3) / (6 * d); u += (slope + end) * (b_ - a_) / 2; slope = end
    U[H] = u; assert slope + nu.get(H, 0) + xi == 0
    mass = dict(nu)
    if xi: U["xi"] = u - H; en += H; mass["xi"] = 1
    c = (1 - en - 2 * sum(m * U[k] for k, m in mass.items())) / (2 * d)
    return en, {k: U[k] + c for k in mass}
def points(n): return sorted(Fr(a_, N_) for N_ in range(1, n + 1) for a_ in range(N_ // 2 + 1) if igcd(a_, N_) == 1)

def by_inequality():                   # sum chi <= 0, chi = nu^3/4 - 6 nu inside, nu^3 - 6 nu at the two ends
    g = lambda s_, m: Fr(m ** 3) * (1 if s_ in (0, H) else Fr(1, 4)) - 6 * m
    least = sum(min(0, min(g(s_, s_.denominator * k) for k in range(1, 6))) for s_ in points(12))
    opt = [(s_, [m for m in range(s_.denominator, 40, s_.denominator) if g(s_, m) + least <= 0]) for s_ in points(40)]
    opt = [o for o in opt if o[1]]; out = [({}, Fr(0))]
    for s_, ms in opt: out += [({**nu, s_: m}, G + g(s_, m)) for nu, G in out for m in ms if G + g(s_, m) + least <= 0]
    return least, [nu for nu, G in out if nu and G <= 0]
def by_search(d, xi):                  # left to right; prunes only on the energy spent so far
    cap = 6 * d * (H if xi else 1); pts = [s_ for s_ in points(d) if s_ < H]; out = []
    def rec(i, pos, slope, cubes, left, nu):
        m = left - xi
        if m >= 0 and m % 2 == 0 and cubes + left ** 3 <= cap: out.append({**nu, H: m} if m else nu)
        for j in range(i, len(pts)):
            s_ = pts[j]; before = slope - 2 * d * (s_ - pos)
            if cubes - before ** 3 > cap: break
            for mm in range(s_.denominator, left + 1, s_.denominator):
                rec(j + 1, s_, before + mm, cubes - before ** 3 + (before + mm) ** 3, left - mm, {**nu, s_: mm})
    rec(0, Fr(0), Fr(0), Fr(0), d, {})
    return out
key = lambda nu: tuple(sorted(nu.items()))
least, cand = by_inequality()
print("most negative sum of chi:", least, "; distributions with sum chi <= 0:", len(cand), "; largest total mass:", max(sum(c.values()) for c in cand))
total = kept = 0
for d in (1, 2, 6, 12, 18, 24, 30, 36):
    for xi in (0, 1):
        B = sorted(key(nu) for nu in by_search(d, xi))
        if d > 2:
            A = sorted(key(nu) for nu in cand if sum(nu.values()) + xi == d and profile(d, nu, xi)[0] <= 1)
            assert A == B, (d, xi, A, B)
        for k in B:
            en, U = profile(d, dict(k), xi)
            txt = ", ".join(f"{s_}:{m}" for s_, m in k) + (" + xi" if xi else "")
            if d <= 2: print(f"d={d} {{{txt}}} energy {en}"); continue
            ok = min(U.values()) >= 0; total += 1; kept += ok
            print(f"d={d} {{{txt}}} energy {en}  U = {', '.join(map(str, U.values()))}  {'SURVIVES' if ok else 'out'}")
print("6 | d <= 36:", total, "distributions, both methods agree;", kept, "with U >= 0")
