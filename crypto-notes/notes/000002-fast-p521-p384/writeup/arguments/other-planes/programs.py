#!/usr/bin/env python3
"""The computations of README.md: the Hesse doubling in rounds of five and three products, its identities and base points, the tripling
of the slope plane in 17 products against textbook arithmetic modulo 2^127-1, the first round of the line model, the degrees of the maps,
and how Frobenius permutes the four triangles of flexes for P-384 and P-521. Needs sympy."""
import random
from sympy import symbols, Poly, Matrix
p = 2**127 - 1; random.seed(2); inv = lambda a: pow(a, -1, p); rnd = lambda: random.randrange(1, p)
cnt = [0]
def M(a, b): cnt[0] += 1; return a*b % p
# Hesse pencil x^3+y^3+z^3 = c xyz, neutral point (1:-1:0), negative = swap of x and y
ok = True
for _ in range(20):
    x, y, z = rnd(), rnd(), rnd(); c = (x**3 + y**3 + z**3)*inv(x*y*z) % p; cnt[0] = 0
    a1, a2, b1, b2, b3 = M(x, y - z), M(y, z - x), M(x, 2*x + y), M(y, 2*y + z), M(z, 2*z + x)      # round 1
    # y^2+yz+z^2 and its two shifts are linear in round 1 (solved below over Q, denominators 2 and 3 only)
    X_, Y_, Z_ = symbols("x y z"); mon = [X_*X_, Y_*Y_, Z_*Z_, X_*Y_, Y_*Z_, Z_*X_]
    if _ == 0:
        basis = [X_*(Y_ - Z_), Y_*(Z_ - X_), X_*(2*X_ + Y_), Y_*(2*Y_ + Z_), Z_*(2*Z_ + X_)]
        A = Matrix([[Poly(f, X_, Y_, Z_).coeff_monomial(m) for f in basis] for m in mon])
        sol = [A.gauss_jordan_solve(Matrix([Poly(f, X_, Y_, Z_).coeff_monomial(m) for m in mon]))[0]
               for f in (Y_*Y_ + Y_*Z_ + Z_*Z_, Z_*Z_ + Z_*X_ + X_*X_, X_*X_ + X_*Y_ + Y_*Y_)]
        print("norm forms in the five products:", [list(s) for s in sol])
    n = [sum(int(k.p)*inv(int(k.q))*v for k, v in zip(s, (a1, a2, b1, b2, b3))) % p for s in sol]
    u, v, w = M(a1, n[0]), M(a2, n[1]), M(-a1 - a2, n[2])                                           # round 2: -2P
    g = [(3*x*x - c*y*z), (3*y*y - c*x*z), (3*z*z - c*x*y)]
    ok &= (g[0]*u + g[1]*v + g[2]*w) % p == 0 and (u**3 + v**3 + w**3 - c*u*v*w) % p == 0 and (u*y - v*x) % p != 0
print("Hesse: third point of the tangent,", cnt[0], "products:", ok)
# The quartics x(y^3-z^3), y(z^3-x^3), z(x^3-y^3) vanish together at the three vertices, which are on no member with finite c,
# and where x^3 = y^3 = z^3, which forces c^3 = 27.  So on the chart of each coordinate, c^3 - 27 is in the ideal.
from sympy import groebner
c_ = symbols("c"); hes = [X_*(Y_**3 - Z_**3), Y_*(Z_**3 - X_**3), Z_*(X_**3 - Y_**3), X_**3 + Y_**3 + Z_**3 - c_*X_*Y_*Z_]
print("Hesse: no exception on a smooth member:", [groebner(hes + [v - 1], X_, Y_, Z_, c_, modulus=q).contains(c_**3 - 27)
      for q in (5, 7, 32003) for v in (X_, Y_, Z_)])
# slope plane
def state(P, a):
    def dbl(Q): m = (3*Q[0]**2 + a)*inv(2*Q[1]) % p; r = (m*m - 2*Q[0]) % p; return r, (m*(Q[0] - r) - Q[1]) % p, m
    P1 = dbl(P); P2 = dbl(P1); s = (P1[2] + P2[2]) % p
    return (s, (P[0] - P1[0])*inv(s) % p, (P1[0] - P2[0])*inv(s) % p), P1
ok = True
for _ in range(20):
    P = (rnd(), rnd()); a = rnd(); k = rnd(); st, P1 = state(P, a); m = (P[1] - P1[1])*inv(P[0] - P1[0]) % p
    x3 = (m*m - P[0] - P1[0]) % p; st3, _q = state((x3, (m*(P[0] - x3) - P[1]) % p), a)
    s, t, e = (k*v % p for v in st); cnt[0] = 0; w = e + t
    e2, G, w2, t2 = M(e, e), M(s, e), M(w, w), M(t, t); F = G - w2
    D = M(F, t2 - F) - M(e2, G); C = M(t, F) - M(w, e2)                    # D is e' of the doubling
    eu = G + (w2 + e2 - t2)*inv(2)                                         # e(sigma + w)
    s3 = M(M(C, C), C); t3 = M(t, M(D, D)); eD = M(e, D); u3 = M(M(e2, eu), eD); k3 = M(M(k, C), eD)
    ok &= all((r - k3*v) % p == 0 for r, v in zip((s3, t3, u3 - s3 - t3), st3))
print("slope plane: tripling with its scale,", cnt[0], "products:", ok)
from sympy import expand
X, L, Z = symbols("X L Z"); Y = X + Z; N = L + 3*Z; u = Y*Z; v = Y*N; w = Z*Z; s = (Y + Z)*(Y + N) - u - v
f = X**3 + L*X*Z + L*Z*Z; N4 = X**4 - 2*L*X*X*Z - 8*L*X*Z*Z + L*L*Z*Z
print("line model from four products:", [expand(h) == 0 for h in (s*s - 4*u*v + 8*u*w - 12*w*w - N4 - 4*f*Z, u*s - 3*u*u - w*w - f*Z, v*s - 3*u*v - s*w + u*u - f*N)])
for name, q, b in (("P-384", 2**384 - 2**128 - 2**96 + 2**32 - 1, 0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef),
                   ("P-521", 2**521 - 1, 0x51953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00)):
    f = Poly(3*X**4 - 18*X**2 + 12*b*X - 9, X, modulus=q)
    print(name, "degrees of the factors of the 3-division polynomial:", sorted(h.degree() for h, _ in f.factor_list()[1]))
# identities and degrees
from itertools import product
from functools import reduce
from math import log2
from sympy import gcd, total_degree
x, y, z, c, s, t, e, W, A, b = symbols("x y z c s t e W A b")
T = (x*(y**3 - z**3), y*(z**3 - x**3), z*(x**3 - y**3))
print("Hesse identities:", expand((3*x*x - c*y*z)*T[0] + (3*y*y - c*x*z)*T[1] + (3*z*z - c*x*y)*T[2]) == 0,
      expand(x*y*z*sum(h**3 for h in T) - (x**3 + y**3 + z**3)*T[0]*T[1]*T[2]) == 0)
def degree(forms, vs): return {total_degree(expand(h), *vs) for h in forms}, reduce(gcd, map(expand, forms))
w = e + t; F = s*e - w*w; D = F*(t*t - F) - s*e**3; C = t*F - w*e*e
S = X*X + W*A
for name, forms, vs in (("Hesse doubling", T, (x, y, z)), ("tripling of the slope plane", (C**3, t*D**2, e**4*(s + w)*D), (s, t, e)),
                        ("pencil with b fixed", (S*S - 4*X*W*(X*A + 2*b*W*W), X*W*S + b*W**4, S*(X*A + b*W*W) - b*X*X*W*W), (X, W, A))):
    print(name + ": degrees, common factor:", *degree(forms, vs))
for q in (5, 7, 11, 13, 19, 31):                     # every point of every smooth member of the Hesse pencil over F_q
    n = bad = 0
    for P in product(range(q), repeat=3):
        if next((v for v in P if v), 0) != 1: continue
        x, y, z = P; R = [h % q for h in (x*(y**3 - z**3), y*(z**3 - x**3), z*(x**3 - y**3))]
        same = not any((P[i]*R[j] - P[j]*R[i]) % q for i in range(3) for j in range(i))
        for c in range(q):
            if (c**3 - 27) % q and (x**3 + y**3 + z**3 - c*x*y*z) % q == 0:
                n += 1; bad += not any(R) or (sum(h**3 for h in R) - c*R[0]*R[1]*R[2]) % q != 0 or same != (x*y*z % q == 0)
    print("Hesse over F_%d: %d points, %d failures" % (q, n, bad))
print("break-even of a tripling against doublings of 7, 8, 9:", *("%.1f" % (k*log2(3)) for k in (7, 8, 9)), "; per bit: 14 -> %.1f, 17 -> %.1f, four rounds -> %.2f" % (14/log2(3), 17/log2(3), 4/log2(3)))
