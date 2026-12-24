#!/usr/bin/env python3
"""Symbolic checks (sympy) of the geometric statements about the slope plane in chapter 2."""
from sympy import symbols, field, QQ, Poly, factor_list, groebner, discriminant, expand, factor, rem

# The loci of small order. Entry from (X, N, Z, L) with g = N^2, D = 3 g X - L^2, n = 2 L D - g^2.
L, D, g, c = symbols("L D g c")
def entry(L, D, g):
    n = 2*L*D - g**2; s = D**3; t = n**2
    return [expand(v) for v in (s, t, 2*L*D*n - s - 2*t)]
print("order 1 goes to", entry(3*c**4, 3*c**8, 4*c**6))        # (X, N, Z, L) = (c^2, 2 c^3, 0, 3 c^4)
print("order 2 goes to", entry(L, -L**2, 0))                   # N = 0
print("order 3 goes to", entry(L, 0, g))                       # D = 0
print("order 4 goes to", entry(g**2/(2*D), D, g))              # n = 0
s, t, e = symbols("sigma t e")
w = e + t; F = s*e - w**2; s1 = e**3*s; t1 = F**2; w1 = t**2*F - s1; e1 = w1 - t1
degs = lambda f: sorted(Poly(u, s, t, e).total_degree() for u, _ in factor_list(expand(f))[1])
print("degrees of the factors of w, e, sigma e - t w, F, w', e':", [degs(f) for f in (w, e, s*e - t*w, F, w1, e1)])

# The figures, in exact values.
K, S, T, E = field("sigma,t,e", QQ)
W = E + T; G = S*E - W*W; l0 = (S + E + 2*T)/2
x0 = (4*l0*l0 + 4*S*T)/12; y0 = S*T*(S + W)/2; a = 2*l0*y0 - 3*x0*x0
def dbl(x, y): m = (3*x*x + a)/(2*y); u = m*m - 2*x; return u, m*(x - u) - y, m
x1, y1, _ = dbl(x0, y0); x2, y2, l1 = dbl(x1, y1); l2 = dbl(x2, y2)[2]
parabola = lambda x: y0 + l0*(x - x0) + (x - x0)**2/S
print("the parabola passes through 2P and -4P:", parabola(x1) == y1, parabola(x2) == -y2)
print("the tangent at 4P meets x = x(2P) at sigma'/F above -2P, in units of sigma:", (y2 + l2*(x1 - x2) + y1)/S == S*E**3/G)
print("(18, 3, 2) doubles to sigma', t', e', w' =", [v.subs({s: 18, t: 3, e: 2}) for v in (s1, t1, e1, w1)])

# Round 1 is one-to-one off e = 0, and the whole step has degree four.
print("round 1 inverted:", [factor(v) for v in (s*e, (w**2 - t**2 - e**2)/2, e**2)])
z = symbols("z"); A, B, C = (v.subs({s: 18, t: 3, e: 2}) for v in (s1, t1, t**2*F))
eqs = [u.subs(e, 1) for u in (s1*B - t1*A, s1*C - t**2*F*A)] + [z*s - 1]
gb = groebner(eqs, z, s, t, order="lex")
print("preimages of the image of (18 : 3 : 2):", Poly(gb.exprs[-1], t).degree(), "; basis of", len(gb.exprs), "elements")

# Edwards, a x^2 + y^2 = 1 + d x^2 y^2: round 1 is the quotient by (0, -1), and round 2 completes the doubling.
x, y, a_, d = symbols("x y a d")
r1 = lambda x, y: [expand(v) for v in (x**2, y**2, 1, (x + y)**2)]
print("Edwards round 1 agrees at P and P + T2:", r1(x, y) == r1(-x, -y))
u1, u2, u3, u4 = r1(x, y); E_, G_, H_ = u4 - u1 - u2, a_*u1 + u2, a_*u1 - u2; F_ = G_ - 2*u3
dd = (a_*x**2 + y**2 - 1)/(x**2*y**2)
print("Edwards round 2 gives 2P:", factor(E_*F_/(F_*G_) - 2*x*y/(1 + dd*x**2*y**2)) == 0,
      factor(G_*H_/(F_*G_) - (y**2 - a_*x**2)/(1 - dd*x**2*y**2)) == 0)

# The four halves of a point with x-coordinate u are the roots of q. Its resolvent cubic has the roots 4 r^2 + 4 u r + 2 a,
# with r running over the roots of x^3 + a x + b.
u, a2, b2, r, th, l = symbols("u a b r theta l")
c3, c2, c1, c0 = -4*u, -2*a2, -8*b2 - 4*a2*u, a2**2 - 4*b2*u
q = x**4 + c3*x**3 + c2*x**2 + c1*x + c0
print("q is the numerator of x(2P) - u:", expand(q - ((3*x**2 + a2)**2 - 4*(2*x + u)*(x**3 + a2*x + b2))) == 0)
res = th**3 - c2*th**2 + (c1*c3 - 4*c0)*th - (c1**2 + c0*c3**2 - 4*c0*c2)
print("its resolvent comes from the points of order two:", rem(expand(res.subs(th, 4*r**2 + 4*u*r + 2*a2)), r**3 + a2*r + b2, r) == 0)
print("discriminant of q:", factor(discriminant(q, x)))
print("for a = b = l the discriminant of the cubic is", factor(discriminant(x**3 + l*x + l, x)))
for name, p, b in (("P-384", 2**384 - 2**128 - 2**96 + 2**32 - 1,
    0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef),
    ("P-521", 2**521 - 1,
    0x51953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00)):
    f = Poly(x**3 - 3*x + b, x, modulus=p)
    print(name, ": the cubic is irreducible:", f.is_irreducible, "; its discriminant is a square:", pow(108 - 27*b*b, (p - 1)//2, p) == 1)
