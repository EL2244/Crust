#!/usr/bin/env python3
"""Symbolic checks (sympy) for step 9 and the remarks: the slope plane parametrises (E, +-P), its quartics double P, and the
discriminant has the four special loci; all as identities of polynomials over Z[1/6].  The quartics of the line model double x.
On one curve with ab != 0 the state gives x without its scale."""
from sympy import ring, field, QQ, factor, factorint
R, s, t, e = ring("sigma,t,e", QQ)
def curve(s, t, e):                      # P = (x, y) with tangent slope l/2 on y^2 = x^3 + a x + b
    l = s + e + 2*t; x = (l*l + 4*s*t)/12; y = s*t*(s + e + t)/2
    a = l*y - 3*x*x; return x, y, a, y*y - x**3 - a*x, l/2
def over_z6(*fs): return all(set(factorint(c.denominator)) <= {2, 3} for f in fs for c in f.coeffs())
x, y, a, b, m = curve(s, t, e); w = e + t; F = s*e - w*w
x1 = m*m - 2*x; y1 = m*(x - x1) - y; m1 = s - m; x2 = m1*m1 - 2*x1; y2 = m1*(x1 - x2) - y1
print("coefficients in Z[1/6]:", over_z6(x, y, a, b, m, x1, y1, m1, x2, y2))
print("slopes at P and 2P:", 2*y*m == 3*x*x + a, 2*y1*m1 == 3*x1*x1 + a)
print("2y(P), 2y(2P), 2y(4P) =", *(factor(u.as_expr()) for u in (2*y, 2*y1, 2*y2)), sep="  ")
print("the state of P is recovered:", m + m1 == s, x - x1 == s*t, x1 - x2 == s*e)
s1 = e**3*s; t1 = F*F; e1 = t*t*F - s1 - t1; k = e*F
print("the quartics are the state of 2P at the scale eF:",
      [u == v*k**n for u, v, n in zip(curve(s1, t1, e1), (x1, y1, a, b, m1), (2, 3, 4, 6, 1))])
print("gcd of the quartics:", s1.gcd(t1).gcd(e1))
disc = 4*a**3 + 27*b**2; C = (16*disc).exquo(s**3*t**4*(s + w)**2)
print("16 (4a^3 + 27b^2) = sigma^3 t^4 (sigma + w)^2 C, C =", C)
print("on t = 0, -48 a =", factor((-48*a).evaluate(t, 0).as_expr()), "; gcd(a, discriminant) =", (48*a).gcd(16*disc))
K2, X, L, Z = field("X,L,Z", QQ)
xx, ll = X/Z, L/Z; f = X**3 + L*X*Z + L*Z*Z; N = X**4 - 2*L*X*X*Z - 8*L*X*Z*Z + L*L*Z*Z
print("line model doubles x:", (3*xx**2 + ll)**2/(4*(xx**3 + ll*xx + ll)) - 2*xx == N/(4*f*Z), "; j =", factor((1728*4*ll**3/(4*ll**3 + 27*ll**2)).as_expr()))
R4, S, T, E, kap = ring("sigma,t,e,kappa", QQ)
x0, _, a0, b0, _ = curve(S, T, E); xk, _, ak, bk, _ = curve(kap*S, kap*T, kap*E)
print("x = b x_k a_k / (a b_k) for a state at the scale kappa:", x0*a0*bk == b0*xk*ak)
