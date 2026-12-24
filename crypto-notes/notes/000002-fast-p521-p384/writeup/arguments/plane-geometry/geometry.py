#!/usr/bin/env python3
"""The geometry of the slope plane in exact arithmetic: polynomial identities in sigma, t, e (normal form, parabola, slopes, cone, Jacobian
determinant, images of the special loci), the multipliers at the fixed point, the loci of small order from the recurrences of division polynomials,
two examples, and the Galois group of the fibre of round 2, from the numbers of roots of one fibre modulo primes."""
from fractions import Fraction as Q
from collections import Counter


class P(dict):
    """a polynomial in five variables: exponents -> coefficient"""
    def __add__(f, g):
        r = P(f)
        for m, c in lift(g).items():
            r[m] = r.get(m, 0) + c
            if not r[m]: del r[m]
        return r
    def __mul__(f, g):
        r = Counter()
        for m, c in f.items():
            for n, d in lift(g).items(): r[tuple(map(sum, zip(m, n)))] += c*d
        return P({m: c for m, c in r.items() if c})
    def __pow__(f, k): return f*f**(k - 1) if k else lift(1)
    def __neg__(f): return f*-1
    def __sub__(f, g): return f + -lift(g)
    def __rsub__(f, g): return -f + g
    def __truediv__(f, k): return f*Q(1, k)
    __radd__, __rmul__ = __add__, __mul__
    def d(f, i): return P({m[:i] + (m[i] - 1,) + m[i + 1:]: c*m[i] for m, c in f.items() if m[i]})
    def at(f, *v): return sum(c*v[0]**m[0]*v[1]**m[1]*v[2]**m[2] for m, c in f.items())
    def degree(f): return max(map(sum, f))
lift = lambda g: g if isinstance(g, P) else P({(0,)*5: g} if g else {})
s, t, e, X, Y = (P({tuple(int(i == j) for j in range(5)): 1}) for i in range(5))
show = lambda name, *zero: print(name + ":", all(not z for z in zero))
det = lambda m: sum(m[0][i]*(m[1][(i + 1) % 3]*m[2][(i + 2) % 3] - m[1][(i + 2) % 3]*m[2][(i + 1) % 3]) for i in range(3))


def step(s, t, e):
    F = s*e - (e + t)**2
    return e**3*s, F*F, t*t*F - F*F - e**3*s
def curve(s, t, e):
    l = s + e + 2*t; x = (l*l + 4*s*t)/12; y = s*t*(s + e + t)/2; a = l*y - 3*x*x
    return x, y, a, y*y - x**3 - a*x
cubic = lambda s, t, e: e**3 + 2*e*e*s + 6*e*e*t + e*s*s - 10*e*s*t + 12*e*t*t - s*t*t + 8*t**3

w = e + t; F = s*e - w*w; x0, y0, a, b = curve(s, t, e); f = lambda x: x**3 + a*x + b
x1, y1, x2, y2, x3, y3 = x0 - s*t, s*t*t/2, x0 - s*w, s*F/2, x0 - s*t - t*w, t*e*(s + w)/2          # 2P, 4P, 3P
l0, l1 = (s + e)/2 + t, (s - e)/2 - t
show("tangent slopes at P and 2P; 2P and 4P are the doubles", 2*l0*y0 - 3*x0*x0 - a, 2*l1*y1 - 3*x1*x1 - a, x1 - l0*l0 + 2*x0, y1 - l0*(x0 - x1) + y0,
     x2 - l1*l1 + 2*x1, y2 - l1*(x1 - x2) + y1)
c = (s + e)/2
show("slope from P to 2P, and 3P", y0 - y1 - c*(x0 - x1), x3 - c*c + x0 + x1, y3 - c*(x0 - x3) + y0)
show("slope from P to 3P and to -4P", y0 - y3 - (s - e)/2*(x0 - x3), y0 + y2 - (s - e)/2*(x0 - x2))
m = lambda x: -y1 - l1*(x - x1)
show("normal form", (m(x1 + s*X) + s*Y)**2 - f(x1 + s*X) - s*s*(Y*Y + (w + t - s)*X*Y - t*t*Y - s*X*X*(X + e)))
show("-2P, 2P, P, -P, 4P, -4P in the normal form", *(z for (u, v), (x, y) in (((0*t, 0*t), (x1, -y1)), ((0*t, t*t), (x1, y1)), ((t, s*t), (x0, y0)),
     ((t, -t*w), (x0, -y0)), ((-e, 0*t), (x2, y2)), ((-e, -F), (x2, -y2))) for z in (x1 + s*u - x, m(x) + s*v - y)))
q = lambda x: s*(y0 + l0*(x - x0)) + (x - x0)**2                                                    # sigma times the parabola
show("parabola", q(X)**2 - s*s*f(X) - (X - x0)**2*(X - x1)*(X - x2), q(x1) - s*y1, q(x2) + s*y2)
u, t2, e2, G = w*w, t*t, e*e, s*e
show("cone of round 1", (u - t2 - e2)**2 - 4*t2*e2)
show("fibre of round 2", (e2*G - (F + t2)*e2 - e2*e2)**2 - 4*t2*e2**3)
s1, t1, e1 = step(s, t, e)
show("w' = w (sigma e (t - e) - t^2 w)", e1 + t1 - w*(s*e*(t - e) - t*t*w))
show("images of sigma + t + e and of C", s1 + t1 + e1 - t*t*F, cubic(s1, t1, e1) - e**3*(s + w)**2*F*F*cubic(s, t, e))
J = [[g.d(i) for i in (2, 1, 0)] for g in (e1, t1, s1)]
show("Jacobian determinant 8 e^3 t (sigma + t + e) F^2, in the order e, t, sigma", det(J) - 8*e**3*t*(s + w)*F*F)
O = (27, 4, 1); k = step(*O)[2]; J0 = [[g.at(*O) for g in r] for r in J]
print("fixed point (27 : 4 : 1):", step(*O) == tuple(k*v for v in O), "; eigenvalues over the factor (4 is the degree):",
      [n for n in range(1, 100) if not det([[J0[i][j] - n*k*(i == j) for j in range(3)] for i in range(3)])])

# division polynomials in g = psi2^2, v = psi3, n = psi4 / psi2; p6, p8, p10, p12 are psi_k / psi2
g, v, n = s, t, e
p5 = n*g*g - v**3; p6 = v*(p5 - n*n); p7 = p5*v**3 - n**3*g*g; p8 = v*v*n*p6 - n*p5*p5; p9 = g*g*p6*n**3 - v*p5**3
p10 = n*n*p5*p7 - v*p5*p6*p6; p12 = p6*(p8*p5*p5 - n*p7*p7)
S, T, E = v**3, n*n, p5 - n*n; W = E + T
loci = {5: (lambda s, t, e: e + t, p5, 1), 6: (lambda s, t, e: e, p6, v), 7: (lambda s, t, e: s*e - t*(e + t), p7, 1), 8: (lambda s, t, e: s*e - (e + t)**2, p8, n),
        9: (lambda s, t, e: e*t*(s + e + t) - (e + t)**3, p9, v), 10: (lambda s, t, e: s*e*(t - e) - t*t*(e + t), p10, p5), 12: (lambda s, t, e: step(s, t, e)[2], p12, n*p6)}
for o, (form, p, cofactor) in loci.items(): print("order %d: degree %d," % (o, form(s, t, e).degree()), "form times cofactor is the division polynomial:", not form(S, T, E)*cofactor - p)
def entry(x, N, L):
    g = N*N; D = 3*g*x - L*L; m = L*D; n = 2*m - g*g
    return D**3, n*n, 2*m*n - D**3 - 2*n*n
A = entry(X, 0*X, Y); show("order 2 (N = 0) goes to (sigma : t : e) = (-1 : 4 : -3)", A[1] + 4*A[0], A[2] - 3*A[0])
A = entry(X*X*3, Y, 3*X*Y); show("order 3 (D = 0) goes to (0 : 1 : -2)", A[0], A[2] + 2*A[1])
show("order 4 (n = 0) goes to (1 : 0 : -1)", *(P({m: c for m, c in z.items() if not m[2]}) for z in (T, E + S)))


def order(s, t, e):
    x, y, a, b = curve(Q(s), Q(t), Q(e)); R, k = (x, y), 1; assert 4*a**3 + 27*b*b
    while not (R[0] == x and R[1] == -y):
        l = (3*x*x + a)/(2*y) if R == (x, y) else (R[1] - y)/(R[0] - x); z = l*l - x - R[0]; R = z, l*(x - z) - y; k += 1
    return k + 1
Z = (33, 4, 1)
print("example (sigma, t, e) = (33, 4, 1): a, b =", a.at(*Z), b.at(*Z), "; P, 2P, 3P, 4P =", *("(%s, %s)" % (x.at(*Z), y.at(*Z)) for x, y in ((x0, y0), (x1, y1), (x3, y3), (x2, y2))),
      "; w, F, H =", w.at(*Z), F.at(*Z), (t2*F).at(*Z), "; sigma', t', e' =", *step(*Z))
print("(6 : 1 : 1) has order", order(6, 1, 1), "; steps:", step(6, 1, 1), step(3, 2, -4), step(3, -4, 2))

# A group on four roots with a 3-cycle (one root), a transposition (two simple roots) and an element without fixed point (no root) is S4.
al, be, roots = 2, 3, {}
h = lambda z: (be - (1 + al)*z - z*z)**2 - 4*al*z**3
dh = lambda z: -2*(be - (1 + al)*z - z*z)*(1 + al + 2*z) - 12*al*z*z
for p in (p for p in range(5, 200) if all(p % d for d in range(2, p))):
    r = [z for z in range(p) if h(z) % p == 0]
    if all(dh(z) % p for z in r): roots.setdefault(len(r), []).append(p)
print("fibre over alpha = 2, beta = 3; number of roots -> primes:", {k: v[:4] for k, v in sorted(roots.items())})
print("Galois group S4:", {0, 1, 2} <= set(roots))
