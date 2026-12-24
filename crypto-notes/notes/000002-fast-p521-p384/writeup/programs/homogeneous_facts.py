# homogeneous_facts.py: the polynomial facts behind the homogeneous counts (sympy), and that the counts are attained.
from sympy import symbols, expand, gcd, discriminant, Poly, factor, simplify
def linear_coprime(f, x):
    p = Poly(f, x); assert p.degree() == 1; return gcd(*p.all_coeffs()).is_number
def ok(name, c):
    print(('ok   ' if c else 'FAIL ') + name); assert c
# 1. doubling
X, N, L, Z = symbols('X N L Z'); g, A = N**2, L**2; v = g*X; D = A - 3*v
X1, N1 = expand(A - 2*v), expand(2*L*D + g**2); L1 = expand(D**2 + L*N1)
ok("X', N' linear in X with coprime coefficients", linear_coprime(X1, X) and linear_coprime(N1, X))
ok("disc_X L' = 36 N^4 L (L^3 - N^4)", expand(discriminant(L1, X) - 36*N**4*L*(L**3 - N**4)) == 0)
ok("content of L' in X is 1", gcd(gcd(*Poly(L1, X).all_coeffs()[:2]), Poly(L1, X).all_coeffs()[2]).is_number)
ok("six products with mixed weights: N' = (g+D-L)(g-D+L) + D^2 + A", expand(N1 - ((g+D-L)*(g-D+L) + D**2 + A)) == 0)
# 2. mixed addition over one denominator
h, r = symbols('h r'); I = h**2; J = 4*h*I; B = 4*X*I; E = r**2 - J - 3*B
X3, N3 = expand(E + B), expand(2*(r*E + N*J)); L3 = expand(E*(E - J) + r*N3)
x1, y1, x2, y2 = X, N/2, X + h, (N + r)/2                       # both points affine on one curve
a = (y2**2 - y1**2 - x2**3 + x1**3)/(x2 - x1); lam = (y2 - y1)/(x2 - x1); x3 = lam**2 - x1 - x2; y3 = lam*(x1 - x3) - y1; Z3 = -2*h
ok("addition: X', N', L' are the sum over Z' = -2h", simplify(X3 - x3*Z3**2) == 0 and simplify(N3 - 2*y3*Z3**3) == 0 and simplify(L3 - (3*x3**2 + a)*Z3**4) == 0)
ok("addition: X', N' linear in X, L' linear in N, coprime coefficients", linear_coprime(X3, X) and linear_coprime(N3, X) and linear_coprime(L3, N))
print("     X' =", X3, "\n     N' =", N3, "\n     L' mod r =", factor(L3.subs(r, 0)), ";  L' mod h =", factor(L3.subs(h, 0)), ";  coefficient of N:", Poly(L3, N).all_coeffs()[0])
c, d = J*(N + E), E*(r - J)
ok("mixed weights: N' = 2c + 2d, L' = (E - N')(E + N' - r) + d + N'^2", expand(N3 - 2*c - 2*d) == 0 and expand(L3 - ((E - N3)*(E + N3 - r) + d + N3**2)) == 0)
# 3. a step of a run
x, y, y0, H, ZZ, ZZZ, al, be = symbols('x y y0 H ZZ ZZZ alpha beta')
P = x*ZZ - X; R = (y + y0)*ZZZ - H; V = X*P**2 + P**3; Xn = R**2 + P**3 - 2*V; Dn = Xn - V; Hn = -R*Dn
z = symbols('z'); s = {ZZ: z**2, ZZZ: z**3}; xa, ya = X/z**2, (H - y0*z**3)/z**3; l = (y - ya)/(x - xa); xs = l**2 - xa - x; ys = l*(xa - xs) - ya
Zn = z*P.subs(s)
ok("run: X' and Y' = H' - y ZZZ' are the sum over Z' = ZP", simplify(Xn.subs(s) - xs*Zn**2) == 0 and simplify(Hn.subs(s) - y*Zn**3 - ys*Zn**3) == 0)
p, q = symbols('P R')
Xp, Dp = q**2 - p**2*(p + 2*X), q**2 - p**2*(2*p + 3*X)
ok("run: X' = R^2 - P^2(P + 2X), D' = R^2 - P^2(2P + 3X), X' - D' = P^2 (P + X)", expand(Xn - Xp.subs({q: R, p: P})) == 0 and expand(Dn - Dp.subs({q: R, p: P})) == 0)
co = Poly(expand(al*Xp + be*Dp), q).all_coeffs(); print(f"     alpha X' + beta D' = ({co[0]})*R**2 - {factor(-co[-1])}")
grades = dict(x=(0, 2), y=(0, 3), ZZ=(2, 0), ZZZ=(3, 0), X=(2, 2), H=(3, 3))
ok("run: no two inputs have grades that add up to (6, 4)", all((a_[0] + b_[0], a_[1] + b_[1]) != (6, 4) for a_ in grades.values() for b_ in grades.values()))
