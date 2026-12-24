#!/usr/bin/env python3
"""The table of appendix D, "Multiplications and squarings": each form is run on free X, N, L, Z over the rationals, with g = N^2
in the state, compared with the targets, and its multiplications (M) and squarings (S) are counted. Needs sympy."""
from sympy import symbols, expand, Rational
X, N, L, Z = symbols("X N L Z"); half = Rational(1, 2); count = [0, 0]
def M(a, b): count[0] += 1; return expand(a*b)
def S(a): count[1] += 1; return expand(a*a)
def targets(X, N, L):
    N1 = 2*L**3 - 6*L*N**2*X + N**4
    return [expand(f) for f in (L**2 - 2*N**2*X, N1, (L**2 - 3*N**2*X)**2 + L*N1, N1**2)]
def step(m, X, L, g):
    "X', N', L', g' with m = 2, 1 or 0 multiplications"
    A = S(L); gg = S(g) if m < 2 else None
    v = M(g, X) if m > 0 else half*(S(g + X) - gg - S(X))
    D = A - 3*v; DD = S(D)
    N1 = M(g - L + D, g + L - D) + A + DD if m == 2 else S(L + D) - A - DD + gg
    g1 = S(N1)
    return [expand(f) for f in (A - 2*v, N1, DD + half*(S(L + N1) - A - g1), g1)]
for m in (2, 1, 0):
    count[:] = [0, 0]; r = step(m, X, L, N**2); assert r == targets(X, N, L); alone = tuple(count)
    assert -M(N, Z) == -N*Z; with_z = tuple(count)
    # two doublings: the second is the same step on new free values; Z'' = N N' Z from one squaring and one multiplication
    count[:] = [2*alone[0], 2*alone[1]]
    assert M(half*(S(N + r[1]) - N**2 - r[3]), Z) == expand(N*r[1]*Z)
    print("%dM + %dS | with Z': %dM + %dS | Z every second doubling: %.1fM + %.1fS" % (*alone, *with_z, count[0]/2, count[1]/2))
