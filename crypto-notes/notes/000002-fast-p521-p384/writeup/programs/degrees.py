#!/usr/bin/env python3
"""Degrees of the graphs in appendix D, "Six reductions", over a prime field: python3 degrees.py [32003|p384|p521] [seed]
The degree of a graph is the number of solutions of a generic affine-linear section. Any section with finitely many solutions
gives a lower bound, which is the direction the bound on reductions needs. Needs sympy."""
import random, sys, itertools
import sympy as sp
P = {'p384': 2**384 - 2**128 - 2**96 + 2**32 - 1, 'p521': 2**521 - 1}
name = sys.argv[1] if len(sys.argv) > 1 else '32003'
p = P.get(name) or int(name); random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
X, N, L, Z = sp.symbols('X N L Z')
X1 = L**2 - 2*N**2*X
N1 = 2*L**3 - 6*L*N**2*X + N**4
L1 = sp.expand((L**2 - 3*N**2*X)**2 + L*N1)
c = lambda: random.randrange(1, p)
aff = lambda vs: c() + sum(c()*v for v in vs)
def count(eqs, vs, what):
    G = sp.groebner(eqs, *vs, modulus=p, order='grevlex')
    assert G.is_zero_dimensional
    lead = [sp.Poly(g, *vs).monoms(order='grevlex')[0] for g in G.exprs]
    top = [min(m[i] for m in lead if sum(m) == m[i]) for i in range(len(vs))]
    n = sum(not any(all(a >= b for a, b in zip(e, m)) for m in lead) for e in itertools.product(*map(range, top)))
    print(f'{what}: {n} solutions', flush=True)
v3, v4 = (X, N, L), (X, N, L, Z)
count([f - aff(v3) for f in (X1, N1, L1)], v3, "free a, without Z'")
count([f + c()*N*Z - aff(v4) for f in (X1, N1, L1)] + [L - 3*X**2 + 3*Z**4], v4, 'a = -3, four targets')
count([f - aff(v4) for f in (X1, N1, L1, N*Z)], v4, "free a, with Z'")
count([X1 - c(), N1 - c(), L1 - c()], v3, "a fibre of the doubling map")
count([X1 - c(), N1 - c(), L1 - c()*X - c()], v3, "the section X' = c1, N' = c2, L' = c + d X")
