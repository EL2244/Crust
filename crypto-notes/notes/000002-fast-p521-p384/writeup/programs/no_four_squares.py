#!/usr/bin/env python3
"""Which members of the net <e^3 s, F^2, t^2 F> are products of two quadratic forms?  (s = sigma, F = s e - (e+t)^2)
For every quadric q over F_p, up to scale, solve the linear system q*r = a F^2 + b t^2 F + c e^3 s in (r, a, b, c).
Usage: no_four_squares.py p [p ...]     Standard library only."""
import sys, itertools
def mons(d): return [(i, j, d - i - j) for i in range(d, -1, -1) for j in range(d - i, -1, -1)]   # s, t, e
M2, M4 = mons(2), mons(4); I4 = {m: i for i, m in enumerate(M4)}
def mul(f, g):
    r = {}
    for m, c in f.items():
        for n, d in g.items():
            k = tuple(x + y for x, y in zip(m, n)); r[k] = r.get(k, 0) + c * d
    return r
F = {(1, 0, 1): 1, (0, 2, 0): -1, (0, 1, 1): -2, (0, 0, 2): -1}
T = [mul(F, F), mul({(0, 2, 0): 1}, F), {(1, 0, 3): 1}]
def kernel(A, p):
    A = [r[:] for r in A]; n = len(A[0]); piv = []; k = 0
    for c in range(n):
        j = next((j for j in range(k, len(A)) if A[j][c]), None)
        if j is None: continue
        A[k], A[j] = A[j], A[k]; iv = pow(A[k][c], -1, p); A[k] = [x * iv % p for x in A[k]]
        for j in range(len(A)):
            if j != k and A[j][c]: m = A[j][c]; A[j] = [(x - m * y) % p for x, y in zip(A[j], A[k])]
        piv.append(c); k += 1
    return [[1 if i == f else (-A[piv.index(i)][f] % p if i in piv else 0) for i in range(n)] for f in range(n) if f not in piv]
name = lambda q: " + ".join(f"{c}*" + "".join(v * k for v, k in zip("ste", m)) for c, m in zip(q, M2) if c)
for p in map(int, sys.argv[1:] or [5, 7]):
    base = [[0] * 6 + [-t.get(m, 0) % p for t in T] for m in M4]; n = 0; with_c = []; factors = []
    for lead in range(6):
        for rest in itertools.product(range(p), repeat=5 - lead):
            q = (0,) * lead + (1,) + rest; n += 1; A = [r[:] for r in base]
            for j, m in enumerate(M2):
                for c, k in zip(q, M2):
                    if c: A[I4[tuple(x + y for x, y in zip(m, k))]][j] = c
            K = kernel(A, p)
            if K: factors.append(q)
            with_c += [(name(q), name(v[:6]), v[6:]) for v in K if v[8]]
    Fv = [F.get(m, 0) % p for m in M2]
    other = [q for q in factors if len(kernel([[a, b, c] for a, b, c in zip(q, Fv, [0, 0, 0, 1, 0, 0])], p)) == 0]
    print(f"p={p}: {n} quadrics; {len(factors)} divide a member; outside the pencil <F, t^2>: {[name(q) for q in other]}")
    print("   splittings with c != 0 (q, r, (a,b,c)):", with_c)
