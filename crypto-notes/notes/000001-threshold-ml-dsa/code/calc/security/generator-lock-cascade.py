#!/usr/bin/env python3
"""Graupel's lock at full size (960 ternary values), the coordinator alone, one empty secret below the top digit.
It returns v' = v - d p^2 on accepted attempts and solves for the top digit's secret by least squares. Control: a sound secret.
Run: python3 code/calc/security/generator-lock-cascade.py   (numpy; a minute). Expected: counts of attempts, None for the control, PASS."""
import numpy as np, sys
p, W, n = 769, 2048, 960
rng = np.random.default_rng(3)
def run(empty, m, bits, d, most):
    M, cell = -(-256 // bits)*m, W >> bits
    D0 = rng.choice([-1,0,1], n, p=[.25,.5,.25]); D1 = 0*D0 if empty else rng.choice([-1,0,1], n, p=[.25,.5,.25]); G = 1e-9*np.eye(n); h = np.zeros(n); signed = 0
    for att in range(1, most+1):
        B0, B1 = rng.integers(-384,385,(M,n)), rng.integers(-384,385,(M,n)); s = rng.integers(0, 1 << bits, M)
        V = np.rint(((B0@D0)*d/p**2 + (B1@D1)*d/p)*W + s*cell + rng.normal(0, 4.250945*np.sqrt(m), M)) % W
        signed += bool((np.rint(V/cell) % (1 << bits) == s).all())
        y = (V + cell/2) % cell - cell/2; A = B0*(d/p**2*W); G += A.T@A; h += A.T@y
        if (np.rint(np.linalg.solve(G, h)) == D0).all(): return att, signed
    return None
ok = True
for m, bits, d in ((17, 3, 2), (17, 3, 1), (3, 4, 1)):
    a = [run(True, m, bits, d, 60) for _ in range(4)]; print(f"{m} signers, shift {d} p^2: (attempts, attempts whose strings all decode)", a); ok &= all(a)
c = [run(False, 17, 3, 1, 40), run(False, 17, 3, 2, 40)]; print("sound secret:", c); ok &= not any(c); print("PASS" if ok else "FAIL"); sys.exit(not ok)
