"""The squared length m of a share in units of one piece, for each way to share the key.

Run: python3 shares.py
"""
import math
from _sharing import best, best_by_matrix, even, whole, with_estimates
from _table import LEVEL, control, rows

estimated = {(r.t, r.n): with_estimates(r) for r in rows("ESTIMATES_65")}
print("T of N | pieces | whole, first signer | whole, balanced | even split | with estimates | best linear Gaussian sharing")
for t, n in [(2, 3), (3, 5), (4, 5), (4, 7), (5, 7), (5, 9), (6, 9), (7, 10), (8, 16)]:
    e = f"{estimated[t, n]:.2f}" if (t, n) in estimated else "-"
    print(f"{t} of {n} | {math.comb(n, t - 1)} | {whole(t, n)} | {-(-math.comb(n, t - 1) // t)} | {even(t, n):.2f} | {e} | {best(t, n):.2f}")
print("whole pieces at 3 of 5, by signer:", [math.comb(4 - r, 2 - r) for r in range(3)])
for t in (2, 3, 5, 8):
    limit = (1 + sum(math.sqrt(t / j) for j in range(1, t)))**2 / t**2
    print(f"T = {t}: best sharing {best(t, 40 * t):.3f} at N = {40 * t}, limit {limit:.3f} < 4")
print("best sharing at 3 of 25 and 3 of 64:", ", ".join(f"{best(3, n):.3f}" for n in (25, 64)))

print("energy of one piece against the room, sum of |s1|^2 / 32 + |s2|^2, and the part of s2")
energy = {}
for name, level, v1, v2 in [("stock 65", 65, 20 / 3, 20 / 3), ("rebalanced 65", 65, 13998 / 256, 552 / 256), ("stock 87", 87, 2, 2), ("category 3 in 87", 87, 261 / 256, 112 / 256)]:
    p = LEVEL[level]
    a, b = 256 * p["l"] * v1 / 32, 256 * p["k"] * v2
    energy[name] = p["tau"] * (a + b)
    print(f"{name}: tau times energy {energy[name]:.0f}, part of s2 {100 * b / (a + b):.0f}%")
for name in list(energy)[1:]:
    print(f"length of the shift at equal nonce width, {name} over stock 65: {math.sqrt(energy[name] / energy['stock 65']):.3f}")

assert all(abs(best(t, n) - best_by_matrix(t, n)) < 1e-9 for t, n in [(2, 3), (3, 5), (4, 7), (5, 7)])
print("the eigenvalue form equals the trace norm of the matrix at four sizes")
control("other weights change the norm", abs(best(3, 5, power=2) - best_by_matrix(3, 5)) > 0.1)
