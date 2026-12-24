"""Constants of Sections B and C of "A hiding release for lattice merge proofs"."""

from math import log, log2, pi, sqrt

n, N = 2**11, 2**17
log_p = 254
b_z = sqrt(2**42 - 1)
unit = 5461 * N  # mean squared norm of a column of uniform bytes

print("Admissible inputs, with three sets of the largest degree")
bits = 64 * (6 * N + 36 * n) / unit
kappa, m = 1.208, 28 * n
idle = 64 * kappa * m * 8**2 / (2 * pi) / unit
T = 64 * sum(t + 2 for t in (6.4, 5.95, 1.3)) + 0.14
F = sum(sqrt(64 * (f + 1.04 * 2)) for f in (6.2, 6.0, 1.65)) + 0.1
print(f"  fourth block: bits {bits:.6f}, with typical idle cells {bits + idle:.6f}")
print(f"  T = {T:.2f}, F = {F:.3f}, l = {3 * 1.5 + 0.07:.2f}")


def fold_bound(k, a=0.0748, T=1257.8, F=61.32, ell=4.57):
    """Lemma 1 at failure probability 2^-k, plus the norm of the extra column."""
    u = 2 * a * ell
    psi = (-log(1 - u) - u) / (2 * u * u)
    square = 2 * T + 2 * (k * log(2) + 4 * a * a * F * F * psi) / a
    return sqrt(square * unit) + 6 * sqrt(N)


print(f"  root mean square of the fold {sqrt(2 * T * unit):,.0f}")
for k in (131, 134):
    best = min((fold_bound(k, a / 10**4), a / 10**4) for a in range(600, 900))
    print(f"  bound at 2^-{k}: {fold_bound(k):,.0f} at a = 0.0748; {best[0]:,.0f} at a = {best[1]}")
print(f"  b_z = {b_z:,.0f}")

# Each set in a block of its own, with the caps on sets of Part 4 of the lattice merge proof.
T6 = 64 * (6.4 + 5.95 + 1.3 + 3 * 2.05) + 0.14
F6 = sum(sqrt(64 * f) for f in (6.2, 6.0, 1.65, 2.13, 2.13, 2.13)) + 0.1
six = min(fold_bound(131, a / 10**4, T6, F6, 4.57 + 3 * 1.35) for a in range(200, 570))
print(f"  six blocks: bound {six:,.0f}, whose square exceeds b_z^2 by {(six / b_z) ** 2 - 1:.0%}")

print("Lemmas 2 and 3 (log2)")
print(f"  mean excess {256 * log_p + 6 + n * log2(8.0**-14 + 2.0**-500):.0f}")
print(f"  smoothing error of the kernel {log2(2 * m) - 64 * pi / log(2):.1f}")
print(f"  atypical share {-m / 2 * (kappa - 1 - log(kappa)) / log(2):.1f}")
print(f"  mean divergence {6 + 8 * log_p - 124 * 256}")

print("Theorem 6")
s, s0, ln_M = 150, 8750, 0.261
print(f"  width left for smoothing {(s**-2 + 4250 / s0**2) ** -0.5 / 17:.3f}, against 5.86")
print(f"  norm of v at most {32 * b_z / sqrt(sum(256**t for t in range(6))):.3f}")
t = s0**2 * ln_M / (2 * pi) - 63.9**2 / 2
print(f"  clipping 2^{log2(1.01) - pi * (t / (s0 * 63.9)) ** 2 / log(2):.2f}")
print(f"  powers of p: {146 + 16 * 319 + 5 * 320 + 320} real, {22 * 256 + 131 + 1407} simulated")
print(f"  24 smoothing terms 2^{log2(24 * 1.01 * N) - 154.6:.2f}")
keep = (1 + 2**-21) ** -2047
print(f"  Y in range with probability {keep:.5f}; seven restarts 2^{7 * log2(0.001):.1f}")
print(f"  stated bound: 2^{log2(200) - 129.6:.2f} to the simulator, 2^{log2(400) - 129.6:.2f} between two inputs")
for k in (131, 134):
    abort = 1.001 * 2.0**-k
    l1 = abort + 2**-132.9 + 2.0**-144
    d1 = l1 + abort
    print(
        f"  abort 2^-{k}: views 2^{log2(l1):.3f}, one run 2^{log2(d1):.2f}, two inputs at seven runs 2^{log2(14 * d1):.2f}"
    )

print("Seeded randomness")
q = 10**7 / 16
print(f"  2^{log2(q):.2f} blocks, switching loss 2^{2 * log2(q) - 129:.1f}")
