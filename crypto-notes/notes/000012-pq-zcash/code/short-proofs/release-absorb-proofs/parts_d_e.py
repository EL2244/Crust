"""Numbers of Parts D and E, in floating point."""
from math import comb, exp, lgamma, log, log2, pi, sqrt
import numpy as np

# An upper bound on Phi at each tau used. For s in [s0, s1], the fact on offsets gives
# F(s, tau) <= E |cos(tau g / sqrt(s1))|^(2 s0), summed from the Fourier series
# of |cos|^(2 s0). For s >= 12, bound |cos|^(2s) by a sum of Gaussians.
tau = np.arange(0.3, 3, 0.005)
spread = 1 + 2 * tau**2
bound = sum(np.exp(-12 * (j * pi) ** 2 / spread) for j in range(-9, 10)) / np.sqrt(spread)
k = np.arange(1.0, 41)
cuts = np.geomspace(1, 12, 5000)
for s0, s1 in zip(cuts, cuts[1:]):
    c0 = exp(lgamma(2 * s0 + 1) - 2 * lgamma(s0 + 1)) / 4**s0
    c = c0 * np.cumprod((s0 - k + 1) / (s0 + k))
    bound = np.maximum(bound, c0 + 2 * np.exp(-2 * np.outer(tau**2, k * k) / s1) @ c)
ends = np.maximum((1 + np.exp(-2 * tau**2)) / 2, spread**-0.5)
Phi = ends + 1.9e-4
assert (bound <= Phi).all()
print(f"Phi exceeds its two end cases by at most {(bound - ends).max():.5f}; 0.00019 is used below")


def largest(ok, hi):
    lo = 0.01
    for _ in range(40):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if ok(mid) else (lo, mid)
    return lo


def log2_A(D, w, omega=0, outputs=0):
    """A_D(w), or A_D^L if omega > 0."""
    assert tau[0] ** 2 >= 6 * omega
    wrap = 3 * outputs * np.exp(-2 * tau**2 / omega**2) if omega else 0
    return min(0, (2 * tau**2 * w + wrap + D * np.log(Phi + 2.3 * omega)).min() / log(2))


print("\nLemma O at error 2^-133")
for D in (144, 160, 192, 256, 320):
    w = largest(lambda w: log2_A(D, w) <= -133, D / 2)
    spike = next(j for j in range(D) if sum(comb(D, i) for i in range(j + 1)) > 2 ** (D - 133))
    print(f"  D = {D}: w = {w:.3f}, one nonzero entry {spike}, loss at margin 1.4: {0.7 * D / w:.1f}")

print("\nTheorem J at error 2^-133, margin 1.4, m = 1, q = 2^14.4 eta")
RATIO, K = 2**14.4, 16
v = np.arange(0.1, 60, 0.01)
theta = sum(np.exp(-K * j * j * pi**2 / (2 * (1 + v))) for j in range(-9, 10))
not_good = (np.exp(v / (2 * K)) * theta / np.sqrt(1 + v)).min()
print(f"  K = {K}: 1 - gamma = {not_good:.4f}")
for full, D1, D2, G in ((0, 320, 135, 135), (0, 384, 135, 135), (1, 320, 265, 137), (1, 384, 265, 137)):
    omega = lambda w: sqrt(4 / w + 16) / RATIO

    def error(w):
        e = 2.0**-G + 1.5**G * 2 ** log2_A(D1, w, omega(w), D1 + D2 - 1) / 2
        gamma = 1 - not_good - 2 * exp(-RATIO**2 * w / (32 * (K + 1)))
        return log2(e + full * (1 - gamma / 2) ** D2)

    w = largest(lambda w: error(w) <= -133, D1 / 2)
    assert 16 * (K + 1) * 4 / w <= RATIO**2
    loss = (K if full else 1) * 1.4 * D1 * D2 / w
    print(f"  {'full ' if full else 'block'} ({D1}, {D2}), G = {G}: w = {w:.2f}, 2.3 omega = {2.3 * omega(w):.1e},"
          f" {D1 + D2 - 1} outputs, loss 2^{log2(loss):.2f} (root {sqrt(loss):.0f}),"
          f" challenge for 2^18 entries {4 * sqrt(D1 * D2 * 2**18) / 8000:.0f} kB")
print(f"  sup-norm test at (213, 134): {213 + 134 - 1} outputs, challenge {2 * sqrt(213 * 134 * 2**18) / 8000:.0f} kB")
print(f"  dense challenge of 256 rows for 2^18 entries: {2 * 256 * 2**18 / 8e6:.1f} MB")

# L >= mbar (t/w)^mu, and dropping the terms in log q only lowers the row count.
t, f = 150, 2
least = min(t * f * t * mu * t * w * w / (1 - t * (f * t + 1) * (t / w) ** mu)
            for mu in range(1, 200) for w in range(t + 1, 3000) if t * (f * t + 1) * (t / w) ** mu < 1)
print(f"\nHQ' at t = t' = 150, f = 2: outputs are inputs only if mbar > 2^{log2(least):.2f}")
Q = 2**10
print(f"Theorem Dg at r = 64, Q = 2^10: constant 2^{log2(76 * 64 * (Q + 1) * (Q + 64) / Q**2):.2f},"
      f" runs {(4.5 * sqrt(log(128) * (Q + 1) * (Q + 64)) + 4.1) / Q:.1f} Q / sqrt(b)")
print(f"Mode D: constant of delta_h(2Q, T', 2 eps) from 2^12.5 is 2^{12.5 + 3:.1f}, against 2^{log2(16 * 4):.0f} in mode A")


def collapse(Q, b, w):
    """The two-stage bound at width w, for 22 Q / sqrt(b) runs, 4.1 / sqrt(b) before submission, of Q calls each."""
    beta = sqrt((4 / 3 * (4.1 / sqrt(b) * Q + 2) ** 3 + 2) / 2**w)
    u = 1.75 * (22 * Q / sqrt(b) * Q + 1) / 2 ** (w / 2)
    return beta**2 + 6 * beta * u + 3 * u**2


Q, eps = 2.0**64, 2.0**-150
b = 2**15.5 * Q**2 * eps
runs = 22 * Q / sqrt(b)
width = next(w for w in range(128, 512) if collapse(Q, b, w) <= 1 / 8)
print(f"  at eps = 2^-150, Q = 2^64: {runs * sqrt(eps):.3f} / sqrt(eps) = 2^{log2(runs):.1f} runs,"
      f" digests of {width} bits at J = 1")
print(f"  at 256 bits, b = 1/2, J = 1: Q up to 2^{largest(lambda x: collapse(2**x, 1 / 2, 256) <= 1 / 8, 128):.2f}")
