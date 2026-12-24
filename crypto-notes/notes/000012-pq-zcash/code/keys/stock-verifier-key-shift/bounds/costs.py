# Computes the sizes, loop rates and thresholds of the opening and of Section H that are not part of Theorem 5.
# The entropy and redraw figures are estimates: they treat the coefficients of a signature as independent.
# Usage: python3 costs.py > costs.out (needs numpy).
from math import ceil, comb, log, log2
import numpy as np

n, q = 256, 8380417
gamma1, gamma2, g = 2**19, (q - 1) // 32, 2**18


def uniform(lo, hi):
    """The uniform distribution on [lo, hi], as (offset, probabilities)."""
    return lo, np.full(hi - lo + 1, 1 / (hi - lo + 1))


def add(*parts):
    """The distribution of a sum of independent integers, each part given with its multiplicity."""
    size = sum(m * (len(p) - 1) for (_, p), m in parts) + 1
    pad = 1 << (size - 1).bit_length()
    f = np.ones(pad // 2 + 1, dtype=complex)
    for (_, p), m in parts:
        f *= np.fft.rfft(p, pad) ** m
    return sum(m * lo for (lo, _), m in parts), np.clip(np.fft.irfft(f, pad)[:size], 0, None)


def signed(lo, hi):
    """A uniform value on [lo, hi] times a fair sign: one term of a coefficient of a product with the challenge."""
    top = max(-lo, hi)
    p = np.zeros(2 * top + 1)
    p[lo + top : hi + top + 1] += 0.5 / (hi - lo + 1)
    p[-hi + top : -lo + top + 1] += 0.5 / (hi - lo + 1)
    return -top, p


entropy = lambda p: float(-np.sum(p[p > 0] * np.log2(p[p > 0])))


def report(name, k, l, eta, tau, omega, digest, B):
    beta, E0 = tau * eta, 2**12 - eta
    Zmax = gamma1 - 2 * beta - 1 - tau * B
    rk, sig = 320 * k, digest + 640 * l + omega + k
    print(f"== set {name}, B = {B}")
    print(
        f"bytes: rk {rk}, signature {sig}, tag 32, action {rk + sig + 32} ({(rk + sig + 32) / 96:.1f} times 96); "
        f"export of t {23 * 32 * k}, reply {digest + 19 * 32 * l}; two shifted keys with signatures {2 * (rk + sig)}"
    )
    print(
        f"entropy of the shift {l * n * log2(2 * B):.1f} bits, of rk {k * n * log2(1022):.1f} bits; "
        f"largest cr {tau * B}"
    )
    accept = ((2 * (g - beta) - 1) / (2 * g)) ** (l * n) * (16 * (2 * (gamma2 - beta) - 1) / q) ** (k * n)
    print(f"trials: mean {1 / accept:.2f}, 99th percentile {ceil(log(0.01) / log(1 - accept))}")
    # One coefficient of z' = z + cr, and the chance that it exceeds the cap.
    lo, z = add((uniform(-(g - beta - 1), g - beta - 1), 1), (signed(-B, B - 1), tau))
    inside = np.abs(np.arange(lo, lo + len(z))) <= Zmax
    over = 1 - (1 - float(z[~inside].sum())) ** (l * n)
    # A hint is set when ce carries Az - ct, whose low part is uniform below gamma2 - beta, out of its arc.
    lo, ce = add((signed(-E0, E0 - 1), tau))
    cross = np.clip(np.abs(np.arange(lo, lo + len(ce))) - beta - 0.5, 0, None) / (2 * (gamma2 - beta) - 1)
    p = float(np.sum(ce * cross))
    weight = np.array([comb(k * n, i) * p**i * (1 - p) ** (k * n - i) for i in range(omega + 1)])
    many = 1 - float(weight.sum())
    redraw = 1 - (1 - over) * (1 - many)
    print(
        f"mean hints {k * n * p:.1f}; estimated redraw rate {100 * redraw:.2f}% "
        f"(cap {100 * over:.2f}%, hints {100 * many:.2f}%)"
    )
    w = weight / weight.sum()
    hints = entropy(w) + float(sum(w[i] * log2(comb(k * n, i)) for i in range(omega + 1)))
    bits = k * n * log2(1022), 8 * digest, l * n * entropy(z[inside] / z[inside].sum()), hints
    print(
        "entropy in bytes: rk {:.0f}, digest {:.0f}, response {:.0f}, hints {:.0f}; ".format(*(b / 8 for b in bits))
        + f"rk and signature {sum(bits) / 8:.0f}"
    )


report(87, 8, 7, 2, 60, 75, 64, 3456)
report(65, 6, 5, 4, 49, 55, 48, 4080)

rate = 247 / 20247  # redraws per attempt in reference/test.out, set 87
print(f"== redraws at the measured rate of set 87, {100 * rate:.2f}%")
print(
    f"drafts redrawn under one sighash: 4 actions {100 * (1 - (1 - rate) ** 4):.1f}%, 50 actions {100 * (1 - (1 - rate) ** 50):.0f}%; "
    f"both of two attempts fail {rate**2:.1e}"
)

print("== log2 of the number of queries at which a term reaches 1, for 2^30 keys")
challenges = log2(comb(n, 60)) + 60
print(f"collisions, Q^3 / 2^256: {256 / 3:.1f}; seeds of 256 bits, 17 Q^2 N / 2^256: {(256 - 30 - log2(17)) / 2:.1f}")
print(
    f"challenges, 2^{challenges:.1f}: Theorem 1, 2 N Q^2: {(challenges - 31) / 2:.1f}; Theorem 2, 8 Q^2: {(challenges - 3) / 2:.1f}"
)
print(f"Proposition 7(c), 5 qF sqrt(N) / 2^128: {128 - 15 - log2(5):.1f}")
print("== log2 of side terms")
print(f"term in qs over seed term, qs = 2^64, 256-bit seeds: {log2(9) + 64 - 256:.1f}")
print(
    f"Q = 2^128, 2^30 keys, 384-bit seeds: seed term {log2(17) + 256 + 30 - 384:.1f}, term in qs {log2(17 * 9) + 256 + 30 + 64 - 512:.1f}"
)
print(f"eps_F at qF = 2^128, qc = 2^64: {log2(13) + 128 + 32 - 256:.1f}")
print("== the spend proof")
print(f"extractor at round error 2^-132, 10 Q^2 eps reaches 1 at log2 Q = {(132 - log2(10)) / 2:.1f}")
print(f"circuit against a whole verifier: adders {100 * 525 / 625:.0f}%, product lane {100 * 249 / 256:.0f}%")
print("== log2 of terms for 2^128 classical queries, 2^30 keys, 256-bit seeds")
print(
    f"seed term, 2 Q N / 2^256: {1 + 128 + 30 - 256}; Proposition 7(c), 5 qF N / 2^256: {log2(5) + 128 + 30 - 256:.1f}"
)
print("== the LWE term with eps_LWE = time / 2^229, 2^30 keys")
static, adaptive = 4 + 30 - 229, 1 + 30 - 229  # log2 of 16 N / 2^229 and of 2 N / 2^229
print(f"static, time Q = 2^127: log2 {static + 127}")
print(f"time 4 Q^2, reaches 1 at log2 Q: static {-(static + 2) / 2:.1f}, adaptive {-(adaptive + 2) / 2:.1f}")
print(f"time Q times 2^94 programmed points, static, reaches 1 at log2 Q: {-(static + 94)}")
