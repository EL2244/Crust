"""Opening sizes and binding bounds for the hash-chain commitment to a line."""

from math import comb, factorial, log2, sqrt

DEGREE = 16  # degree of K over F; |F| = 256, so a symbol is one byte
SIGMA = 2 * DEGREE - 1


def heights(v, w, total):
    """The number of ways to give v chains heights in 0..w with this sum."""
    return sum(
        (-1) ** k * comb(v, k) * comb(total - k * (w + 1) + v - 1, v - 1) for k in range(min(v, total // (w + 1)) + 1)
    )


def sharing(nu):
    """The least l with 2^(384 + (128 - nu) l) / (l + 1)! at most 2^-128: when H' reads theta,
    at most l of the 2^384 pairs (rho, a) share a commitment, except with that probability."""
    l = 1
    while factorial(l + 1) * 2 ** ((nu - 128) * l) < 2 ** (384 + 128):
        l += 1
    return l


def report(node, v1, w1, v2, w2, E):
    n = v1 * w1
    omega = heights(v1, w1, n - E) * heights(v2, w2, E)
    bad = max(comb(x + v1 - 1, x) * comb(SIGMA - 1 - x + v2 - 1, v2 - 1) for x in range(SIGMA))
    eps = bad / omega  # Theorem 1, with pi = 1 / |Omega|
    parts = [(v1 + v2) * node, 2 * E, SIGMA - DEGREE, ((omega - 1).bit_length() + 7) // 8]
    # Theorem 1(i): the t at which t * slope + t^2 / 2^255 = 1/2.
    slope = max(eps, 2.0 ** (-8 * node))
    t = 1 / (slope + sqrt(slope**2 + 2.0**-254))
    print(f"{node}-byte nodes, (v1, w1, v2, w2, E) = {(v1, w1, v2, w2, E)}")
    print(f"  steps {n + v2 * w2}, opened {n}, roots at most {n + SIGMA - 1}")
    print(f"  log2 of: |Omega| {log2(omega):.2f}, heights that suit one lie {log2(bad):.2f}, epsilon {log2(eps):.2f}")
    print("  bytes: nodes {} + symbols {} + top {} + J {} =".format(*parts), sum(parts))
    print(f"  Theorem 1(i) reaches 1/2 at t = 2^{log2(t):.2f}")
    print(f"  Theorem 1(ii): 78 epsilon = 2^{log2(78 * eps):.2f}")
    l = sharing(8 * node)
    merge = v1 * (log2((w1 + 1) * l) - 8 * node)  # every pure chain merges with an earlier one
    print(f"  with H' reading theta, all slopes: l <= {l}, l epsilon = 2^{log2(l * eps):.2f}, merging 2^{merge:.0f}")


report(16, 22, 34, 23, 34, 194)
report(32, 20, 39, 21, 36, 243)

# For one a, some kappa has more than l of the 2^256 values of rho
# with probability at most 2^256 / (l + 1)!.
l = 1
while factorial(l + 1) < 2 ** (256 + 128):
    l += 1
print(f"one slope, random H_0: l <= {l} except with probability 2^-128")
