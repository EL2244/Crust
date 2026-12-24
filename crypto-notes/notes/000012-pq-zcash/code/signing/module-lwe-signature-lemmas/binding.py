"""The fraction in Theorem 3, for a planted Module-LWE secret of typical size."""

from math import comb, e, log2, sqrt

ETA = 2  # the planted secret and error are uniform on [-ETA, ETA]
VALUES = range(-ETA, ETA + 1)
MEAN_SQUARE = sum(i * i for i in VALUES) / len(VALUES)
MEAN_ABS = sum(abs(i) for i in VALUES) / len(VALUES)


def report(name, n, q, k, l, tau, z1, z2):
    # u = (s, -1, -e), where s has k - 1 entries and e has l.
    ell = sqrt(z2**2 * (MEAN_SQUARE * (k - 1) * n + 1) + z1**2 * MEAN_SQUARE * l * n + tau / 4)
    # Side of the smallest coordinate cube around the sums u^T x, |x_j| <= 2 gamma_j.
    side = 4 * (z2 * (MEAN_ABS * (k - 1) * n + 1) + z1 * MEAN_ABS * l * n)
    print(name)
    print(f"  log2 q                 {log2(q):.1f}")
    print(f"  log2 |B_tau|^2         {2 * (log2(comb(n, tau)) + tau):.1f}")
    print(f"  fraction in Theorem 3  {4 * sqrt(e * (k + l + 1)) * ell / q:.2f}")
    print(f"  fraction with a cube   {side / q:.2f}")
    # Counting short vectors for a uniform key needs (4 z1 + 1)^l (4 z2 + 1)^k < q^k.
    print(f"  log2 count ratio       {l * log2(4 * z1 + 1) + k * log2(4 * z2 + 1) - k * log2(q):.1f}")


# Both bounds are the zeta of notes/keys/stock-verifier-key-shift.md.
report("ML-DSA-87", n=256, q=2**23 - 2**13 + 1, k=8, l=7, tau=60, z1=769_537, z2=769_537)

# Appendices A.1 and B of notes/keys/rerandomized-lattice-signature.md.
tau, beta, B, Z, gamma2, E0 = 44, 88, 2**23, 2**28 - 1, 639_368_526, 14_513_741
report(
    "Module-LWE signature, set II",
    n=512,
    q=12_439_554_041_857,
    k=6,
    l=5,
    tau=tau,
    z1=Z + tau * B + beta,
    z2=2 * gamma2 + 1 + tau * E0 + beta,
)
