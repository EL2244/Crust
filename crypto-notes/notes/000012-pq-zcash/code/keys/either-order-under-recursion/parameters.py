"""Figures for the twice-shifted key (Appendix B), from its parameters."""

from math import ceil, comb, e, exp, lgamma, log, log2

q, n, k, l = 8380417, 256, 8, 7  # ring and matrix of ML-DSA-87
gamma2, weight = 261888, 60  # rounding; nonzero coefficients of a challenge
gamma, margin = 3 * 2**17, 240  # masks; bound on c(s + a)
width = 8188  # values of r and of e: -4094..4093
Z, U, hints = 523657, 392960, 120  # the verifier's bounds


def trials(g):
    """Mean number of trials for masks on (-g, g], taking v as uniform."""
    pz = (2 * (g - margin) - 1) / (2 * g)
    pv = 16 * (2 * (gamma2 - margin) - 1) / q
    return pz ** (-l * n) * pv ** (-k * n)


def excess(d):
    """E max(S - d, 0), for S a centered sum of 60 uniform values from a range of 8188."""
    m = weight * (width - 1) // 2 - d
    total = sum((-1) ** i * comb(weight, i) * comb(m - i * width + weight, weight + 1) for i in range(m // width + 1))
    return total / width**weight


def leaves_box(box, bound):
    """Pr[|y + S| > bound] for y uniform on -box..box."""
    return 2 * excess(bound - box) / (2 * box + 1)


def binomial_tail(count, p, cap):
    return sum(
        exp(lgamma(count + 1) - lgamma(i + 1) - lgamma(count - i + 1) + i * log(p) + (count - i) * log(1 - p))
        for i in range(cap + 1, count + 1)
    )


print(f"tries per shifted key: {(1022 * width / q) ** (-k * n):.2f}")
print(f"trials per signature: {trials(gamma):.2f}")
print(f"99th percentile of trials: {ceil(log(0.01) / log(1 - 1 / trials(gamma)))}")

short = l * binomial_tail(264, 1 - width / 2**13, 264 - n)  # more than 8 of 264 numbers rejected
limit = 2**16 // l  # the masks' counters have two bytes
print(
    f"log2 of a try that runs out of numbers: {log2(short):.1f}; limit on trials {limit}, "
    f"reached with log2 {limit * log2(1 - 1 / trials(gamma)):.1f}"
)

pz = l * n * leaves_box(gamma - margin - 1, Z)
pu = k * n * leaves_box(gamma2 - margin - 1, U - 1)
ph = binomial_tail(k * n, 2 * excess(margin) / (2 * (gamma2 - margin) - 1), hints)
print(
    f"log2 of refusal: z' {log2(pz):.1f}, u {log2(pu):.1f}, hints {log2(ph):.1f}, " f"in all {log2(pz + pu + ph):.1f}"
)

chi = n * log2((2 * gamma) ** -l + ((4 * gamma2 + 1) / q) ** k)
print(f"log2 of chi-bar: {chi:.3f}")
print(
    f"norms of a forgery: {Z + weight * 4098} and {U + weight * 6146}; "
    f"ML-DSA-87 states {2 * gamma2 + 1 + weight * 2**12}"
)
print(f"norms from a second signature: {2 * Z} and {2 * U}; " f"ML-DSA-87 states {2 * (2**19 - 120)}")
svp = 229  # log2 of the quantum core-SVP cost of ML-DSA-87's Module-LWE instance
print(
    f"loss on SelfTargetMSIS, log2: one device opened {log2(2 * e * (256 + 2)):.1f}, "
    f"a thousand {log2(2 * e * (256000 + 2)):.1f}"
)
for name, slots in ("2^30 slots", 2**30), ("and 2^40 dummies", 2**30 + 2**40):
    loss = log2(4 * e * slots)
    print(
        f"{name}, log2: loss on Module-LWE {loss:.1f}, term for seeds 1 at {(256 - log2(44 * 9 * slots)) / 2:.1f}, "
        f"Module-LWE term at time 4Q^2 1 at {(svp - loss - 2) / 2:.1f}"
    )
Q = 128
print(
    f"hiding at 2^{Q} queries, log2: programming {log2(19) + 2 * Q - 6143 / 4:.1f}, "
    f"seeding {log2(24) + Q - 256:.1f} plus half the log of the number of rows"
)
print(f"  Module-LWE at time Q: {1 + Q - svp} for each shifted key; time 4Q^2 is 2^{2 + 2 * Q}")
print(
    f"bytes: key {10 * k * n // 8}, signature {64 + 20 * l * n // 8 + hints + k}, "
    f"two rows and a word {2 * (10 * k * n // 8 + 64 + 20 * l * n // 8 + hints + k) + 32}, "
    f"export {23 * k * n // 8 + 64}"
)
