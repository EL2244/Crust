"""The sizes in Section G: slack, auxiliary modulus, primes and the last switch."""
from math import ceil, exp, factorial, isqrt, log, log2, pi, sin, sqrt

n, k, D, p = 2**15, 2, 3, 65537
BATCHES, EPS_C = 16, 2**-7


def median_norm(variance):
    """Median canonical norm, treating the n/2 conjugate pairs of embeddings
    as independent complex Gaussians."""
    return sqrt(n * variance * (log(n / 2) - log(log(2))))


def is_prime(t):
    return t > 1 and all(t % d for d in range(2, isqrt(t) + 1))


remainder = median_norm(1 / 12)  # a centered remainder, in units of qP

print("Folds, with T = qP/8S and the fourth-power shortness test")
for name, kappa, m0, h in [("ternary, keyed", 128, 5000, None),
                           ("monomial, keyed", 16, 500, 128),
                           ("monomial, key-free", 16, 256, 128)]:
    x = 1.0  # the tail parameter of Lemma 5, from Theorem 1(3)
    while BATCHES * kappa * (D + 4) * (n / 2) * x * exp(1 - x) > EPS_C:
        x += 0.01
    theta = 2 if h else 1
    phi1 = (n / 2) ** 0.25 * sqrt(2 * m0 if h else m0)
    S = 2 * (h or 1) * phi1
    delta_u, scale = 8 * S + 2, sqrt(n * x / 4)
    beta = (n * (2 + 1 / n) * (theta**2 * n * delta_u**2 / 4) ** k) ** (1 / (2 * k))
    q_aux = 2 * n * (S * delta_u * scale) ** (2 * k)
    added = (beta + S * scale) / (8 * S) / remainder
    print(f"  {name}: x {x:.1f}, log2 S {log2(S):.1f}, top bits {log2(delta_u):.1f}, "
          f"log2 Q0 {log2(q_aux):.1f}, added bits {log2(added):.1f}, "
          f"log2 of a lifted constant's norm {log2(S * p * scale):.1f}")
print(f"  log2 of the worst centered lift's norm: {log2(p / 2 / sin(pi / (2 * n))):.1f}")

print("Bits by which a test's bound exceeds the median norm")
for j in (1, 2, 3, 4):
    m_k = 1 if j == 1 else 2 + 1 / n if j == 2 else factorial(j) * j**j / (j - 1) ** (j - 1)
    bound = (n * m_k) ** (1 / (2 * j)) * sqrt(n / 12)  # m_k is Lemma 5's constant
    print(f"  trace test, k = {j}: {log2(bound / remainder):.1f}")
print(f"  coefficient ranges, remainder: {log2(0.5 / sin(pi / (2 * n)) / remainder):.1f}")
print(f"  coefficient ranges, ternary secret: {log2(1 / sin(pi / (2 * n)) / median_norm(2 / 3)):.1f}")
print(f"  tail bound at 2^-128: {log2(sqrt(n * (log(n / 2) + 128 * log(2))) / median_norm(1)):.1f}")
pairs = n // 2  # the trace is 2 (nv)^2 times a sum of Y^2 over exponential Y, with mean 2 and variance 20 each
nats = min(y + (2 * pairs - y * y) ** 2 / (40 * pairs) for y in (i / 100 for i in range(15000, 20000)))
print(f"  log2 of the chance that one large embedding doubles a trace: {log2(pairs * exp(-nats)):.0f}")

print("Primes and queries")
usable = [t for c in range(2**7, 2**9) if is_prime(t := c * 2**21 + 1)]
print(f"  primes 1 mod 2^21 between 2^28 and 2^30: {len(usable)}, with {sum(map(log2, usable)):.0f} bits in all")
print(f"  log2 of the sumcheck term 34/|E| and of the proximity term 2^21/|E| at 28 and 30 bits: "
      + "; ".join(f"e = {e}: {log2(34) - 28 * e:.0f}, {21 - 28 * e}, {21 - 30 * e}" for e in (5, 6)))
print("  primes 1 mod 2^21 below 2^24:", sum(is_prime(c * 2**21 + 1) for c in range(1, 8)))
queries = ceil(128 / -log2(3 / 4))
print(f"  {queries} queries open {queries / n:.2%} of the words, or {queries / (32 * n):.3%} with 32 rows joined")

print("Shortness test on the top limb, scaled to hold eight deviations of a folded coefficient")
low = 4 / 2**15 / sin(pi / (2 * n)) / sqrt(n * 26 / 4)  # centered low limbs at their worst, against phi0 B
print(f"  the low limbs add {low:.2%}; log2 of an overflow {log2(BATCHES * 128 * (D + 4) * n * 2 * exp(-32)):.0f}; "
      f"log2 of the largest trace {log2(n) + 4 * log2(2**14 / sin(pi / (2 * n))):.0f}")

print("Last switch, in units of p")
noise = median_norm(3.2**2)
q, q0, b_m = 7 * 2**20 + 1, 483 * 2**21 + 1, 2**12
digits, radix, a0, f = 6, 2**9, 2048, 2**49
assert is_prime(q) and is_prime(q0) and radix**digits >= 2 * q * q0
print(f"  log2 median noise norm {log2(noise):.1f}, log2 modulus {log2(q * q0):.1f}, q0/p {q0 // p}")
for factor in (4, 2**7, 2**8):
    b_out = f / (q * p) + digits * sqrt(n) * radix * factor * noise / (2 * q) + (1 + a0) / 2
    print(f"  noise bound {factor} times the median: B_out {b_out:.0f}, B_out + B_m {b_out + b_m:.0f}")
print("  bits under range checks:", n * (digits * 9 + 2 * 23))
