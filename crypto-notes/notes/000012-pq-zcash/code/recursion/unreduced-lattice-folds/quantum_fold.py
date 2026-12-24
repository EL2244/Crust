"""What the hypotheses of Theorem 4 and Corollary F.8 ask for, in the cost model of section F."""

from math import acosh, comb, log, log2, sqrt, tanh

import numpy as np

COLUMNS, EXTRA_ROWS, P = 14, 8, 2.0**-4  # k, t and p
CHAIN_BITS = 5  # allowance for the advantages that add along the chains
CORE_SVP = 0.265


def hash_bound(first, second):
    """2^s times the collapsing advantage of an s-bit hash, from the times of the game's two stages."""
    return 3 * first**3 + 68 * second**2


def length(theta, iota):
    """Length of the amplifier for (theta, iota), by Lemma F.3(iv) for large L."""
    alpha = acosh(iota**-0.5)
    return sqrt(theta * alpha / tanh(alpha))


def needs(log_q, g, b):
    """Bits needed of each ingredient, for Q = T = 2^log_q."""
    k, q, l = COLUMNS, 2.0**log_q, log(1 / b)
    theta = 32 * 4 * (q + 1) * (q + 3) * 2.0**-g / b
    theta1 = 360 * (3.11 + l) * theta / (b * P)
    l0, l1 = length(theta, b / 1024), length(theta1, 2**-11 * b * sqrt(P))
    tau = b / (320 * k * (8.1 * l * l + 77 * l + 152) * theta / P)
    kappa = log(2 / sqrt(0.0003 * b / k)) / (0.75 * tau) + 2
    hash_time = log2(1 + l0) + log_q
    view_time = log2(1 + 4 * (2 * k - 1) * kappa + 2 * l1) + log_q
    return {
        "hash time": hash_time,
        "digest": log2(hash_bound(q, l0 * q)) - log2(b / 64),
        "capacity": log2(16.1) + 3 * hash_time - log2(b / 64),
        "epsilon": log2(theta1) + 8,
        "mu0": -log2(tau / 4),
        "extractor": log2(1 + 4 * k * kappa) + log_q,
        "view time": view_time,
        "view level": view_time - log2(0.03 * b / (4 * k * 2 * EXTRA_ROWS)),
        "chain level": log2(1 + l0 + 2 * l1) + log_q - log2(2**-16 * P * b * b) + CHAIN_BITS,
    }


def reach(g, b, name, bits):
    """The largest integer log2 Q at which the ingredient needs at most this many bits."""
    return max(n for n in range(24, 129) if needs(n, g, b)[name] <= bits)


def distance(o, failure_bits=40):
    """The largest Delta for which a random code fails with probability at most 2^-failure_bits."""
    symbols, words, delta = 81 * EXTRA_ROWS, 0, 0
    while True:
        words += comb(symbols, delta) * 3**delta
        if words > 2 ** (162 * (EXTRA_ROWS - o) - failure_bits):
            return delta
        delta += 1


def invalid_seeds(weight, samples, rng):
    """The share of sampled classes for which none of 32 choices of signs has op <= 13.5."""
    powers = np.exp(2j * np.pi * np.outer(np.arange(81), 1 + 3 * np.arange(81)) / 243)
    invalid = 0
    for _ in range(samples):
        support = rng.choice(81, weight, replace=False)
        symbols = np.exp(2j * np.pi * rng.integers(3, size=weight) / 3)
        tries = rng.choice([-1, 1], size=(32, weight)) * symbols
        invalid += np.abs(tries @ powers[support]).max(axis=1).min() > 13.5
    return invalid / samples


print("log2 Q, g, log2 b: " + ", ".join(needs(64, 20, 1)))
for log_q, g, log_b in [
    (64, 22, -1),
    (64, 24, -1),
    (48, 20, -20),
    (128, 22, -1),
    (64, 22, 0),
    (64, 21, -1),
    (64, 23, -1),
    (64, 0, -1),
    (64, 22, -20),
]:
    row = needs(log_q, g, 2.0**log_b)
    print(f"{log_q}, {g}, {log_b}: " + ", ".join(f"{x:.1f}" for x in row.values()))

print("\nBits added by a halving of b, between 1 and 2^-20, at Q = 2^64 and g = 22")
for name in ["digest", "epsilon", "mu0", "view level"]:
    steps = np.diff([needs(64, 22, 2.0**-i)[name] for i in range(21)])
    print(f"  {name}: {steps.min():.1f} to {steps.max():.1f}")

level = CORE_SVP * 863
print(
    f"\nBlock size 863 has level {level:.1f}, and covers log2 Q = "
    f"{reach(20, 2.0**-20, 'view level', level)} at g = 20, b = 2^-20"
)
print(f"Delta = {distance(1)} for o = 1 and {distance(2)} for o = 2")

rng = np.random.default_rng(1)
for weight in (42, 50):
    classes = comb(81, weight) * 3**weight
    steps = log(2 / sqrt(2.0**-20)) * sqrt(32 * classes) + 2
    invalid = invalid_seeds(weight, 20000, rng)
    print(f"\nWeight {weight}: log2 of the classes {log2(classes):.1f}, of the decoding steps {log2(steps):.1f}")
    print(
        f"  at g = 20 they cover log2 Q = {reach(20, 0.5, 'mu0', log2(classes))} for b = 1/2 "
        f"and {reach(20, 2.0**-20, 'mu0', log2(classes))} for b = 2^-20"
    )
    print(f"  invalid seeds {invalid:.4f} of 20,000, multiplying the last grind by {(1 - invalid) ** -COLUMNS:.1f}")

classes = comb(81, 42) * 3**42
print("\nMany targets, at g = 24 and a total error of about 1/2, with weight 42")
for log_n in (10, 35):
    b = 2.0 ** -(log_n + 1)
    limits = {"digest": 256, "view level": level, "mu0": log2(classes), "chain level": level}
    covered = {name: reach(24, b, name, bits) for name, bits in limits.items()}
    log_q = min(covered.values())
    terms = ", ".join(f"{name} {n}" for name, n in covered.items())
    print(f"  2^{log_n} targets: log2 Q = {log_q}, the least of {terms}")
    epsilon = needs(log_q, 24, b)["epsilon"]
    iota = 2.0 ** -(log_n + 10)  # the searches together fail with probability 2^-10
    steps = log(2 / sqrt(iota)) * sqrt(32 * classes) + 2
    print(f"    bits of epsilon {epsilon:.1f}, log2 of the decoding steps {log2(steps) + log_n:.1f}")
