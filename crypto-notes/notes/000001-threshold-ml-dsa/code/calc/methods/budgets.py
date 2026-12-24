#!/usr/bin/env python3
"""The two noise budgets of the ML-DSA-65 verifier. Run: python3 budgets.py [attempts]   (needs numpy; a few minutes)

z has 1,280 coefficients and must stay below gamma1 - beta. The gap z' - c t0 must be closed by at most 55 hints.
The script prints the pass chances of the standard's two tests, the size of the key's shift, the rate of one Gaussian
rejection test on the stacked nonce, and the pass chances of the verifier's checks for Gaussian responses. Hint counts are
simulated and tested against the formula. The last row is a control: the formula without its factor must fail."""
import math, sys
import numpy as np
q, g1, beta, tau, omega, K, L, n = 8380417, 1 << 19, 196, 49, 55, 6, 5, 256
g2 = (q - 1) // 32
rng = np.random.default_rng(1)

def high(r):
    r = r % q
    r0 = r % (2 * g2)
    r0 = np.where(r0 > g2, r0 - 2 * g2, r0)
    return np.where(r - r0 == q - 1, 0, (r - r0) // (2 * g2))

def times_challenge(v):
    out = np.zeros_like(v)
    for i, s in zip(rng.choice(n, tau, replace=False), rng.choice([-1, 1], tau)):
        r = np.roll(v, i, axis=-1)
        r[..., :i] *= -1
        out += s * r
    return out

def worst_shift(keys=30):
    """Mean over keys of a bound on the scaled length of (c s1, c s2) that holds for every challenge."""
    roots = np.exp(1j * np.pi * np.outer(np.arange(n), 2 * np.arange(n // 2) + 1) / n)
    power = lambda rows: (np.abs(rng.integers(-4, 5, size=(rows, n)) @ roots) ** 2).sum(axis=0)
    return np.mean([math.sqrt(tau * (power(L) / 2 ** 34 + power(K) / 1e8).max()) for _ in range(keys)])

def hints(sigma, attempts, keys=20):
    counts = []
    for _ in range(keys):
        t0 = rng.integers(0, q, size=(K, n)) % 8192
        t0 = np.where(t0 > 4096, t0 - 8192, t0)
        for _ in range(attempts // keys):
            w = rng.integers(0, q, size=(K, n))
            noise = np.rint(rng.normal(0, sigma, size=(K, n))).astype(np.int64)
            counts.append(int((high(w) != high(w - noise + times_challenge(t0))).sum()))
    counts = np.array(counts)
    by_key = counts.reshape(keys, -1).mean(axis=1)
    return counts.mean(), (counts <= omega).mean(), by_key.std(ddof=1) / math.sqrt(keys)

if __name__ == "__main__":
    attempts = int(sys.argv[1]) if len(sys.argv) > 1 else 6000
    p1 = ((2 * (g1 - beta) - 1) / (2 * g1)) ** (L * n)
    p2 = ((2 * (g2 - beta) - 1) / (2 * g2)) ** (K * n)
    print(f"stock tests: norm of z {p1:.3f}, low bits {p2:.3f}, both {p1 * p2:.4f}, attempts {1 / (p1 * p2):.2f}")
    var = (9 * 9 - 1) / 12
    s1, s2, sd = math.sqrt(L * n * tau * var), math.sqrt(K * n * tau * var), math.sqrt(tau * 8192 ** 2 / 12)
    print(f"Euclidean norm of c s1 {s1:.0f}, of c s2 {s2:.0f}; standard deviation of c t0 {sd:.0f}")
    d = math.hypot(s1 / 2 ** 17, s2 / 1e4)
    print(f"shift over noise: {s1 / 2 ** 17:.4f} at 2^17, {s2 / 1e4:.4f} at 10^4")
    print(f"mean hints of the stock signer: {K * n * (math.sqrt(2 / math.pi) * sd - beta) / (2 * (g2 - beta)):.1f}")
    formula = lambda s: K * n * math.sqrt(2 / math.pi) * math.hypot(s, sd) / (2 * g2)
    print("deviation of z', mean hints, formula, within four standard errors, chance of at most 55")
    for s in [0, 4096, 8192, 10000, 11585, 13777, 16384, 19484, 23170, 27554]:
        m, p, se = hints(s, attempts)
        print(s, f"{m:.1f}", f"{formula(s):.1f}", abs(m - formula(s)) < 4 * se, f"{p:.3f}", flush=True)
    print("control, formula without sqrt(2/pi): within four standard errors", abs(m - formula(s) / math.sqrt(2 / math.pi)) < 4 * se)
    for name, e in (("mean shift", d), ("bound for every challenge", worst_shift())):
        print(f"one Gaussian test, {name} {e:.3f}:", ", ".join(
            f"{math.exp(-k * e - e * e / 2):.2f} (tail cut {k}, error 2^{math.log2(math.erfc(k / math.sqrt(2)) / 2):.0f})" for k in (9, 13)))
    print("deviation of z, chance that the norm passes")
    for s in [2 ** 16, 110000, 2 ** 17, 140000, 156000, 185000]:
        print(s, f"{(1 - math.erfc((g1 - beta - 0.5) / (s * math.sqrt(2)))) ** (L * n):.3f}")
