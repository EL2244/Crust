"""Walk signatures, Section I: large budgets, the hypertree sketch, many keys, device cycles, the ternary sets and the work of the reductions, in floating point."""

from math import ceil, exp, log, log1p, log2, sqrt


def pbar(q, a, h, w, L, g):
    """Corollary 2. The sum stops at 1,000 signatures in one instance, far above the mean in every case below."""
    M, l = a**h, L - 1 - h
    total, log_mass = 0, q * log1p(-1 / M)
    for r in range(1, 1001):
        log_mass += log((q - r + 1) / (r * (M - 1)))
        f = 1 / a + (1 - 1 / a) * (r - 1) / a**w
        total += exp(log_mass) * min(1, r / a**w * f ** (l - w))
    return total / 2**g


def nodes(a, h, w, L):
    """Nodes of an instance and of a key."""
    instance = sum(a ** min(i, w) for i in range(L - h))
    return instance, a**h * instance + (a**h - 1) // (a - 1)


def instance_work(h, w, L):
    """Compressions for one instance at a = 4, with three secrets to a block."""
    return sum(4 ** min(i, w) + ceil(4 ** min(i, w) / 3) for i in range(L - h))


def tree_work(height, leaf):
    return 4**height * leaf + (4**height - 1) // 3


print("Large budgets, at (a, w, L, g) = (4, 4, 96, 12)")
for h, e in ((4, 16), (8, 20), (12, 30)):
    print(
        "  h %d, q 2^%d: %.2f bits, lg N %.2f, key generation %d, root cache %d bytes"
        % (
            h,
            e,
            -log2(pbar(2**e, 4, h, 4, 96, 12)),
            log2(nodes(4, h, 4, 96)[1]),
            tree_work(h, instance_work(h, 4, 96)) + 3,
            16 * 4**h,
        )
    )

print("Hypertree sketch")
one_time, instance = instance_work(0, 1, 65), instance_work(4, 4, 96)
for heights in ([8], [7, 3, 3], [8, 4, 4, 4, 4, 3, 3]):
    sign = sum(tree_work(t, one_time) for t in heights[1:]) + one_time + instance + 2**12
    print(
        "  q 2^%d, heights %s: %d calls, key generation %d, signing %d"
        % (2 * sum(heights) + 4, heights, sum(heights) + 65 * len(heights) + 93, tree_work(heights[0], one_time), sign)
    )


def bounds(U, N, p, a, layers, n, k, rho):
    """Theorem 4, then Theorem 5 with Proposition 6: error per query, lg of the constant term, lg of the quantum queries.
    The terms in V and the PRF advantage are left out. Identifiers have 64 bits and seeds 256."""
    mu, guess = 1 + U * U / 2**65, 2.0**-n + 2.0**-k
    beta, eps, seed, R = U * U * N / 2**65 * guess, mu * guess + U * p, U / 2**256, 2.0**-rho
    cover, spr = U * p * (1 + a * 2.0 ** (n - k)) ** layers, mu * 2.0**-n
    return (
        (seed + R + eps, log2(beta), -log2(2 * (sqrt(seed) + sqrt(R) + sqrt(eps)))),
        (R + cover + 2 * spr, log2(2 * beta), -log2(4 * ((sqrt(R) + sqrt(cover)) ** 2 + 2 * spr)) / 2),
    )


print("Many keys, at the main parameters with pbar = 2^-159")
I, N = nodes(4, 4, 4, 96)
for u in (20, 31):
    for theorem, (rate, const, quantum) in zip((4, 5), bounds(2**u, N, 2.0**-159, 4, 88, 128, 168, 224)):
        print(
            "  U 2^%d, Theorem %d: %.10f * 2^-128 per query, constant 2^%.2f, quantum 2^%.4f"
            % (u, theorem, rate * 2**128, const, quantum)
        )

print("Cortex-M4, at 1,750 cycles per node and 1,200 per other compression")
print("  signing %d, key generation %d" % (1750 * I + 1200 * (4 + 2**12 + 18), 1750 * N))

print("Ternary sets, one key at q = 2^12, with 1.25 permutations of 12,000 cycles per node")
for h, w, L in ((6, 5, 184), (5, 6, 192)):
    I, N = nodes(3, h, w, L)
    four, five = bounds(1, N, pbar(2**12, 3, h, w, L, 0), 3, L - h - w, 256, 272, 288)
    print(
        "  (3, %d, %d, %d, 0): Theorem 5 2^%.6f per query, Theorem 4 quantum 2^%.6f, signing %d cycles, key generation %d, memory %d bytes, signature %d"
        % (h, w, L, log2(five[0]), four[2], 15000 * I, 15000 * N, 32 * 3**w, 40 + 34 * (L - h) + 64 * (L - 1))
    )

print("Work of the reductions of Theorem 5, at U = 2^31 with every budget spent")
I, N = nodes(4, 4, 4, 96)
U, keygen = 2**31, tree_work(4, instance) + 3
print(
    "  keys with 2^20 extra values 2^%.2f, signing at 4,200 from stored labels 2^%.2f, total 2^%.2f; Keys(U) 2^%.2f bytes"
    % (
        log2(U * (keygen + 2**20)),
        log2(U * 2**12 * 4200),
        log2(U * (keygen + 2**20 + 2**12 * 4200)),
        log2(U * N * (16 + 21)),
    )
)

print("Adaptive corruption by guessing one of 2^27 devices with 16 keys")
four, five = bounds(16, N, 2.0**-159, 4, 88, 128, 168, 224)
print(
    "  2^27 times the quantum bound reaches 1 at 2^%.1f (Theorem 4) or 2^%.1f (Theorem 5) queries; the other keys take 2^%.1f to generate"
    % (four[2] - 27 / 2, five[2] - 27 / 2, log2((U - 16) * keygen))
)

print("The PRF term for a random K with subkeys, at U = 2^31 and Q quantum queries")
rate, const, quantum = bounds(U, N, 2.0**-159, 4, 88, 128, 168, 224)[1]
slope = 2 * 2 * sqrt(U / 2**256)
above = [e / 100 for e in range(7000) if slope * 2 ** (e / 100) > (2 ** (e / 100) + 3) ** 2 / 4**quantum + 2**const]
print(
    "  Q * 2^%.2f, above the other terms from 2^%.1f to 2^%.1f, and 2^%.1f at Q = 2^%.2f"
    % (log2(slope), above[0], above[-1], log2(slope) + quantum, quantum)
)

print("Collisions on 128-bit labels: 2^%.0f classical queries, 2^%.1f quantum" % (128 / 2, 128 / 3))
