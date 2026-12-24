# Counts for the shape turboshake-324 (Section H): bytes, the share of query sets whose paths fit, and grinding.
from cmath import exp, pi
from functools import lru_cache
from math import ceil, comb, log2, sqrt

a, b, J, n, k, nq, s, rho, mu, slots = 4, 3, 6, 2560, 752, 79, 2, 79, 8, 337
r, H, k2, rows = rho - 1, k // mu, k + 8 * mu - 1, 120
A = k + 2 * r + 1

# (number of rounds, bad challenges in K, grinding bits), for the rounds with challenges in K.
rounds = {
    'step 2': (1, 2 * a + b, 4),
    'halving or binary': (1 + J * (b + 6 + 2) + 5 * (J - 1) + 7 + 3, 2, 1),
    'ternary': (J * a, 4, 2),
    'varsigma': (J, 7, 3),
    't': (J - 1, 64, 6),
    'lambda': (1, 1, 0),
    'psi': (1, 3, 2),
    'zeta': (1, H + r - 1, 8),
}

# Elements of K sent in steps 2 to 5.
elements = 2 + J * (4 * a + 2 * (b + 6) + 4 + 5) + 2 + (J - 1) * (10 + 64) + (15 + 14) + 3
size = {
    'steps 2 to 5': 16 * elements,
    'responses': 2 * s * (k + r - nq),
    'gadget': 16 * (2 * 3 + H) + 2 * (k2 - nq),
    'leaves': 2 * (rows + s) * nq,
    'paths': 32 * slots,
    'root, states': 3 * 32,
    'nonces': 2 * sum(c for c, _, g in rounds.values() if g) + 2 + 4,  # the prototype's last two nonces take 4 bytes
}
print('elements', elements)
print('bytes', size, 'total', sum(size.values()))


def marked(x):
    """Sum of x^(inner nodes on the paths) over all query sets, in the binary tree whose left subtrees are perfect."""
    @lru_cache(None)
    def tree(m):  # entry j is the same sum over the j-subsets of m leaves
        if m == 1:
            return [1, 1]
        half = 1 << (m - 1).bit_length() - 1
        left, right = tree(half), tree(m - half)
        out = [0] * (min(m, nq) + 1)
        for i, u in enumerate(left):
            for j, v in enumerate(right[:len(out) - i]):
                out[i + j] += u * v
        return [1] + [x * c for c in out[1:]]
    return tree(n)[nq]


# Paths through m inner nodes need m - (nq - 1) siblings, and m <= 12 nq < M. Invert the Fourier transform.
M = 12 * nq + 1
fit = 0
for i in range(M // 2 + 1):
    x = exp(2j * pi * i / M)
    fit += (2 if i else 1) * (marked(x) / comb(n, nq) * sum(x ** -m for m in range(slots + nq))).real / M
print('share of query sets that fit %d path nodes: %.3f' % (slots, fit))
print('log2 probability that the query nonces run out at share 0.4: %.1f' % (2 ** 16 * log2(1 - 0.4 / 256)))
print('expected grinding hashes: %.0f' % (sum(c * 2 ** g for c, _, g in rounds.values() if g) + 2 ** 8 / fit))

print('rounds, with the first and the last:', 2 + sum(c for c, _, _ in rounds.values()))
print('bits of these rounds after grinding:', {x: round(128 - log2(d) + g, 2) for x, (_, d, g) in rounds.items()})

# The verifier's hash calls at 64 bytes each, in the format of Section F: a query holds a state, a message and a nonce.
blocks = lambda size: ceil(size / 64)
messages = ([0] + [2] * (rounds['halving or binary'][0]) + [4] * (J * a) + [7] + [5] * (J - 1) + [64] * (J - 1) + [15, 3, H])
calls = {
    'multipliers': blocks(2 * s * rows * rho),
    'leaves': nq * blocks(4 + 2 * (rows + s)),
    'inner nodes, at most': slots + nq - 1,
    'queries': blocks(32 + 18 * 32) + 1 + blocks(32 + 2 * s * (k + r)) + sum(blocks(34 + 16 * m) for m in messages) + blocks(32 + 2 * k2) + 1,
    'longer answers': blocks(16 * (a + b - 1 + 24)) + blocks(16 * 15) + blocks(2 * nq * 4096 / n),
}
print('verifier hash calls', calls, 'total', sum(calls.values()))

print('log2 of the number of A-sets: %.1f, against %d bits of challenge' % (log2(comb(n, A)), 16 * s * rho))
print('responses needed with scalar multipliers, at threshold k+1:', ceil((log2(comb(n, k + 1)) + 128) / 16))
print('bits per query: %.2f; at the Johnson radius %.2f' % (log2(n / (A - 1)), log2(n / sqrt(k * n))))
print('products in F to evaluate the multipliers:', nq * s * rows * rho)
print('bytes of the multipliers:', 2 * s * rows * rho)

# ways[j] is the probability of holding j distinct points, along 512 draws of 12 bits.
ways = [1.0] + [0.0] * (nq - 1)
for _ in range(512):
    ways = [ways[j] * (1 - (n - j) / 4096) + (ways[j - 1] * (n - j + 1) / 4096 if j else 0) for j in range(nq)]
print('log2 probability that 512 draws yield too few points: %.1f' % log2(sum(ways)))

# Tails and spare columns of the data rows, the rows p and m, and the masks.
copies = 3**a * 2**b
print("bytes of the prover's randomness:", 104 * 2 * (k - copies) + 2 * 16 * k + s * 2 * (k + r))

lo, hi = 50.0, 70.0
while hi - lo > 1e-4:
    t = (lo + hi) / 2
    bound = 6 * 2 ** (2 * t - 128) + 6.02 * 2 ** (3 * t - 256) + 2 * 2 ** (t - 256)
    lo, hi = (lo, t) if bound > 0.5 else (t, hi)
print('log2 of the quantum queries at which the bound reaches 1/2: %.2f' % lo)
