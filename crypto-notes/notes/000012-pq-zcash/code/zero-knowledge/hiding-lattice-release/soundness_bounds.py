"""Constants of Sections D to H of "A hiding release for lattice merge proofs"."""

from math import ceil, comb, e, log2, pi, sqrt

p = 2**254 + 45560315531419706090280762371685220353
q = 2**64 - 2**32 + 1
mu = 129 / 5**64  # Lemma 2 of the closed merge

print("Theorem 7 and Proposition 9")
degrees = 162 + 33 + 2065 + 90 + 32770 + 8191 + 2047 + 894 + 16384 + 16382
first = 2**-135 + 31 * mu + 2**16.3 / p
second = 2**-135 + 10 * mu + 4200 / p
print(f"  one step: degrees {degrees} = 2^{log2(degrees):.2f}, error 2^{log2(first):.2f}")
print(f"  second fold: degrees {255 + 1 + 10 + 30 + 7 + 1023 + 64 + 255 + 63 + 2047 + 126}")
print(f"  both: error 2^{log2(first + second):.2f}, {33 * 11} runs")
tries = 256 * 2**-135 + 256 * (10 * mu + 256 / p) + 4200 / p
print(f"  second fold, 256 tries at each nonce: error 2^{log2(tries):.2f}")

print("Proposition 10 (log2)")
cells = 11264 * 64
print(f"  sum of squares {log2(cells * 2**58):.2f}, limb sum {log2(cells * 52 * 16**2 * 2**29):.2f}")
print(f"Lemma (equations): degrees {323 + 20 + 2 + 15 + 31 + 34 + 5}")


def levels(rows):
    """Queries, list sizes and the three densities of Lemma 11."""
    n, N = (2 * rows, rows // 8, rows // 64), (2**19, 2**18, 2**18)
    theta = [1.005 * sqrt(a / b) for a, b in zip(n, N)]
    t = [ceil(108 / log2(1 / x)) for x in theta]
    A = [ceil(x * b) for x, b in zip(theta, N)]
    D = [a - 1 for a in n]
    L = [N[i] * (A[i] - D[i]) // (A[i] ** 2 - N[i] * D[i]) for i in range(3)] + [0]
    E = [8 / 3 * N[i] ** 2 * 100.5**3 / D[i] for i in range(3)]
    a = max((E[i] + 2 * L[i]) / q**3 for i in range(3))
    b = max(comb(L[i + 1], 2) * D[i] / q**3 for i in range(3))
    c = max(((A[i] - 1) / N[i]) ** t[i] + (t[i] + 1) * L[i + 1] / q**3 for i in range(3))
    return t, L[:3], [log2(x) for x in (a, b, c)]


print("Lemma 11")
t, L, d = levels(11264)
print(f"  11,264 rows: queries {t}, lists {L}, log2 densities {[round(x, 2) for x in d]}")
every = [levels(rows) for rows in range(8192, 12416 + 1, 128)]
worst = [round(max(x[2][i] for x in every), 3) for i in range(3)]
print(f"  8,192 to 12,416 rows: first list {max(x[1][0] for x in every)}, log2 densities {worst}")

print("Corollary 12: log2 of the queries at which the bound reaches 1/2")
for name, bound in (
    ("classical", lambda Q: Q / 2**128 + Q**2 / 2**257),
    ("quantum", lambda Q: 10 * Q**2 * (2**-128 + Q / 2**256) + Q / 2**256),
):
    print(f"  {name} {max(k for k in range(13000) if bound(2 ** (k / 100)) <= 0.5) / 100}")


def block_size(equations, log_modulus, log_norm):
    """Least b with 2 sqrt(equations * log modulus * log delta(b)) <= log norm."""

    def log_delta(b):
        return log2((pi * b) ** (1 / b) * b / (2 * pi * e)) / (2 * b - 2)

    return next(b for b in range(50, 10**5) if 4 * equations * log_modulus * log_delta(b) <= log_norm**2)


print("Section H: BKZ block sizes (ML-DSA-44, -65, -87: 423, 638, 909)")
for name, equations, log_norm in (("A", 4 * 64, log2(652 * sqrt(2**42 - 1))), ("B", 32, 8)):
    switched = log_norm + log2(1.5 * sqrt(2 * 6 * equations))
    print(
        f"  {name}: norm 2^{log_norm:.2f}, block {block_size(equations, log2(p), log_norm)};"
        f" switched to modulus 2^{log2(p) / 6:.1f}: norm 2^{switched:.2f},"
        f" block {block_size(6 * equations, log2(p) / 6, switched)}"
    )

print("Theorem 7 in strict time: 2 sqrt(99 k t (1/W_A + 1/W_B)), W = 2^(0.292 b), k the loss in probability")
for name, blocks, loss in (("estimated", (782, 1686), 1), ("guaranteed", (462, 473), 3)):
    cost = -log2(99 * loss * sum(2 ** (-0.292 * b) for b in blocks))
    print(f"  {name}, blocks {blocks}: 1/2 at t = 2^{cost - 4:.1f}; at t = 2^27 it is 2^{1 + (27 - cost) / 2:.1f}")
print(f"Section H: the largest set takes {8192 * 32 / 1000:.0f} kB")
