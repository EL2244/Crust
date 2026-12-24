# Evaluates Theorem 1 at the parameters of the tree, and counts the epochs that the page quotes.
# Usage: python3 thresholds.py > thresholds.out
from math import ceil, comb, log2


def epochs(p, d):
    """Proposition 2, by its recurrence."""
    F = [[0] * (d + 2) for _ in range(p + 1)]  # F[j][i + 1] is F(j, i)
    for j in range(1, p + 1):
        for i in range(d + 1):
            F[j][i + 1] = F[j - 1][i + 1] + 1 + F[j][i]
    assert F[p][d + 1] == comb(p + d + 1, p) - 1
    return F[p][d + 1]


def threshold(p, d):
    """The least seed length from which p seeds cannot serve one epoch more than the tree at d queries."""
    T, h, m = comb(p + d + 1, p), d + 1, p + 1
    n = T * T * (d + 1)
    L = log2(T * h * (n + 1))
    Lam = (p * h + 3) * L + log2(100 * m * m * L)
    lam = ceil(m * (m * L + log2(5 * m) + Lam) + log2(5 * T))
    # The two conditions of Theorem 1, with S = p lam and log2 Q = lam + log2 delta at the largest delta allowed.
    holds = lambda x: m * (x - m * L - log2(5 * m) - Lam) >= p * x + log2(5 * T)
    assert holds(lam) and not holds(lam - 1)
    return lam


for p in (1, 2):
    d = next(d for d in range(300) if epochs(p, d) >= 257)
    print(
        f'seeds {p}: 257 epochs need d = {d}; at d = {d - 1} the tree serves {epochs(p, d - 1)}, '
        f'optimal from {threshold(p, d - 1)} bits'
    )
for bits in (128, 256):
    for p in (1, 2):
        reach = [d for d in range(300) if threshold(p, d) <= bits]
        print(f'seeds {p} of {bits} bits: the theorem reaches', f'd = {max(reach)}' if reach else 'no d')
