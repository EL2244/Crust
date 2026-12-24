"""The size of Glaze's argument for a released attempt, by the layout of code/glaze/proof, part by part.

One commitment per block holds every row of the witness and the IOP's masks; a proof sends the entries chosen after
the toss masked, and the leaf carries the digits of a, the two indices, E and mu masked. The counts of points,
queries and degree-test polynomials are the least that reach the soundness per hash call, by the bounds of
SmallWood (Feneuil and Rivain, ePrint 2025/1085), Theorems 1, 3 and 7 as its first version numbers them inside
CAPSS (Feneuil and Rivain, ePrint 2025/061). The slack of the score is ten digits and one top digit. Merkle nodes
are counted by their expected number for random positions. The first two lines are the crate's sets, which its
benchmark measures. Run: python3 glaze_proof_size.py
"""
import math

LOGP = math.log2(240 * 8380417 * 2**13 + 1)
P = 240 * 8380417 * 2**13 + 1


def lb(n, k):
    """log2 of the binomial coefficient."""
    if k < 0 or k > n:
        return float("-inf")
    return (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)) / math.log(2)


def nodes(q, n):
    """The expected count of Merkle nodes that open q random distinct leaves of n."""
    total, whole = 0.0, lb(n, q)
    for j in range(1, int(math.log2(n)) + 1):
        sub = 2 ** (j - 1)
        none = 2 ** (lb(n - sub, q) - whole) if n - sub >= q else 0.0
        both = 2 ** (lb(n - 2 * sub, q) - whole) if n - 2 * sub >= q else 0.0
        total += (n >> j) * 2 * (none - both)
    return total


def size(lam, s, mu, beta, log_n, grind, kappa_digits=3, slack_digits=11):
    """Bytes of the proof by part, and the leaf's bytes."""
    post_digits = 8 + 4 + 4 + 6 + 6 + 6 + 8 + 6 + slack_digits
    blocks = [4 * -(-257 // s) * s, 7, 128, 5 + 127 * kappa_digits, post_digits, 32, 32, 32, 258, 258]
    rows = sum(-(-b // s) for b in blocks)
    post = post_digits + 3 * 32 + 2 * 258
    leaf = 4 * 257 + 7
    rho = math.ceil(lam / LOGP)
    lp = 1
    while lb(P - 2**20, lp) - lb(max(9 * (s + lp - 1), 3 * s + 2 * lp - 3), lp) < lam:
        lp += 1
    dw, d1, dgl = s + lp - 1, 9 * (s + lp - 1) - s, 3 * s + 2 * lp - 3
    nu = sum(-(-max(1, d + 1 - lp) // mu) for d in [dw] * rows + [d1] * rho + [dgl] * rho)
    nc, n = -(-nu // beta), 2**log_n
    q = 1
    while lb(n, q) - lb(nc + q, q) + grind < lam:
        q += 1
    eta = 1
    while eta * LOGP - lb(n, nc + q + 1) < lam:
        eta += 1
    hb, sb = (64, 32) if lam == 228 else (math.ceil(2 * lam / 8), math.ceil(lam / 8))
    fe = {
        "degree test": eta * (nc + q),
        "entries after the toss": post,
        "Q1": rho * (d1 + 1),
        "Q2": rho * dgl,
        "values at the points": lp * (nu + beta * q),
        "opened columns": q * beta * mu,
    }
    parts = {k: v * 44 / 8 for k, v in fe.items()}
    parts["Merkle nodes"] = nodes(q, n) * hb
    parts["salts, root, nonce"] = q * sb + hb + 10
    shape = f"rows of {s}, {rows} rows, 2^{log_n} leaves, {q} opened, {lp} points, {rho} repetitions, {eta} tests"
    return parts, leaf * 44 / 8 + sb, shape


for lam, s, mu, beta, log_n in [(192, 16, 16, 4, 13), (228, 16, 16, 4, 13), (192, 18, 18, 4, 13), (192, 16, 16, 5, 14), (192, 16, 16, 4, 12)]:
    parts, leaf, shape = size(lam, s, mu, beta, log_n, 12)
    total = sum(parts.values())
    print(f"{lam} bits, {shape}: proof {total / 1000:.1f} kB, leaf {leaf / 1000:.2f} kB")
    print("   " + ", ".join(f"{k} {v / 1000:.1f}" for k, v in parts.items()))
