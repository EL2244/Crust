"""Lower bounds on the calls that a verifier makes into a hash graph, and the
calls that trees and walks achieve.  Section letters are those of the page.

Each lower bound is the least number q of calls at which the page's upper
bound on beta* reaches the level less MARGIN (Lemma 2(b)): every smaller q is
excluded.  Free parameters are searched over grids, which can only weaken a
lower bound.
"""

from functools import lru_cache
from math import ceil, comb, lgamma, log, log2

MARGIN = 0.003


def set_bits(n, width=255):
    """k = log2 binom(2^width, n), to within n^2 / 2^width."""
    return n * width - lgamma(n + 1) / log(2)


K_SET = set_bits(8192)


def budget(b, level=128, ell=256, k=K_SET):
    """The budget K of Section A."""
    return int((k - ell - level - 12) // b)


def rate_bound(N, K, e):
    """Lemma 3(a): log2 of binom(N, e) / binom(K, e)."""
    return sum(log2((N - i) / (K - i)) for i in range(e))


@lru_cache(None)
def best_threshold(a, N, M, C):
    """The least rho + C f(0) / tbar over thresholds t that meet the hypothesis
    of Theorem 1 (C = 1) or Lemma 5, as (slope, t, rho); None if no t does."""
    alpha, w = log2(a), log2(N)

    def f(x):
        return log2(1 + 2**x / M)

    best = None
    for step in range(1, 1500):
        t = step / 50
        tbar = t + alpha
        rho = max((w + f(x)) / (w + x) for x in (t, tbar))
        if C == 1:
            holds = (1 - rho) * w >= f(0)
        else:
            holds = min(rho * tbar / 2 - f(tbar / 2), (1 - rho) * w) >= rho * log2(C)
        if holds:
            cand = (rho + C * f(0) / tbar, t, rho)
            best = cand if best is None else min(best, cand)
    return best


def cut_bound(a, N, M, C, choice_bits):
    """Theorem 1 (C = 1) or Theorem 2 for the given bits of choice."""
    best = best_threshold(a, N, M, C)
    return float("inf") if best is None else best[0] * choice_bits + log2(1 + 1 / M)


def one_piece_bound(a, q, M):
    x = (q - 1) * log2(a) - log2(M)
    return x if x > 60 else log2(1 + 2**x)


def least(escapes, stop):
    """The least q below stop that escapes the bounds, or stop if none does."""
    return next((q for q in range(1, stop) if escapes(q)), stop)


def any_verifier(a, K, level):
    """Theorem 3, with no salts."""

    def bound(q):
        best = float("inf")
        for J in range(1, min(q, 13) + 1):
            room = K - (a**J - 1) / (a - 1) - q
            if room <= 0:
                continue
            for c in (1.1, 1.15, 1.2, 1.3, 1.5, 2):
                ratio = room / c / (a**J + (a - 1) * q)  # p0 / eta, as large as allowed
                eta = 1 / (1 + a * ratio)
                lam = ((1 - eta) / a) ** (q - J)
                best = min(best, -log2((1 - 1 / c) * lam / (1 + J * lam)))
        return best

    return least(lambda q: bound(q) >= level - MARGIN, 999)


def one_piece(a, K, level):
    return least(lambda q: one_piece_bound(a, q, K // q) >= level - MARGIN, K + 1)


def fixed(a, N, K, level):
    """Theorem 1 with E all calls, the one-piece bound and Lemma 3(a)."""

    def bound(q):
        M = K // q
        return min(cut_bound(a, N, M, 1, (q - 1) * log2(a)), one_piece_bound(a, q, M), rate_bound(N, K, q))

    return least(lambda q: bound(q) >= level - MARGIN, K + 1)


def typed(a, N, K, level):
    """The least q at which some number e of data calls escapes Lemma 3(a) and
    Theorems 1 and 2, with M = K // e."""
    C = comb(a, a // 2)
    e_min = least(lambda e: rate_bound(N, K, e) >= level - MARGIN, K + 1)

    def escapes(q):
        A0 = (q - 1) * log2(a)
        return any(
            min(cut_bound(a, N, K // e, 1, A0), cut_bound(a, N, K // e, C, A0 - (e - 1) * log2(a / (a - 1))))
            >= level - MARGIN
            for e in range(e_min, q + 1)
        )

    return least(escapes, 2000)


def root_down(a, N, K, level):
    """Theorem 4, at the best L."""

    def bound(q):
        best = float("inf")
        for L in range(1, 30):
            M = K // (q * a ** (L + 1))
            if M < 1:
                break
            x = 1 / (L + 1)
            shapes = 2 * log2(q) - 2 * q * (x * log2(x) + (1 - x) * log2(1 - x))
            best = min(best, cut_bound(a, N, M, 1, (q - 1) * log2(a)) + shapes)
        return best

    return least(lambda q: bound(q) >= level - MARGIN, K + 1)


def best_cut_on_path(a, N, K, level):
    """Lemma 4 on a single path, with the best cut by dynamic programming."""

    def bound(q):
        M = K // q
        cost = [0.0] * q
        for n in range(1, q):
            cost[n] = min(
                [log2(1 + a**n / M)] + [log2(min(N, a**c) + a**c / M) + cost[n - c] for c in range(1, min(n, 40) + 1)]
            )
        return cost[q - 1]

    return least(lambda q: bound(q) >= level - MARGIN, 999)


def tree_paths(leaves, symbols, level):
    """Proposition 3(a): leaves to open for a Reed-Solomon code of dimension 8,192."""
    return ceil(level / log2(leaves / (8191 // symbols)))


def tree_calls(a, height, paths):
    return sum(min(a**j, paths) for j in range(height + 1))


def clustered_bits(M, c, t, f):
    """Lemma 11 of coupled-short-tags: -log2 of the bound for t paths through c
    of the M nodes of a level, all ending in a fraction f of the leaves."""
    return -max(sum(log2((m - i) / (M - i)) for i in range(c)) + t * log2(M * f / m) for m in range(c, M + 1))


def clustered_calls(a, height, symbols, level=128):
    """The fewest calls with clustered paths and the levels above hashed whole.
    Returns (calls, M, c, t, bits)."""
    f, t0 = (8191 // symbols) / a**height, tree_paths(a**height, symbols, level)
    best = None
    for depth in range(1, 6):
        M = a**depth
        for t in range(t0, t0 + 4):
            c = next((c for c in range(ceil(t / 2), min(M, t) + 1) if clustered_bits(M, c, t, f) >= level), None)
            if c is not None:
                cand = ((M - 1) // (a - 1) + c + t * (height - depth), M, c, t, clustered_bits(M, c, t, f))
                best = cand if best is None else min(best, cand)
    return best


def walk_calls(a, N, level=128):
    """Proposition 3(b), granting nu = 2 sqrt(D-1)/D and a-1 symbols a vertex.
    Returns (calls, d0, layers)."""
    best = None
    for d in range(1, 12):
        D = a**d
        nu = 2 * (D - 1) ** 0.5 / D
        vertices = N / (1 + (D - 1) / (a - 1))  # a vertex and its tree of successors
        rho0 = 8192 / (a - 1) / vertices
        if rho0 >= 1 or nu >= 1:
            continue
        e = ceil(level / -log2(nu + (1 - nu) * rho0))
        cand = (round(e + (e - 1) * d + max(0, log(vertices / e, a))), d, e)
        best = cand if best is None else min(best, cand)
    return best


# (output bits, a, b, N, tree height, symbols per leaf)
SHAPES = [
    (256, 2, 512, 2**17, 16, 2),
    (256, 3, 768, 88573, 10, 3),
    (256, 4, 1024, 87381, 8, 4),
    (128, 4, 512, 87381, 8, 2),
    (128, 5, 768, 97656, 7, 3),
    (128, 6, 768, 55987, 6, 3),
    (128, 7, 896, 137257, None, None),
]


def row(*cells):
    print("  " + "  ".join(f"{c:>8}" for c in cells), flush=True)


def main():
    print(f"k = {K_SET:.1f} bits for 8,192 elements of 255 bits")
    K2 = budget(512)

    print("\nC. Caps at a = 2, N = 2^17, 26 paths: calls below the cap")
    for c in (3, 5):
        q = least(lambda q: cut_bound(2, 2**17, K2 // q, 1, q + 26 * (c - 1)) >= 128 - MARGIN, 999)
        print(f"  c = {c}: Theorem 1 {q}, Theorem 3 {any_verifier(2, K2, 128) - (2**c - 1)}")

    print("\nD. Root-down verifiers, for the seven shapes at level 128")
    print("  Theorem 4:", [root_down(a, N, budget(b), 128) for _, a, b, N, *_ in SHAPES])
    print("  Theorem 3:", [any_verifier(a, budget(b), 128) for _, a, b, *_ in SHAPES])

    print("\nF. Walks: calls (d0, layers)")
    for w in (17, 24):
        print(f"  N = 2^{w}:", "; ".join("a = %d: %d (%d, %d)" % (a, *walk_calls(a, 2**w)) for a in (2, 3, 4)))
    print("   One path in a tree of any size: height, calls, one-piece bound")
    for _, a, b, *_ in SHAPES[:3]:
        height = ceil((128 + log2(8191 // (b // 256))) / log2(a))
        print(f"  a = {a}: {height}, {height + 1}, {one_piece(a, budget(b), 128)}")

    print("\nG. Shapes, no grinding")
    row("sigma", "a", "b", "N", "level", "K", "any", "one", "fixed", "typed")
    for s, a, b, N, *_ in SHAPES:
        K = budget(b)
        row(s, a, b, N, 128, K, any_verifier(a, K, 128), one_piece(a, K, 128), fixed(a, N, K, 128), typed(a, N, K, 128))
    for a, b, N in ((2, 768, 2**17), (3, 1152, 88573)):
        K = budget(b, 256, 384)
        row(
            384,
            a,
            b,
            N,
            256,
            K,
            any_verifier(a, K, 256),
            one_piece(a, K, 256),
            fixed(a, N, K, 256),
            typed(a, N, K, 256),
        )
    q = fixed(2, 2**17, K2, 128)
    _, t, rho = best_threshold(2, 2**17, K2 // q, 1)
    print(f"   First row, Theorem 1: M = {K2 // q}, t = {t:.2f}, rho = {rho:.3f}")

    print("\nG. Theorem 1 under other details, for the seven shapes at level 128")
    for w in (24, 40):
        print(f"  N = 2^{w}:", [fixed(a, 2**w, budget(b), 128) for _, a, b, *_ in SHAPES])
    for u in (17, 256):
        print(
            f"  graph depends on the object, 2^{u} names:",
            [fixed(a, N, budget(b + (a + 1) * log2(2**u + 1)), 128) for _, a, b, N, *_ in SHAPES],
        )
    print("  104 more data bits a call:", [fixed(a, N, budget(b + 104), 128) for _, a, b, N, *_ in SHAPES])
    print("  ell = 8,192:", [fixed(a, N, budget(b, ell=8192), 128) for _, a, b, N, *_ in SHAPES])
    for g in (16, 20):
        print(f"  {g} grinding bits:", [fixed(a, N, budget(b), 128 - g) for _, a, b, N, *_ in SHAPES])
    print("   Lemma 2(a) with T_P = 2N: level, any verifier, fixed wiring")
    for _, a, b, N, *_ in SHAPES[:3]:
        level = 128 - log2(4 * N + 2)
        print(f"  a = {a}: {level:.1f}, {any_verifier(a, budget(b), level)}, {fixed(a, N, budget(b), level)}")

    print("\nG. Smaller sets at a = 2, N = 16 n: n, K, fixed wiring, rehashing")
    for n in (4096, 1024, 512, 256):
        K = budget(512, k=set_bits(n))
        row(n, K, fixed(2, 16 * n, K, 128), n // 2)

    print("\nG. One input of a fold: 2^23 bits, 24 grinding bits")
    row("sigma", "a", "b", "level", "K", "spare", "log N", "any", "fixed", "typed")
    for s, a, b, level, K, ws in (
        (256, 2, 512, 104, 16350, (19, 24)),
        (256, 3, 768, 104, 10900, (18, 23)),
        (128, 6, 768, 104, 10900, (18, 23)),
        (384, 2, 768, 232, 10900, (24,)),
    ):
        for w in ws:
            row(
                s,
                a,
                b,
                level,
                K,
                2**23 - K * b,
                w,
                any_verifier(a, K, level),
                fixed(a, 2**w, K, level),
                typed(a, 2**w, K, level),
            )

    print("\nG. Trees, honest digest")
    row("a", "b", "height", "symbols", "paths", "calls", "symbols read")
    for _, a, b, _, h, s in SHAPES[:6]:
        t0 = tree_paths(a**h, s, 128)
        row(a, b, h, s, t0, tree_calls(a, h, t0), s * t0)
    print("   Clustered paths: t paths through c of the M nodes of one level")
    row("a", "b", "M", "c", "t", "calls", "-log eps0")
    for _, a, b, _, h, s in SHAPES[:6]:
        calls, M, c, t, bits = clustered_calls(a, h, s)
        row(a, b, M, c, t, calls, f"{bits:.2f}")
    print("   The binary tree's codeword of 2^17 symbols, with and without chained calls")
    for level in (128, 135):
        t0 = tree_paths(2**16, 2, level)
        t1 = tree_paths(2**15, 4, level)
        chained = 2 * t1 + 8 * t1 + 64  # leaves of two calls, paths below depth 7, a cap of 128 labels
        print(f"  error 2^-{level}: {t0} paths, {tree_calls(2, 16, t0)} calls; chained, {t1} paths, {chained} calls")

    print("\nG. The five-input mode: two trees of height 7")
    N, symbols = 2 * 3 * (5**7 - 1) // 4 + 1, 2 * 5**7
    t0 = tree_paths(symbols, 1, 128)
    print(
        f"  N = {N}, symbols = {symbols}, opened = {t0}, log eps0 = {t0 * log2(8191 / symbols):.1f},",
        f"calls = {1 + 6 + 30 + t0 * 2 * 5}, Theorem 1 at a = 3, b = 512: {fixed(3, N, K2, 128)}",
    )

    print("\nH. The best cut of Lemma 4 on one path")
    for _, a, b, N, *_ in SHAPES[:2]:
        print(f"  a = {a}: {best_cut_on_path(a, N, budget(b), 128)}")


if __name__ == "__main__":
    main()
