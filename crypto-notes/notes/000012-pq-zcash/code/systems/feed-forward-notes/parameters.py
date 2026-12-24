"""Parameter sets, error terms and unsigned sizes of Sections D, F, G and I. Logarithms are base 2."""

from collections import Counter
from functools import lru_cache
from math import ceil, comb, factorial, lgamma, log, log2

COPIES = 16
LOG_P = log2(2**64 - 2**32 + 1)


def log_binomial(n, k):
    return (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(2)


def convolve(a, b, weight, into):
    for x, u in a.items():
        for y, v in b.items():
            into[x + y] += weight * u * v


@lru_cache(None)
def lane_tree(n):
    """Set partitions of n lanes, by number of blocks and by the nodes below the root of the lane tree that
    the blocks' paths use. Lanes of one block hide seeds with the same y."""
    if n == 1:
        return {1: {0: 1}}
    result = {}
    for a, left in lane_tree((n + 1) // 2).items():
        for b, right in lane_tree(n // 2).items():
            for r in range(min(a, b) + 1):
                shifted = {cost + a + b: count for cost, count in left.items()}
                convolve(
                    shifted, right, comb(a, r) * comb(b, r) * factorial(r), result.setdefault(a + b - r, Counter())
                )
    return result


@lru_cache(None)
def top_tree(depth, b):
    """Sets of b leaves of a binary tree, by the number of nodes on their paths."""
    if b == 0:
        return {0: 1}
    if depth == 0:
        return {1: 1} if b == 1 else {}
    result = Counter()
    for i in range(b + 1):
        convolve(
            {nodes + 1: count for nodes, count in top_tree(depth - 1, i).items()}, top_tree(depth - 1, b - i), 1, result
        )
    return result


def copath_sizes(lanes, ell):
    """The number of challenges Delta for each size of co-path, which is nodes on paths - 2 lanes + 1."""
    nodes = Counter()
    for b, bottom in lane_tree(lanes).items():
        convolve(bottom, top_tree(ell, b), factorial(b), nodes)
    assert sum(nodes.values()) == 2 ** (ell * lanes)
    return {n - 2 * lanes + 1: count for n, count in nodes.items()}


def allowed(lanes, ell, limit):
    """log p_A, and the mean size of an allowed co-path."""
    good = {size: count for size, count in copath_sizes(lanes, ell).items() if size <= limit}
    total = sum(good.values())
    return log2(total) - ell * lanes, sum(s * c for s, c in good.items()) / total


def quantum(eps, nu, log_gamma_over_f):
    """log of 6 q^2 max(eps, 2 q 2^-nu, gamma q / |F|), as a function of log q."""
    return lambda q: log2(6) + 2 * q + max(eps, 1 + q - nu, q + log_gamma_over_f)


def reaches_one(bound):
    return next(x / 100 for x in range(1000, 20000) if bound(x / 100) >= 0)


def honest(calls, eps, nu, log_gamma_over_f):
    """The supply bounds after the honest payments, two rows each, that fill a table."""
    print(f"  log of calls to H and the challenge oracles per honest payment {log2(calls):.2f}", end="")
    for rows in (26, 32):
        q = rows - 1 + log2(calls)
        classical = log2(2.0 ** (q + eps) + 2.0 ** (2 * q + max(-nu, log_gamma_over_f - 1)))
        bound = quantum(eps, nu, log_gamma_over_f)(q)
        print(f"; 2^{rows} rows: log of the quantum bound {bound:.1f}, classical {classical:.1f}", end="")
    print()


# Single transactions. Seeds have 32 bytes and ell = 8; nu, K and F are in bytes.
SINGLE = {
    "P1": dict(lanes=15, z=10, limit=96, nu=32, K=20, F=34),
    "P2": dict(lanes=32, z=8, limit=208, nu=48, K=37, F=51),
}
CYCLES = ((26, 0, 91, 4), (32, 0, 256, 4), (32, 14, 64, 3))


def single_bytes(s, d, A, D):
    """Bytes of an input, an output and the reference payment."""
    lanes, nu, K, a = s["lanes"], s["nu"], s["K"], s["F"] + 7
    tree = nu + 32 * s["limit"] + lanes * nu
    segments = lanes * (a + a + ceil((d + D * A) / 8) + d * K) + (d + 1) * nu
    one_input = tree + 4 * nu + 1 + segments
    one_output = lanes * a + a + 16
    # exit and counters, salt, three adders' carries, masks, u-tilde with pi, Delta
    shared = 11 + nu + lanes * (3 * 7 + D * K) + D * K + lanes + 4
    return one_input, one_output, 2 * one_input + 2 * one_output + shared


def single():
    print("Single transactions")
    for name, s in SINGLE.items():
        lanes, nu, K, F = s["lanes"], s["nu"], s["K"], s["F"]
        blocks, g = ceil((2 * F + 7) / K), COPIES * lanes
        log_pa, _ = allowed(lanes, 8, s["limit"])
        terms = (2 - s["z"] - 8 * lanes, log2(lanes * (blocks - 1)) + 26 - 8 * K, log2(comb(lanes, 2)) + 24 - 8 * K)
        print(
            f"{name}: T {s['limit']}, log p_A {log_pa:.2f}, n_E {blocks}, g {g}, row {2 * F + 7}, invoice {F + 7 + nu}"
        )
        print("  log of Open %.1f, Fold %.1f, Hash %.1f" % terms, f"g^2/(2|F|) {log2(g * g / 2) - 8 * F:.1f}", end=", ")
        print(f"theft per try {-s['z'] - 8 * lanes}")
        print(
            f"  calls: note {3 * COPIES * lanes * 256}, per input {5 * lanes * 256}, log of grinding {s['z'] - log_pa:.1f}"
        )
        for rows, d, A, D in CYCLES:
            assert 2**d * A**D >= 2**rows
            i, o, total = single_bytes(s, d, A, D)
            print(f"  2^{rows} rows, (d, A, D) = {d, A, D}: input {i}, output {o}, payment {total}", end="")
            print(
                f", leaves listed {total + 2 * (d + 1) * nu}, paths at M = 2^22 {total + 44 * (d + 1) * nu}"
                if d
                else ""
            )
        for bits in (8 * nu, 8 * nu + 8):
            bound = quantum(max(terms), bits, 2 * log2(g) - 8 * F)
            at = f", and is {2 ** bound(128):.3f} at 2^128" if bound(128) < 0 else ""
            print(f"  nu = {bits}: the quantum bound reaches 1 at 2^{reaches_one(bound)} queries{at}")
        if name == "P1":
            # seed commitments of two new notes, grinding, and those of two inputs on each side
            calls = 2 * COPIES * lanes * 256 + 2 ** (s["z"] - log_pa) + 4 * lanes * 256
            honest(calls, max(terms), 8 * nu, 2 * log2(g) - 8 * F)


# Batches. ell = 7 and z_x = 28; target is the bound on each edge.
BATCH = {
    "P1": dict(target=128, e=2, m=3, lanes=19, z=10, limit=98, nu=32, salt=16),
    "P2": dict(target=262, e=5, m=2, lanes=37, z=11, limit=205, nu=48, salt=0),
}
SHAPES = {26: ((16, 8, 8), 16), 32: ((32, 32, 16), 18)}


def batch_set(b, rows, log_n):
    folds, top = SHAPES[rows]
    D, target, pads = max(16, top, *folds), b["target"] + log_n, sum(a - 1 for a in folds)
    constrained = 2 * (b["lanes"] + 2 * b["m"] + 1 + len(folds) + top + 13 + pads) + 2 * (13 + b["m"]) + D - 1
    for t in range(10, 200):
        n_f, N = constrained + t + 1, 2**14 // t * t
        s = next(s for s in range(1, 200) if (s + 1) * LOG_P >= target + log_binomial(N, n_f + 2 * s + 1))
        if t * log2(N / (n_f + 3 * s)) >= target - 28:
            break
    L, nu, lanes = 8 * b["e"], b["nu"], b["lanes"]
    tree = nu + 32 * b["limit"] + lanes * nu
    one_input = lanes * L + 4 * nu + 1
    # sigma, r, counter, Delta, exit, number of trees and length of the message; outputs; columns
    rest = 2 * nu + 4 + ceil(7 * lanes / 8) + 7 + 1 + 2 * (b["m"] * L + 16) + t * (2 * L + 8 + b["salt"])
    zeros = lambda bad: max(0, ceil(target + log2(bad) - b["e"] * LOG_P))
    return dict(
        t=t,
        n_f=n_f,
        s=s,
        N=N,
        D=D,
        top=top,
        L=L,
        nu=nu,
        zeros=(zeros(1), [zeros(a - 1) for a in folds], zeros(1), zeros(D)),
        one=tree + 2 * one_input + rest,
        two=2 * tree + 2 * one_input + rest,
        clear=8 * (n_f + s) + L * (2 * pads + D + n_f),
        entries=2 * n_f + s + 2 * pads + D,
        pin=log_n + log_binomial(N, n_f + 2 * s + 1) - (s + 1) * LOG_P,
        spot=log_n - 28 - t * log2(N / (n_f + 3 * s)),
    )


def batch():
    print("Batches")
    for name, b in BATCH.items():
        lanes, m, log_L = b["lanes"], b["m"], b["e"] * LOG_P
        log_pa, mean = allowed(lanes, 7, b["limit"])
        g = COPIES * comb(lanes, m)
        gamma = max(2 * log2(g), 52 + log2(g) + 20)
        edge3 = -b["z"] + log2(2.0 ** (7 * (m - 1 - lanes)) + 2.0 ** (log_pa + log2(lanes + 1) - log_L))
        print(
            f"{name}: T {b['limit']}, log p_A {log_pa:.2f}, mean co-path {mean:.1f}, log of grinding {b['z'] - log_pa:.1f}"
        )
        print(f"  g {g}, log of edge 3 {edge3:.2f}, gamma/(2|F|) {gamma - 1 - m * log_L:.1f}", end=", ")
        print(f"theft per try {-b['z'] + max(-7 * lanes, 1 + log_pa - log_L):.1f}")
        print(
            f"  the quantum bound reaches 1 at 2^{reaches_one(quantum(-b['target'], 8 * b['nu'], gamma - m * log_L))} queries"
        )
        print(
            f"  calls: lone note {3 * COPIES * lanes * 128}, note in a family of eight {10 * COPIES * lanes * 128 // 8}"
        )
        for rows in SHAPES:
            for log_n in (10, 8, 6):
                p = batch_set(b, rows, log_n)
                print(
                    f"  2^{rows} rows, 2^{log_n} slots: t {p['t']}, n_f {p['n_f']}, s {p['s']}, N' {p['N']}, D {p['D']}",
                    end=", ",
                )
                print(f"zero bits {p['zeros']}, log of edge 1 {p['pin']:.1f}, edge 7 {p['spot']:.2f}")
                print(
                    f"    slot with one tree {p['one']}, two {p['two']}; messages {p['clear']} bytes, {p['entries']} entries"
                )
        if name == "P1":
            # own grinding, a share of the batch's, leaves and their tree, and seed commitments as above
            p = batch_set(b, 26, 10)
            z_0, z_folds, z_lambda, z_zeta = p["zeros"]
            shared = sum(2**z for z in (z_0, *z_folds, z_lambda, z_zeta, 28)) / 2**10
            calls = 2 ** (b["z"] - log_pa) + shared + 2 * p["N"] + (2 * COPIES + 4) * lanes * 128
            honest(calls, -b["target"], 8 * b["nu"], gamma - m * log_L)
    p = batch_set(BATCH["P1"], 26, 10)
    size = p["n_f"] + 2 * p["s"] + 1
    print(f"Lemma 4 at P1, 2^26 rows: log of the sets of {size} positions {log_binomial(p['N'], size):.0f}", end=", ")
    print(f"of the error for each {-(p['s'] + 1) * LOG_P:.0f}")
    b, (folds, top) = BATCH["P1"], SHAPES[26]
    one_input = b["lanes"] + 2 * b["m"] + 1 + len(folds) + top + 13 + sum(a - 1 for a in folds)
    for what, wires in (("output", 13 + b["m"]), ("input", one_input)):
        pin = 10 + log_binomial(p["N"], size + wires) - (p["s"] + 1) * LOG_P
        print(f"  with the same t, s and N', a third {what} adds {wires} wires: log of edge 1 {pin:.2f}")


def store():
    print("Static store at P1: rows of 38 symbols, tiles of 512 rows, 2^16 files")
    s, tile = SINGLE["P1"], 38 * 512
    print(f"  store / table {2 * 2**16 / (75 * 512):.2f}, tile {75 * 512} bytes")
    for t in range(75, 79):
        error = log_binomial(tile - 1, t) - log_binomial(2**16, t)
        print(f"  t' {t}: log of step 1 {error:.2f}, times 2 tau {error + log2(2 * s['lanes']):.2f}", end="; ")
        print(f"reads {2 * t} bytes a tile, 1/{75 * 512 / (2 * t):.0f} of the table", end=", ")
        print("%.1f MB at 2^26 rows, %.2f GB at 2^32" % (2 * t * 2**17 / 1e6, 2 * t * 2**23 / 1e9))
    print(f"  corrections for the quotient of one input: {s['lanes'] * 2 * (tile - 38)} bytes")


if __name__ == "__main__":
    single()
    batch()
    store()
