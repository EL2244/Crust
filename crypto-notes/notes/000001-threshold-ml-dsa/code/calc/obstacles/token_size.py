#!/usr/bin/env python3
"""Figures for the bounds on the size of a one-round token (proofs/token-size.md).

Run: python3 token_size.py   (under a minute)

Part 1 is Theorem 1 at the rows of Flurry (specs/flurry.md, Table 1; widths as short-keys/flurry_numbers.out prints them).
Part 2 is the finder of Lemma 3 and Theorem 2 at the widths of Whiteout's set Wide. Part 3 is Theorem 5 at the values
of M in rime/variant_constants.out.
"""
import math
import os

import numpy as np

Q = 8380417
TAU = 49
LOG_C = math.log2(math.comb(256, TAU)) + TAU
BETA = 1048182


def zero_at_a_root(tau):
    """Chance that a uniform challenge of tau signs vanishes at a fixed root of X^256 + 1 modulo q, by Fourier sums."""
    assert all(pow(10, (Q - 1) // f, Q) != 1 for f in (2, 3, 11, 31)) and pow(1753, 256, Q) == Q - 1
    orbits = (Q - 1) // 512
    k = np.array([pow(10, j, Q) for j in range(orbits)], dtype=np.int64)    # 10 generates the units
    e = np.zeros((tau + 1, orbits))
    e[0] = 1.0
    z = 1
    for i in range(256):
        c = np.cos(2 * math.pi * ((k * z) % Q) / Q)
        for w in range(min(i + 1, tau), 0, -1):                             # running mean of products of w cosines
            e[w] = (e[w] * (i + 1 - w) + e[w - 1] * c * w) / (i + 1)
        z = z * 1753 % Q
    return (1 + 512 * e[tau].sum()) / Q


def rounding(bits):
    return 0.0 if bits >= 23 else ((Q / 2 ** bits) ** 2 - 1) / 12


def digit_bits(rows, var0, log_k):
    """Theorem 1 with the test at (1 + 2/n) times the second moment var0, for rho >= 1/2 and delta <= 2^-20, where p F / rho >= 1/(1 + n/2) - 2^-13.99 - 2^-19."""
    n = 256 * rows
    var = var0 * (1 + 2 / n)
    return n * math.log2(Q / math.sqrt(2 * math.pi * math.e * var)) - LOG_C - log_k + math.log2(1 / (1 + n / 2) - 2 ** -13.99 - 2 ** -19)


XS = np.arange(1, 40001, dtype=float)


def log_z(lam):
    """ln of the sum of exp(-lam x^2) over the integers, from above."""
    if lam < 1e-4:
        return 0.5 * math.log(math.pi / lam) + 1e-9
    return math.log1p(2 * np.exp(-lam * XS[: int(30 / math.sqrt(lam)) + 2] ** 2).sum())


def least_bytes(need, share, var_col):
    """Least bytes 192 (b_D + sum of b_j) for which the count of digit vectors can reach 2^need."""
    top = 420
    best = None
    mus = [2.0 ** (x / 8) / share for x in range(8 * 6, 8 * 13)]
    table = []
    for mu in mus:
        gain = {b: 256 * log_z(mu * max(var_col, rounding(b))) for b in range(1, 24)}
        dp = [0.0] * (top + 1)
        for total in range(1, top + 1):
            dp[total] = max([dp[total - 1]] + [dp[total - b] + gain[b] for b in range(1, 24) if b <= total])
        table.append(dp)
    for b_d in range(1, 24):
        left = share - rounding(b_d)
        if left <= 0:
            continue
        for total in range(1, top + 1):
            if min(mu * left + dp[total] for mu, dp in zip(mus, table)) / math.log(2) >= need:
                if best is None or b_d + total < best:
                    best = b_d + total
                break
    return 192 * best


def part1():
    p0 = zero_at_a_root(TAU)
    print(f"challenges: 2^{LOG_C:.2f}; log2 chance of a zero at one root {math.log2(p0):.3f} (log2 q = {math.log2(Q):.3f}); "
          f"not a unit: at most 2^{math.log2(256 * p0):.3f}")
    print(f"  control, two signs (the exact chance is 0): {abs(zero_at_a_root(2)) < 1e-12}")
    print("T of N: root of the share S of a token, deviation of the residual; bits and bytes with 6 rows; with 5 rows (k F / rho = 2^15, columns with noise of variance 20/3 or their rounding); bytes with 6 rows at variance 2")
    for t, n, width, b_w in ((3, 5, 5591, 11), (17, 25, 2464, 12), (67, 100, 1204, 13)):
        for name, share in (("all N tokens have columns", width ** 2 + rounding(b_w)), ("T tokens have columns", (width ** 2 + rounding(b_w)) * n / t)):
            var0 = share + TAU * (n - t + 1) * 40.48 ** 2
            out = []
            for rows in (6, 5):
                need = digit_bits(rows, var0, 15)
                out.append(f"{math.floor(need)}, {least_bytes(need, share, 20 / 3)}")
            print(f"  {t} of {n}, {name}: {math.sqrt(share):.0f}, {math.sqrt(var0):.0f}; {out[0]}; {out[1]}; {least_bytes(digit_bits(6, var0, 15), share, 2)}")


def steered():
    """Bits that a test at (1 + 1/64) times the second moment costs beside the test above, for a pick among 256 challenges."""
    wide = -768 * math.log2(1 + 1 / 64) + math.log2(1 / 65 - 2 * 2 ** -6.99 / 2 - 2 ** -19)
    print(f"  a pick among 256 scored challenges, rho = 1: {(-768 * math.log2(1 + 2 / 1536) + math.log2(1 / 769 - 2 ** -13.99 - 2 ** -19)) - wide:.1f} bits fewer")


def signed_sum(base, level):
    """Distribution of a sum of 2^(level - 1) digits, half of them subtracted."""
    p = np.ones(base) / base
    for _ in range(level - 1):
        p = np.convolve(p, p[::-1])
    return p


def cleared(base, k, log_q, log_fail=-8.0):
    """Most coordinates that Lemma 3 clears with 2^log_q offers and 2^k terms, failing with chance at most 2^log_fail."""
    total, size = 0, log_q
    for i in range(1, k):
        p = signed_sum(base, i)
        s = -np.log2(p)
        h = float((p * s).sum())
        v = max(0.0, float((p * s * s).sum()) - h * h)
        n = 0
        while (n + 1) * h + math.sqrt((n + 1) * v) <= size - 2:
            n += 1
        total += n
        size -= math.log2(9) + 1e-9
    p = signed_sum(base, k)
    c2, c3 = math.log2((p ** 2).sum()), math.log2((p ** 3).sum())
    n = 0
    while np.logaddexp2(1 + 1e-9 - 2 * size - (n + 1) * c2, 2 - size + (n + 1) * (c3 - 2 * c2)) <= log_fail - 1e-6:
        n += 1
    return total + n


def toy_finder(base, k, blocks, count, seed):
    """Runs the pairing on small digits, and returns whether it ends in a true relation on 2^k distinct offers."""
    rng = np.random.default_rng(seed)
    u = rng.integers(0, base, size=(count, sum(blocks)))
    items = [((j,), (), u[j]) for j in range(count)]
    at = 0
    for n in blocks:
        waiting, nxt = {}, []
        for it in items:
            key = tuple(it[2][at:at + n])
            if key in waiting:
                o = waiting.pop(key)
                nxt.append((it[0] + o[1], it[1] + o[0], it[2] - o[2]))
            else:
                waiting[key] = it
        items, at = nxt, at + n
    if not items:
        return False
    plus, minus, _ = items[0]
    return len(set(plus + minus)) == 2 ** k and len(plus) == len(minus) and not (u[list(plus)].sum(0) - u[list(minus)].sum(0)).any()


def part2():
    print("terms n: least signers at deviations 124000 and 24500; log2 offers Q for 256 ternary digits; views V and log2 VQ at F = 2; log2 of VQ over 1/(8FV) at F = 2, 2^5, 2^15, 2^24, 2^26, 2^40")
    for k in (1, 2, 3, 4):
        n = 2 ** k
        size = (BETA - 196 * n) / n
        kappa = 1
        while (1280 * math.erfc(size / (124000 / math.sqrt(kappa)) / math.sqrt(2))
               + 1536 * math.erfc(size / (24500 / math.sqrt(kappa)) / math.sqrt(2)) + 2 ** -8 > 1 / (2 * n)):
            kappa += 1
        lq = 60.0
        while cleared(3, k, lq) < 256:
            lq += 0.5
        a, b = 1 - 1 / (2 * n), 1 - 1 / n
        d = a * math.log2(a / b) + (1 - a) * math.log2((1 - a) / (1 - b))
        views = lambda log_f: 2 * n * math.ceil((log_f + 2) / d / (2 * n))
        print(f"  {n}: {kappa}; {lq:.1f}; {views(1)}, {lq + math.log2(views(1)):.1f}; " + ", ".join(f"{lq + 3 + f + 2 * math.log2(views(f)):.1f}" for f in (1, 5, 15, 24, 26, 40)))
    print(f"MSIS at 201.5 bits and twice MLWE at 203.8 join to {-math.log2(2 ** -201.5 + 2 * 2 ** -203.8):.1f}")
    print("bits of digits that 2^128 and 2^160 offers clear, in bases 2, 3 and 31")
    for k in (1, 2, 3, 4):
        print(f"  n = {2 ** k}: " + "; ".join(", ".join(f"{cleared(b, k, lq) * math.log2(b):.0f}" for b in (2, 3, 31)) for lq in (128, 160)))
    print(f"toy: relations on 8 offers among 20,000, in 20 runs: {sum(toy_finder(3, 3, (6, 4, 5), 20000, s) for s in range(20))}; "
          f"control with 200 offers: {sum(toy_finder(3, 3, (6, 4, 5), 200, s) for s in range(20))}")


def part3():
    rows, name = {}, None
    here = os.path.dirname(os.path.abspath(__file__))
    for line in open(os.path.join(here, "..", "rime", "variant_constants.out")):
        if line.startswith("suite "):
            name = line.split(":")[0]
        elif name and line.count("|") > 3:
            t, n = line.split("|")[0].split()
            rows[name, int(t), int(n)] = float(line.split("|")[1])
    print("most gain of several challenges on one nonce, (M - 1)^T")
    for key in (("suite 6", 2, 3), ("suite 6", 3, 5), ("suite 6", 8, 8), ("suite 5", 2, 3), ("suite 5", 3, 5)):
        print(f"  {key[0]}, {key[1]} of {key[2]}: M = {rows[key]}, {100 * (rows[key] - 1) ** key[1]:.2f}%")
    rng = np.random.default_rng(1)
    worst = 0.0
    for _ in range(20000):
        t = int(rng.integers(2, 6))
        caps = rng.uniform(0.5, 1, size=(t, 3))
        g = np.zeros((t, 3))
        for i in range(t):  # a vertex: the cap at one index and the rest at another
            a, b = rng.choice(3, 2, replace=False)
            g[i, a], g[i, b] = caps[i, a], 1 - caps[i, a]
        ratio = (1 - caps.min()) / caps.min()
        worst = max(worst, g.prod(0).sum() / ((1 + ratio ** t) * caps.prod(0).max()))
    print(f"  random rates stay within the bound: {worst <= 1}; largest ratio {worst:.3f}")


if __name__ == "__main__":
    part1()
    steered()
    part2()
    part3()
