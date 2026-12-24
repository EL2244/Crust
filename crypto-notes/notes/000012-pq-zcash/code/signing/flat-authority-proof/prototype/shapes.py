"""Searches hiding shapes of two levels, or three for ML-DSA, with a round error of at most 2^-132, by the formulas of the prover's Shape::bits.

For each circuit and each code length at level 0, which sets the proving time, it prints the shortest shape with at
most 21 bits of grinding, with the seeded pin and without it. The sets f, m and s double the size of the first code's strata in turn.
The output is ../shapes.txt."""
from functools import lru_cache
from math import ceil, lgamma, log, log2, sqrt

# At most 118 seeds, so that one round draws at most 236 words (K6 in H.1 of the standard-parts design).
TARGET, GRIND, ROWS, SEEDS = 132, 21, 52, 118


def lg(x):
    return (x - 1).bit_length()


def choose(n, k):
    return (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(2)


@lru_cache(None)
def grinding(t, d, D, first, m_before):
    """The least grinding of an unpinned level with t queries, length t 2^d and degree D."""
    n, best = t << d, None
    if n < D + 3:
        return None
    for e in range(2, 11):
        M = 1 << e
        a = ceil(sqrt(D / n) * (1 + 0.5 / M) * n)
        if a > n:
            continue
        L = n * (a - D) / (a * a - n * D)
        fold = 192 - log2(8 / 3 * n * (M + 0.5) ** 3 * n / D + L * (2 ** 31 if first else L * 2 ** m_before))
        if fold >= TARGET:
            g = max(0, ceil(TARGET + t * log2((a - 1) / n)))
            best = g if best is None else min(best, g)
    return best


@lru_cache(None)
def agreement(n, k, rho, w):
    """The least agreement threshold at which the seeds' round meets the target."""
    def enough(a):
        return rho * (64 - log2(w)) + choose(a - rho, k + rho - 1) - choose(n, k + 2 * rho - 1) >= TARGET + 0.01
    lo, hi = k + 3 * rho - 2, n
    if lo > hi or not enough(hi):
        return None
    while lo < hi:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if enough(mid) else (mid + 1, hi)
    return lo


def words(nb, dim, levels, pin):
    """The proof's length; levels lists (k, d, t, g)."""
    m = nb + 8 - sum(v[0] for v in levels)
    n = 4 + ROWS + 10 + 189 + 6 * (nb + 8) + 6 + 18 + 48 + 3 + 192 + 36 + 6
    for l, (k, d, t, _) in enumerate(levels):
        n += 1 + t * ((3 << k if l else ROWS + 11) + 4 * d) + (4 + 3 + 6 * k if l else 0)
    if not pin:
        return n + 3 * dim + 6 * m
    rho, _, mm = pin
    k2 = dim + (3 << mm) - 1
    sums = lg(3 << levels[-1][0]) + max(m, lg(max(dim + rho - 1, k2)))
    return n - 3 + dim + rho - 1 + 3 * (dim >> mm) + k2 + 6 * sums


def fewest(d, D, first, m_before, most):
    """The fewest queries at an unpinned level, and their grinding."""
    for t in range(10, most + 1):
        g = grinding(t, d, D, first, m_before)
        if g is not None and g <= GRIND:
            return t, g


def pinned_levels(dim, k, m, longest):
    for d in range(9, longest + 1):
        for t in range(10, 45):
            n = t << d
            for mm in range(2, 6):
                if dim % (1 << mm) or mm >= m:
                    continue
                for rho in range(10, SEEDS + 1, 2):
                    k2 = dim + (3 << mm) - 1
                    mp = max(m, lg(max(dim + rho - 1, k2)))
                    a = agreement(n, dim, rho, 3 << k)
                    if a is None or mp > m + 1 or 1 << mp > n:
                        continue
                    g = ceil(TARGET + t * log2((max(a, k2 + rho - 1) - 1) / n))
                    if g <= GRIND:
                        yield (k, d, t, max(g, 0)), (rho, a, mm)
                        break


def unpinned_levels(D, k, m_before, longest):
    for d in range(9, longest + 1):
        if x := fewest(d, D, False, m_before, 63):
            yield (k, d, *x), None


def best(blocks, d0, pinned, queries=63, folds=((4,), (5,))):
    """The shortest shape and its length in bytes. folds lists the choices of k for the levels after the first."""
    nb, found, longest = lg(blocks), [], min(d0, 14)
    for ks in folds:
        m, k = nb + 2 - sum(ks), ks[-1]
        least = ceil(blocks * 4 / 2 ** sum(ks))
        for dim in sorted({least, *(-(-least >> s) << s for s in range(2, 6))}):
            first = fewest(d0, (dim << sum(ks)) - 1, True, 0, queries)
            if dim > 1 << m or not first:
                continue
            heads = [[(6, d0, *first)]]
            if len(ks) == 2:
                heads = [heads[0] + [v] for v, _ in unpinned_levels((dim << k) - 1, ks[0], nb + 2, longest)]
            lasts = pinned_levels(dim, k, m, longest) if pinned else unpinned_levels(dim - 1, k, m + k, longest)
            for last, pin in lasts:
                for head in heads:
                    levels = head + [last]
                    text = f"{nb},{ROWS},1,1,8,1,{dim}," + ",".join(str(x) for v in levels for x in v)
                    if pin:
                        text += "/{},{},{}".format(*pin)
                    found.append((8 * words(nb, dim, levels, pin), text))
    return min(found, default=None)


if __name__ == "__main__":
    # 64 blocks of masks, one public block and 120 shared calls, rounded up to a multiple of r; then 339 calls a check.
    for r in (3, 4, 8, 16):
        blocks = -(-185 // r) * r + 339 * r
        for pinned in (True, False):
            for i, name in enumerate("fms"):
                print(f"A{r}{name}{'' if pinned else '-unpinned'} {best(blocks, lg(blocks) + i, pinned)[1]}@73")
    # ML-DSA-87 with a shared matrix (S) and with standard keys (F): hash calls and the blocks of the region, with the
    # bound of E.5 in the standard-parts design on the queries at level 0.
    for name, calls, region, longer in (("S4", 552, 637, 2), ("S16", 1848, 2545, 0), ("F4", 3292, 859, 0), ("F16", 12808, 3434, 1)):
        blocks = 65 + calls + region
        nb = lg(blocks)
        print(f"{name} {best(blocks, nb + longer, True, 121 - 2 * (2 * nb + 7), ((4,), (5,), (4, 3), (4, 4), (5, 3)))[1]}@73")
