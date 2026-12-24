"""Shapes of the wallet proof: the least seeds and grinding that reach a round error, and the bytes that follow (Theorems B2 and B4)."""
from math import comb, lgamma, log, log2

MORE = 26                         # second calls of rounds whose message exceeds 128 bytes, and the wait after g; it matches the programs of proofs.out


def layout(blocks, cb, t, dd, cf, rho, words=34):
    ni = (blocks - 1).bit_length()
    cells = (22 + words // 2 << cb) + 3
    col, key = 2 * cells + 10, (2 * cells + 11) // 4 * 4
    pads = 2 + 4 * (8 * (ni // 2) + 2 * (ni % 2) + 55) + 4 * 13 + 2 * ((1 << cb) - 1)
    zn = 48 if t > 30 else 32
    k = (max(zn + (blocks + (1 << cb) - 1 >> cb), zn + 1 + pads) + 15) // 16 * 16
    rounds = 1 + (ni + 6) // 8 + 1 + 4 * ((ni + 1) // 2 + 7) + 4 + 1 + 4 + cb + 1 + 2 + 1 + 1 + 5
    size = 8 * key + 32 + 8 * (k + rho - 1) + 16 * (pads - 4 + 65 + k // 16) + 2 * (k + 127) + 4 * rounds + t * (8 * col + 48 * dd + 32 * cf)
    up = lambda x, y: -(-x // y)
    calls = (up(4 + key + 4 * (t << cf), 16) + up(2 * rho, 20) + rounds + up(k + rho - 1, 16) + up(k // 8, 16) + up(up(k + 127, 4), 16) + MORE
             + t * (1 + (col - 5) // 16 + dd // 2))
    return k, 8 * (cells - 3) + 20, size, calls


def lc(n, k):                     # log2 of a binomial, in floating point, for the search
    return (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(2)


def errors(k, w, n, t, rho, A, g, lc=lambda n, k: log2(comb(n, k))):
    d = rho - 1
    if A < k + 3 * d + 1 or A > n: return 0, 0
    seeds = rho * (64 - log2(w)) + lc(A - rho, k + d) - lc(n, k + 2 * d + 1)
    return seeds, g - log2(((max(A, k + 127 + d) - 1) / n)**t + t / 2**128)


def best(blocks, cb, t, dd, cf, g, bits):
    n = t << dd + cf
    k, w, *_ = layout(blocks, cb, t, dd, cf, 1)
    A = int(n * 2**((g - bits) / t)) + 1
    while A > k + 127 and errors(k, w, n, t, 1, A, g, lc)[1] < bits: A -= 1
    for rho in range(1, 257):
        if min(errors(k, w, n, t, rho, A, g, lc)) >= bits: return rho, A, k, w, errors(k, w, n, t, rho, A, g), *layout(blocks, cb, t, dd, cf, rho)[2:]


if __name__ == "__main__":
    k, w, size, calls = layout(1536, 0, 26, 10, 1, 193)
    print("the page's shape: k %d, w %d, %d bytes, %d calls, seeds %.2f bits, points %.2f bits" % (k, w, size, calls, *errors(k, w, 26 << 11, 26, 193, 2347, 15)))
    for name, blocks, cb, bits, tries in (("four checks", 1536, 0, 132, [(26, 10, 1, 15), (25, 10, 1, 19), (31, 10, 0, 15), (31, 10, 0, 12)]),
                                          ("four checks, 2^-136", 1536, 0, 136, [(26, 10, 1, 19), (27, 10, 1, 15), (27, 10, 1, 17)]),
                                          ("split, value", 192, 0, 132, [(20, 10, 1, 15)]), ("split, authority", 1424, 0, 132, [(26, 10, 1, 15)]),
                                          ("sixteen checks", 5760, 2, 132, [(25, 10, 1, 15), (26, 10, 1, 15), (26, 10, 1, 13)])):
        for t, dd, cf, g in tries:
            b = best(blocks, cb, t, dd, cf, g, bits)
            print(f"{name}: {t} columns of {t << dd + cf}, {g} bits: " + ("none" if not b else "rho %d, A %d, k %d, w %d, seeds %.2f, points %.2f, %d bytes, %d calls" % (*b[:4], *b[4], *b[5:])))
