# sizes.py: bytes, hash calls and round errors of the approval proof, with and without each change.
# Letters are those of the page. All probabilities are exact fractions.
from collections import Counter
from fractions import Fraction as Fr
from math import comb, floor, log2

N, n, q = 1024, 2112, 2**128   # columns, S-boxes, size of the large field
VARIABLES = 1088               # symbols: two 32-byte keys and n S-box outputs
bits = lambda x: floor(10 * (log2(x.denominator) - log2(x.numerator))) / 10   # rounded down
calls = lambda size: -(-(size + 8) // 136)   # TurboSHAKE256, with 8 bytes of number, tag and padding


def times(a, b, l):
    """Join two forests. A table maps (opened columns, a count of nodes) to a number of sets."""
    out = Counter()
    for (i, j), x in a.items():
        for (u, v), y in b.items():
            if i + u <= l:
                out[i + u, j + v] += x * y
    return out


def copaths(subroots, l):
    """The number of l-sets of columns with a co-path of each length."""
    f, width = {(0, 1): 1, (1, 0): 1}, 1
    while width < N:
        f, width = times(f, f, l), 2 * width
        if width <= N // subroots:   # a subtree with no opened column costs one hash
            del f[0, 2]
            f[0, 1] = 1
    out = {j: x for (i, j), x in f.items() if i == l}
    assert sum(out.values()) == comb(N, l)
    return out


def enough(l):
    """The probability that 51 ten-bit numbers hold l distinct ones."""
    w = [Fr(1)] + [Fr(0)] * l
    for _ in range(51):
        w = [w[i] * (Fr(i, N) if i < l else 1) + (w[i - 1] * Fr(N - i + 1, N) if i else 0) for i in range(l + 1)]
    return w[l]


def strata(a, l):
    """The probability that columns in l distinct strata of 16 all lie in a balanced set of a columns."""
    low, more = divmod(a, 64)
    ways = sum(comb(more, i) * comb(64 - more, l - i) * (low + 1)**i * low**(l - i) for i in range(l + 1))
    return Fr(ways, comb(64, l) * 16**l)


def row(name, quarters, subroots, l, k0, eta, s, a, cap):
    d, A, b = k0 + l - 1, 2 * k0 + l, s.bit_length()
    if quarters:
        quotient, pads, sent, hashed = n // 4 + 8 * s - 1, 23 * 8 * s, 23 * s, (24 + 64) * s
        degree, e2, products = n + quotient + 6, Fr(2, q), 64 * s
    else:
        quotient, pads, sent, hashed = n + 8 * s, 34 * 8 * s, 33 * s, 36 * s + 2 * s - 1
        degree, e2, products = 2 * quotient + 6, Fr(2 * s - 2, q), 1
    cells = VARIABLES + pads + quotient
    rows = -(-cells // k0) + 16 + eta
    R = 2 * eta * (d + 1)
    columns = l * (32 + 2 * (rows - 8 - eta))   # the entries of M_0 and of the masks are not sent
    merkle = 64 * (cap or 4 * l + 64 - l)
    messages = R + 16 * sent + 16 * (A - 1)
    check = [l * (calls(32 + 2 * rows) + (N // subroots).bit_length() - 1), calls(112 + 64 * subroots),
             calls(32 + -(-R // 16) * 16 + 16 * hashed), calls(32 + 16 * A), 3]
    e1 = Fr((d + 2) * comb(N, d + 2), comb(a, d + 1) * 2**(16 * eta)) \
        + Fr(comb(N, d + 1), comb(a, d + 1)) * Fr(2**b * degree, q)**s
    print(name)
    if cap:
        t = copaths(subroots, l)
        ch = sum(x for j, x in t.items() if j <= cap)
        p = enough(l) * Fr(ch, comb(N, l))
        e3 = Fr(comb(a - 1, l), ch) + (1 - p)**255
        print("  co-path: least %d, most %d, mean %.1f; cap %d accepts %.3f of the blocks"
              % (min(t), max(t), sum(j * x for j, x in t.items()) / comb(N, l), cap, p))
    else:
        e3 = strata(a - 1, l)
    e3 += Fr(quarters, q)
    print("  cells %d = %d variables + %d pads + %d quotient; rows %d" % (cells, VARIABLES, pads, quotient, rows))
    print("  reply %d bytes = %d columns + %d Merkle hashes + %d messages + 212 digests and key"
          % (columns + merkle + messages + 212, columns, merkle, messages))
    print("  Check: %d calls = %d columns and paths + %d subroots + %d + %d messages + %d digests; products %d"
          % (sum(check), *check, products))
    print("  round errors in bits: %.1f, %.1f, %.1f" % (bits(e1), bits(e2), bits(e3)))
    return p if cap else 1


def timing(l, cap, p):
    """The entropy of what the device's time depends on: the number of 16-column subtrees that the capped draw
    touches, with 32 subroots, and the number of blocks read, each accepted with probability p.

    The device recomputes exactly these subtrees. The co-path has 32 - l hashes plus one for each open inner node.
    """
    f = {(0, 0): 1, (1, 0): 1}
    for _ in range(4):
        f = {(i, j + (i > 0)): x for (i, j), x in times(f, f, l).items()}
    del f[0, 0]
    g, count = {(0, 0): 1}, {}
    for m in range(1, l + 1):   # m subtrees are touched, under t subroots
        g = times(g, f, l)
        count[m] = sum(comb(32, t) * comb(t, m - t) * 2**(2 * t - m) * x
                       for t in range((m + 1) // 2, m + 1)
                       for (i, j), x in g.items() if i == l and 32 - l + j + t <= cap)
    ch = sum(count.values())
    assert ch == sum(x for j, x in copaths(32, l).items() if j <= cap)
    print("subtrees of 16 columns touched by the 22 kB proof: mean %.1f, entropy %.1f bits"
          % (sum(m * x for m, x in count.items()) / ch, -sum(x / ch * log2(x / ch) for x in count.values() if x)))
    p = float(p)   # the number of blocks is geometric, and independent of the set accepted
    print("blocks read by its draw: mean %.2f, entropy %.1f bits" % (1 / p, -log2(p) - (1 - p) / p * log2(1 - p)))


row("30 kB proof", 0, 64, 37, 32, 26, 4, 101, None)
row("capped draw alone", 0, 32, 35, 32, 26, 4, 99, 142)
row("quarters alone", 1, 64, 37, 32, 26, 4, 101, None)
row("both, with 64 subroots", 1, 64, 29, 16, 23, 3, 64, 142)
timing(29, 129, row("both: the 22 kB proof", 1, 32, 29, 16, 23, 3, 64, 129))
