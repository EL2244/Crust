#!/usr/bin/env python3
"""Round errors, sizes and extractor costs of flat Moraine whose coins come from GF(2^128).

Run from code/calc: python3 aggregate/flat-small.py
Errors are exact fractions, printed as bits rounded down. Sizes are means over the query positions. As a control, the
same count returns the sizes of the outer proof's systems, and each weakened parameter must miss the target.
"""
from fractions import Fraction as Fr
from math import ceil, comb, expm1, floor, isqrt, log1p, log2

Q, TARGET = 2**128, Fr(1, 2**142)
EIGHTHS = [256, 234, 215, 197, 181, 165, 152, 139]
EF = Fr(-(-2**46 // 8380417), 2**46) ** 6
EP = Fr(-(-2**64 // (2**41 - 1318911)), 2**64) ** 4

# log2 of the slots, profile: levels (folds, rate, grinding value, queries)
LEVELS = {
    (6, "fast"): [(6, 7, 20, 35), (4, 11, 85, 22)],
    (6, "small"): [(6, 10, 470, 24), (4, 12, 86, 20)],
    (8, "fast"): [(6, 7, 148, 35), (4, 10, 145, 25), (3, 12, 272, 21)],
    (8, "small"): [(6, 8, 470, 30), (4, 12, 86, 20), (4, 15, 214, 16)],
    (10, "fast"): [(6, 7, 88, 34), (5, 11, 85, 22), (4, 15, 150, 16)],
    (10, "small"): [(6, 8, 279, 30), (4, 12, 86, 20), (5, 16, 150, 15)],
}
SIGNERS = {6: (43, 64), 8: (171, 256), 10: (683, 1024)}


def bits(x):
    shift = x.denominator.bit_length() - x.numerator.bit_length()
    hundredths = floor(100 * (shift - log2(x * 2**shift)) + 1e-9)
    return (hundredths - (hundredths % 100 == 0 and x * 2 ** (hundredths // 100) > 1)) / 100


def passes(g):
    return Fr(EIGHTHS[g // 64], 2 ** (g % 64 + 8))


def width(g):
    return g % 64 + (5 if g < 64 else 6)


def row_bits(n, profile, digest):
    return n // 2 + 2 - (n == 10 and profile == "small" and not digest)


def front(n, r, digest):
    """The words before the opening by part, and each round as (name, error, grinding value)."""
    w, ep = n - r + 10, EP if digest else 0
    words = {"counter": 1, "ring rounds": 6 * (n + 8) + (8 * (n + 12) if digest else 0), "link rows": (10 if digest else 6) * 2**r}
    rounds = [("point on slots", n * EF, 8), ("point on coefficients", 8 * EF + 4095 * ep, 8)] + [("ring round", 2 * EF + 2 * ep, 6)] * (n + 8)
    rounds += [("round over the digest's field alone", 2 * ep, 0)] * (4 if digest else 0)
    rounds += [("bases, row point and map", Fr(2**64 + 10, 2**256) + Fr(r + 1, Q), 18)]
    k, tree = r, 0
    while k < r + w + 4:
        arity = 2 if (r + w + 4 - k) % 2 else 4
        tree += 2 * arity * k + 4 * arity
        rounds += [("round of a layer", Fr(arity, Q), 16)] * k + [("end of a layer, with the next map", Fr(arity // 2 + 1, Q), 16)]
        k += arity // 2
    words["product tree"] = tree
    words["bottom"] = 4 * (w + 8) + 6 + 8 * k + 4 + 8
    rounds += [("round of the bottom", Fr(2, Q), 16)] * (w + 8 + 2 * k + 1) + [("end of the bottom, with the next map", Fr(3, Q), 16)]
    words["table of bases"] = 8 * (w + 4) + 16 + (4 * (w + 6) if digest else 0)
    rounds += [("round of the table", Fr(4, Q), 16)] * (w + 4) + [("end of the table", Fr(3, Q), 16)]
    rounds += [("round of the table", Fr(2, Q), 16)] * (w + 6 if digest else 0)
    words["Boolean half"] = 2 * (63 + 4 * n + 3 + 16 + 15 + 4 + 39 + 42)
    rounds += [("point of mu", Fr(n + 4, Q), 18), ("zerocheck point", Fr(n + 7, Q), 19), ("skip point", Fr(127, Q), 21)]
    rounds += [("round of the Boolean half", Fr(4, Q), 16)] * (n + 54)
    words["slices"] = 128
    return words, rounds + [("ring switch", Fr(6, Q), 17)]


def points(M, D, L, columns):
    a, rho = 3 * Q // 2, Fr(D + columns, Q)
    return Fr((Q * Q * L) ** 3) * rho**5 / (a * (a - 1) * (a - Q)) + comb(L, 2) * 10 * rho**3


def level(n, k, rate, g, t):
    """The rounds of a level with n variables left, at the largest agreement A whose queries meet the target."""
    M, D = 2 ** (n + rate), 2**n - 1 + k
    query = lambda A: (Fr(A + k - 2, M) ** t + Fr(1, Q)) * passes(g)
    lo, hi = isqrt(M * D) + 1, M - k
    while lo < hi:
        mid = (lo + hi + 1) // 2
        lo, hi = (mid, hi) if query(mid) <= TARGET else (lo, mid - 1)
    A = lo
    if (A - 1) ** 2 <= M * D:
        return None
    L = M * (A - 1 - D) // ((A - 1) ** 2 - M * D)
    rounds = [("first points", points(M, D, L, 2 ** (k - 1)), 0), ("queries", query(A) / passes(g), g)]
    rounds += [("fold", Fr(7 * Q // 2 + L, Q * Q) + (points(M, D, L, 2 ** (c - 1)) if c else 0), 16) for c in range(k)]
    return A, L, rounds + [("merge", Fr(1, Q), 14)] * (k - 1)


def decoder(n, k, rate, A):
    """log2 of the gates of list decoding at agreement A - 1, for 64 columns, at 2^15 gates a product."""
    M, D = 2 ** (n + rate), 2**n - 1 + k
    m = ceil(1 / (2 * ((A - 1) / (M * D) ** 0.5 - 1)))
    b = (m + 0.5) * (M / D) ** 0.5
    monomials, conditions = D * b * (b + 1) / 2, M * m * (m + 1) / 2
    return log2(64 * (4 * (b + 1) * monomials * conditions + (D + 1) * b * (b + 1) ** 2 * (D * b + 4097))) + 15


def distinct(depth, height, t):
    m = 2.0 ** (depth - height)
    return -m * expm1(log1p(-1 / m) * t) if m > 1 else 1.0


def opening(mu, columns, levels):
    """Mean words, and the rounds (None if a level has no agreement)."""
    words, rounds, n = 4 + 20, [], mu
    for i, (k, rate, g, t) in enumerate(levels):
        n, last = n - k, i + 1 == len(levels)
        row, depth = columns if i == 0 else 2 ** (k + 1), n + rate
        words += 10 * k + 20 * (k - 1) + (0 if last else 24) + distinct(depth, 0, t) * (row - 2 * last)
        words += 4 * sum(2 * distinct(depth, h + 1, t) - distinct(depth, h, t) for h in range(depth))
        found = level(n, k, rate, g, t)
        rounds = None if found is None or rounds is None else rounds + found[2]
    return words + 2 * 2**n + 4 * n, None if rounds is None else rounds + [("last round", Fr(2, Q), 15)] * n


def whole(n, profile, digest, s, levels=None):
    slots = s + (10 if digest else 0)
    words, rounds = front(n, row_bits(n, profile, digest), digest)
    more, later = opening(n + 13, ceil(slots / 2 ** (n - 6)), levels or LEVELS[n, profile])
    if later is None:
        return None
    rounds += later
    nonces = sum(width(g) for _, _, g in rounds if g)
    lines = [(name, e * (passes(g) if g else 1)) for name, e, g in rounds]
    size = 8 * (sum(words.values()) + more + ceil(nonces / 64)) + 2**n // 8 + (15360 if digest else 0)
    return dict(bytes=round(size), front=words, nonce_bits=nonces, lines=lines)


def main():
    least = {}
    for (n, profile), levels in LEVELS.items():
        for digest in (False, True):
            x = whole(n, profile, digest, SIGNERS[n][0])
            worst = max(e for _, e in x["lines"])
            assert worst <= TARGET
            for name, e in x["lines"]:
                least[name] = max(least.get(name, 0), e)
            print(f"{SIGNERS[n][0]} of {SIGNERS[n][1]}, {profile}, digest {digest}: {x['bytes']} bytes, {len(x['lines'])} rounds,",
                  f"{x['nonce_bits']} nonce bits, least line {bits(worst):.2f}, sum {float(sum(e for _, e in x['lines']) / TARGET):.0f} kappa")
        size = n + 13
        for i, lv in enumerate(levels):
            size -= lv[0]
            A, L, rounds = level(size, *lv)
            extra = f", decoder 2^{decoder(size, lv[0], lv[1], A):.2f}" if i == 0 else ""
            print(f"   level {lv}: {size} variables, A {A}, L {L}, first points {bits(rounds[0][1]):.2f}{extra}")
            # Control: one query fewer misses the target, or at the first level passes the decoder's budget of 2^95 gates.
            fewer = levels[:i] + [lv[:3] + (lv[3] - 1,)] + levels[i + 1:]
            x = whole(n, profile, False, SIGNERS[n][0], fewer)
            weak = x is None or max(e for _, e in x["lines"]) > TARGET
            assert weak or i == 0 and decoder(size, lv[0], lv[1], level(size, *fewer[0])[0]) > 95
    counts = []
    for (n, profile), levels in LEVELS.items():
        depths = [n + 13 - sum(x[0] for x in levels[: i + 1]) + lv[1] for i, lv in enumerate(levels)]
        rounds = len(whole(n, profile, True, SIGNERS[n][0])["lines"])
        counts.append((rounds, sum(2 ** (d + 1) - 1 for d in depths), rounds + 1 + sum(lv[3] * (d + 1) for lv, d in zip(levels, depths))))
    print("most rounds, tree positions and calls of a check:", *map(max, zip(*counts)))
    print("least line of each kind:")
    for name, e in least.items():
        print(f"   {name}: {bits(e):.2f}")
    print("front at 683 of 1,024, fast, no digest, in words:", whole(10, "fast", False, 683)["front"])
    print("1,024 of 1,024, no digest:", whole(10, "fast", False, 1024)["bytes"], whole(10, "small", False, 1024)["bytes"])
    # Control: the openings of two outer systems, whose whole proofs were measured at 60.6 and 77.9 kB.
    for name, mu, columns, levels, rest in (("24", 20, 48, [(6, 11, 411, 21), (5, 15, 86, 16)], 10328), ("52", 22, 58, [(6, 9, 218, 26), (4, 13, 89, 18), (4, 16, 150, 15)], 12912)):
        print(f"outer system {name}: {round(8 * opening(mu, columns, levels)[0]) + rest} bytes")


main()
