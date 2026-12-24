#!/usr/bin/env python3
"""Numbers that the aggregate's specifications print, recomputed from their formulas.

Run: python3 code/calc/aggregate/spec-numbers.py
Each count of words follows the verifier's steps in the specification, and is compared with the length that the
specification's tables give. A control changes one parameter and must break the comparison.
"""
from fractions import Fraction
from math import comb, log2, ceil, lgamma, log, exp


def bits(x):
    """log2 of a positive fraction."""
    return log2(x.numerator) - log2(x.denominator)


def sample_in_ball_overrun(stream_bytes):
    """The chance that SampleInBall (tau = 49) needs more than stream_bytes bytes, 8 of them for signs."""
    state = {0: Fraction(1)}  # accepted draws so far
    for _ in range(stream_bytes - 8):
        nxt = {}
        for got, p in state.items():
            if got == 49:
                continue
            accept = Fraction(256 - 49 + got + 1, 256)
            nxt[got + 1] = nxt.get(got + 1, 0) + p * accept
            nxt[got] = nxt.get(got, 0) + p * (1 - accept)
        state = nxt
    return sum(p for got, p in state.items() if got < 49)


def short_matrix():
    """log2 of the chance that fewer than 9,216 of 9,656 draws modulo 2^46 fall below P."""
    n, need, keep = 9656, 9216, 8380417 * 8257537 / 2**46
    term = lambda k: lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1) + k * log(keep) + (n - k) * log(1 - keep)
    top = term(need - 1)
    return (top + log(sum(exp(term(k) - top) for k in range(need - 600, need)))) / log(2)


def clog(x):
    return (x - 1).bit_length()


def width(grind):
    return grind % 64 + (5 if grind < 64 else 6)


def pow_width(deg):
    return width(clog(deg) + 14)


F = [(6, 8, 87, 30), (4, 10, 86, 24)]
# system byte: mu, nb, na, m, cut, gm, levels (k, rate, gq, t), words of the accumulator, most words with it
OUTER = {
    16: (20, 136, 1, 19, 360448, 401, [(6, 11, 411, 21), (5, 15, 86, 16)], 172, 7551),
    18: (20, 136, 1, 19, 360448, 401, [(6, 8, 342, 30), (5, 13, 402, 19)], 172, 8503),
    24: (20, 157, 1, 19, 262144, 401, [(6, 11, 411, 21), (5, 15, 86, 16)], 172, 7677),
    26: (20, 157, 1, 19, 262144, 401, [(6, 8, 342, 30), (5, 13, 402, 19)], 172, 8683),
    48: (20, 187, 1, 19, 98304, 465, [(6, 11, 214, 22), (5, 16, 86, 15)], 180, 7951),
    50: (20, 187, 1, 19, 98304, 465, [(6, 9, 213, 27), (5, 14, 87, 17)], 180, 8549),
    20: (22, 540, 2, 21, 1441792, 465, [(6, 9, 218, 26), (4, 13, 89, 18), (4, 15, 150, 16)], 172, 9290),
    22: (22, 540, 2, 21, 1441792, 465, F + [(4, 14, 151, 17)], 172, 10032),
    28: (22, 624, 2, 21, 1048576, 465, [(6, 9, 218, 26), (4, 12, 86, 20), (4, 16, 150, 15)], 172, 9540),
    30: (22, 624, 2, 21, 1048576, 465, F + [(4, 13, 402, 19)], 172, 10324),
    52: (22, 744, 2, 21, 393216, 18, [(6, 9, 218, 26), (4, 13, 89, 18), (4, 16, 150, 15)], 180, 9672),
    54: (22, 744, 2, 21, 393216, 18, F + [(4, 14, 151, 17)], 180, 10520),
}


def outer(mu, nb, na, m, cut, gm, levels, acc):
    """The nonces' grinding values, their bits and the most words of an aggregate, by part."""
    lf = clog(nb + na)
    fv = 7 + lf
    degrees = [13 + fv] + [2] * 12 + [3] * (4 + lf) + [5] + ([3] * 9 + [2] * fv + [5]) * 5 + [2] * (6 + lf)
    degrees += [m + 7] + [3] * (m - 5) + [4] * 5
    grinds = [gm]
    part = dict(paths=4, rows=0, table=0, samples=20, folds=0)
    part["keccak"] = 2 * (2 * 12 + 3 * (4 + lf) + 5 + 5 * (27 + 2 * fv + 5) + 2 * (6 + lf) + 64)
    part["row rounds"] = 2 * (2 * (m - 5) + 15) + 12
    n = mu
    for i, (k, rate, gq, t) in enumerate(levels):
        last, n = i + 1 == len(levels), n - k
        degrees += [4] * k + [1] * (k - 1)
        grinds.append(gq)
        part["folds"] += 8 * k + 2 * k
        part["samples"] += 20 * (k - 1) + (0 if last else 20)
        row = ((2**mu - cut) >> n) if i == 0 else 2 ** (k + 1)
        part["rows"] += t * (row - (2 if last else 0))
        # Most siblings: the paths stay apart as long as the tree is wide enough.
        part["paths"] += 4 * (t * (n + rate - clog(t)) + 2 ** clog(t) - t) + (0 if last else 4)
    part["table"] = 2 * 2**n
    part["folds"] += 4 * n
    degrees += [2] * n
    grinds += [clog(d) + 14 for d in degrees]
    nonce_bits = sum(width(g) for g in grinds)
    part["nonces and counter"] = ceil(nonce_bits / 64) + 1
    part["accumulator"] = acc
    return grinds, nonce_bits, part


def no_nonce(grinds):
    """log2 of the chance that some nonce has no solution among the values of its width."""
    thr = (256, 234, 215, 197, 181, 165, 152, 139)
    return log2(sum(exp(-(2 ** width(g)) * thr[g // 64] / 256 / 2 ** (g % 64)) for g in grinds))


# nu: t, cap, lr, le, lc, lm, len(MC), lv, columns of O2, row bits of groups 0 and 1, levels, words
INNER = {
    8: (25, 4, 12, 12, 13, 9, 10, 14, 28, 15, 12, [(3, 6, 72), (4, 8, 52)], 76670),
    10: (34, 5, 13, 13, 14, 9, 12, 15, 56, 17, 13, [(4, 6, 72), (4, 8, 52)], 91975),
    12: (50, 5, 15, 15, 15, 10, 13, 17, 56, 19, 15, [(4, 7, 64), (5, 9, 48)], 114597),
}


def dense(h, row, pos):
    total = 0
    if h % 2:
        total, pos = 2 * (row + pos) + 2, pos + 1
    for _ in range(h // 2):
        total, pos = total + 4 * (row + pos) + 4, pos + 2
    return total


def bottom(w, nr):
    return 2 * (w + 8) + 2 + 4 * (nr + w + 4) + 2 + 4


def inner(nu, t, cap, lr, le, lc, lm, mc, lv, c2, g0, g1, levels):
    """The words of an inner proof, by part."""
    np, top, cells = 14 + 2 * (2 ** (nu // 2) - 1), 22 - cap, lc + 1
    cap_bits = lambda q: q.bit_length()
    part = {"start": 4 + 128 * 7 + 4}
    part["ring check"] = 1 + 2560 + 1 + 26 * nu + 146 + 900 + 1 + 21 * (6 + nu) + 20
    part["key table openings"] = t * (218 + np + 21 * (top // 2) + 7 * (top % 2))
    rows = 4 * (lr + 1) + 5 + 1 + dense(5, mc + 1, 0) + 2 * cells + 2
    rows += 2 * cells + 2 + sum(4 * (k + cells) + 4 for k in (1, 3, 5, 7))
    rows += 2 * (4 + cells) + 46 + 2 * (cells + 4) + 1 + 2 * (le + 7) + 65
    rows += 2 * (lv + 1) + 2 + dense(7, lm, lv - lm + 1) + bottom(lv - lm + 4, lm) + 3 + 2 * nu + 2
    part["arithmetic table"] = 901 + 4 * rows
    part["link"] = 4 * (dense(5, 6, 7) + 25 + 56 + dense(nu, 10, 6) + bottom(nu + 2, 10) + 2 + 4 * (nu + 2) + 6)
    part["Boolean half"] = 4 * (63 + 4 * nu + 4 + 16 + 15 + 4 + 39 + 42)
    (f0, r0, q0), (f1, r1, q1) = levels
    words = 4 * (64 + 12 + 2 * (g1 + 13) + 64 + 14)
    words += 7 * 2 ** cap_bits(q0) + 5 + 104 * (63 + 7 * (g0 + 4 - 7)) + 8 * f0
    size = g0 - f0
    words += 7 * 2 ** cap_bits(q1) + 5 + q0 * (4 * 2**f0 + 7 * (size + r0 - cap_bits(q0)))
    words += 72 * (c2 + 39 + 14 * (g1 + 6 - 7)) + 8 * f1
    size += 1 - f1
    words += 4 * 2**size + 1 + q1 * (4 * 2**f1 + 7 * (size + r1 - cap_bits(q1))) + 8 * size
    part["opening"] = words
    return part


def main():
    for cut in (264, 136):
        print(f"SampleInBall reads more than {cut} bytes: 2^{bits(sample_in_ball_overrun(cut)):.2f}")
    print(f"a matrix is short: 2^{short_matrix():.1f}")
    for byte, (*p, most) in sorted(OUTER.items()):
        grinds, nb, part = outer(*p)
        assert sum(part.values()) == most, (byte, sum(part.values()), most)
        print(f"system {byte}: {len(grinds)} nonces, NB {nb}, most words {most}, no nonce 2^{no_nonce(grinds):.2f}")
    print("system 24 by part:", outer(*OUTER[24][:-1])[2])
    for nu, (*p, words) in INNER.items():
        part = inner(nu, *p)
        assert sum(part.values()) == words, (nu, sum(part.values()), words)
        height = 2 if nu == 12 else 0
        size = 1 + 2**nu // 8 + 8 * (1 + 7 * 2 ** p[1] + 7 * height + 10272 + words)
        print(f"inner proof at nu = {nu}: {words} words, {size} bytes, by part {part}")
    # Controls: one query more, or one row bit more, must change the counts.
    *p, most = OUTER[24]
    p[6] = [(6, 11, 411, 22), (5, 15, 86, 16)]
    assert sum(outer(*p)[2].values()) != most
    *p, words = INNER[10]
    p[2] += 1
    assert sum(inner(10, *p).values()) != words
    print("controls: both changed counts differ")


main()
