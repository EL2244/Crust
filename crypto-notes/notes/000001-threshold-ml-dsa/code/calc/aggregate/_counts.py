"""Counts of words shared by the scripts on the aggregate's variants. They follow the steps of the two base specifications."""
from math import ceil


def clog(x):
    return (x - 1).bit_length()


def width(grind):
    return grind % 64 + (5 if grind < 64 else 6)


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


def dense(h, row, pos):
    total = 0
    if h % 2:
        total, pos = 2 * (row + pos) + 2, pos + 1
    for _ in range(h // 2):
        total, pos = total + 4 * (row + pos) + 4, pos + 2
    return total


def bottom(w, nr):
    return 2 * (w + 8) + 2 + 4 * (nr + w + 4) + 2 + 4
