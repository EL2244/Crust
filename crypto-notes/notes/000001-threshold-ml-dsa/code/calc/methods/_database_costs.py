"""Parameters, chances, gates and depth of the circuit in proofs/quantum-database.md. All logarithms are to base 2."""
from math import ceil, lgamma, log, log2

up = lambda x: ceil(log2(x))
per_slot = lambda b, W: 17 * W + 114 * b + 160
per_place = lambda b, w: 15 * (b + w) + 20
extract_depth = lambda B, b, W: 102 * B + 32 * W + 106 * b + 100
LAM, B, FP, H = 2**12, 5620, 384, 200
K = B - LAM + 1
ROWS = {24: (9, 19), 30: (15, 13), 32: (17, 12), 48: (33, 8), 54: (39, 7), 56: (41, 7), 86: (71, 4)}  # log of the cap on layers: j, places
MORE = (15, 15)  # a second choice at the cap 2^30, with more places and a smaller error
lf = lambda x: lgamma(x + 1) / log(2)
add = lambda *x: max(x) + log2(sum(2.0**(y - max(x)) for y in x))
overflow = (B - LAM) * log2(LAM) + lf(LAM) - lf(B)
p_b = add(overflow, log2(LAM**2 / 2 + LAM) - FP, 2 * 191 - 1025) + 2**-50


def costs(cap, w, v, m, row=None):
    """Gates and depth for a table of 2^m entries, with one more bit in each entry for the flag."""
    j, bq = row or ROWS[cap]
    W, nb = 2 + FP + w + v, max(m - 12, 0)
    Y = max(ceil(nb - j), up(bq))
    passes = 4 * (102 * H + 19 * (H + FP + w + 1)) + 4 * (102 * H + 19 * (H + v + 2))
    near = 2 * (34 * H + 60 + 17 * (FP + w + 1)) + 2 * (34 * H + 60 + 19 * (v + 2)) + 8 * H
    c = bq * (2 * (B * per_slot(FP, W) + per_place(FP, w)) + (Y / 2 + 1) * passes + near) / LAM
    hs = 1 + 192 + FP
    phi, turn = 2 * (1024 * w + 17 * 2**20 * K) + 2 * 192 * 448 * 40, 46 * v + 60
    slot = (phi + Y * (Y + 3) / 2 * (102 * hs + 19 * (hs + w + v)) + Y / 2 * passes + near + 4 * (H + FP + w)
            + 70 * (hs + 193) + 4 * 400 + 4 * 34 * (v + 2) + 2 * turn + v)
    call = 2 * (B * per_slot(FP, W) + per_place(FP, w)) + turn + v + 1024 * w + 2**21 * K + 2**18 + 1100 * (w + v)
    step = 62 * 10 + 41 + 2 * 26 + 17  # a comparator on records of under 2^26 bits
    deep = (2 * (w + 1024 + up(K) * 36 * 1024 + 2048) + 2 * 192 * 896 * 17 + (Y * (Y + 1) + 8 * (ceil(nb) + up(bq) + 2) + 12) * step
            + 8 * Y * 400 + 2 * bq * extract_depth(B, FP, W) + 2 * turn)
    return dict(c=log2(c), slot=log2(slot), call=log2(call), deep=log2(deep), calldeep=log2(2 * extract_depth(B, FP, W) + turn),
                d0=12 + j + log2((bq + 1) / bq), end=log2(B / LAM * W))


def rate(cap, w, v, row=None):
    """The largest value, over all Q up to 2^190, of the gates that grow with Q over Q times the cap on layers."""
    best = -1
    for q in range(191):
        k = costs(cap, w, v, add(q, 0), row)
        best = max(best, add(k["c"] + add(q, 0, 12) + min(q, add(cap, k["d0"])), k["slot"] + q) - q - cap)
    return best


def error(cap, row=None):
    """The largest value of (the term for sub-layers)^2 / M, for M = 2^q."""
    j, bq = row or ROWS[cap]
    worst = -1e9
    for q in range(191):
        nb = add(max(q - 12, -12), 1)
        k0 = max(log2(bq), nb - j)
        places = nb - j * (bq + 1) - lf(bq + 1) + log2(1.01)
        worst = max(worst, 2 + 2 * min(q, add(cap, 12 + j + log2((bq + 1) / bq))) + add(k0 - 360, places) - q)
    return worst
