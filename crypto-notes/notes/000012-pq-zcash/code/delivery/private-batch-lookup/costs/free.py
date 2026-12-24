"""Bytes read on freely chosen table shapes: the baseline wallet, and the wallet with tags beyond the fixed shapes.
A library for daily.py.  Both read Words by the sparse code."""

from shapes import *
from fixed import TIE, HEADER

GROUP = {1: 2, 3: 4, 10: 4, 100: 8}  # panels that share a hint, by load
again = lambda x: x['up'] + x['body']


def tree(w, notes, k):
    """A pass over an epoch tree of w words, with its key set and tie, at the best group size."""
    best_ = min(S(file(int(w), notes) if not P.update(k=j) else 0) + keys(j) for j in (k, 8, 16))
    P['k'] = k
    return best_ + TIE['tree']


def baseline(r, fill=False):
    """Per window: 120 tags and nullifiers looked up among five words a payment, four rows of Bodies, and a second pass over
    both.  One payment in five is a first payment, of 2,016 bytes, and the others have 416.  fill: junk fills the blocks.
    """
    k = P['k'] = GROUP[r]
    recorded, size = 4, 0.8 * 416 + 0.2 * 2016 + 40
    if fill:
        recorded += (2**21 / 75 / r - size) / 1830
        size = 2**21 / 75 / r
    P['U'] = 37 + (r * 512 > 3e4)
    w, B = words((recorded + 1) * r * 38400, 120), bodies(r, 512, size)
    # more reads of Words where a range spans two epochs (an input of the model)
    spans = 1 + 0.42 / 8
    window = S(w) * spans + S(B) + 2 * keys(k) + TIE['range'] + 512 * HEADER + sum(again(y) for y in B + w[1:])
    f = tree(recorded * r * 307200, 24, k)
    send = min(
        keys(i) + TIE['range'] + cost(w[1]['R'], w[1]['L'], 24, w[0]['clear'], k=i)['sum'] + 36 * 512
        for i in (2, 4, 8)
        if i <= k
    )
    return 2.25 * window + f / 3.556 + send + 128 * HEADER + f / 64


def filter_and_tags(N, q=4096, hits=12):
    """The filter and Tags, with the pass size and the filter's widths chosen together."""
    c = [[whole(N * 27)]]
    for g in SL:
        mean = max((m / 4 for m in range(1, 3600, 1 + g // 60) if hits + tail(m / 4, 32) <= g), default=0)
        if mean:
            X = ceil(log2(q * 2 * N / mean))
            c.append([whole(N * (64 + 1.6 - log2(N) + 2 * X - log2(q) + 0.1) / 8), ranked(N, 20, g, 0, 15)])
    return best(c)


def tagged(r):
    """The wallet with tags: 2.25 windows, a share of an epoch tree, and a send."""
    k = P['k'] = GROUP[r]
    P['U'] = 37 + (r > 20)
    T = r * 38400
    w, B = words(4 * T, 24), bodies(r, 512, 2312)
    bounds = B[0]['R'] * 0.57
    window = S(filter_and_tags(T)) + S(B) + bounds + again(B[0]) + 2 * keys(k) + 2 * TIE['range'] + 512 * HEADER
    f = tree(4 * r * 307200, 120, k)
    send = (
        keys(k)
        + TIE['range']
        + 4.5 * TIE['joined']
        + 5.625 * (w[1]['sum'] + w[0]['clear'])
        + keys(k) / 8
        + cost(B[0]['R'], B[0]['L'], 2, B[0]['clear'])['sum']
        + bounds
        + 334 * HEADER
        + f / 64
    )
    return 2.25 * window + f / 3.556 + send
