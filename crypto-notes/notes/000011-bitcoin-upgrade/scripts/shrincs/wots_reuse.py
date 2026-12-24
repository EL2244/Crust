#!/usr/bin/env python3
"""Work to forge after a stateful one-time key has signed several messages (Appendix I).

Such a key (WOTS+C) signs l base-w digits that sum to S. Its signatures reveal each chain from the
lowest digit signed upwards, so a forger can sign any digits that sum to S and are nowhere below
that minimum. For each sampled set of honest signatures we count these exactly, and the expected
work is 2^128 / count hashes. The quantiles are over the samples.

SHRINCS has l = 32, w = 16 and S = 240.

    python3 wots_reuse.py
"""

import numpy as np

rng = np.random.default_rng(1)


def sample(count, l, w, S):
    """Uniform digit vectors with sum S, and log2 of the signer's expected trials."""
    ways = [np.ones(1)]
    for _ in range(l):
        ways.append(np.convolve(ways[-1], np.ones(w)))
    out, left = np.zeros((count, l), int), np.full(count, S)
    for i in range(l):
        table = np.concatenate([np.zeros(w), ways[l - 1 - i], np.zeros(l * w)])
        cdf = table[w + left[:, None] - np.arange(w)].cumsum(1)
        out[:, i] = (cdf <= rng.random((count, 1)) * cdf[:, -1:]).sum(1)
        left -= out[:, i]
    assert not left.any()
    return out, 128 - np.log2(ways[l][S])


def work(lowest, w, S):
    """log2 of the expected trials to find digits that sum to S and are all at least 'lowest'."""
    slack, poly = S - lowest.sum(), np.ones(1)
    for m in lowest:
        poly = np.convolve(poly, np.ones(w - m))[: slack + 1]
    return 128 - np.log2(poly[slack])


def quantiles(uses, l, S, trials=100000):
    digits, _ = sample(trials * uses, l, 16, S)
    return np.percentile([work(m, 16, S) for m in digits.reshape(trials, uses, l).min(1)], [1, 50, 99])


assert (quantiles(1, 32, 240, 100) == 128).all()
print("log2 hash trials to forge: median (1st to 99th percentile)")
for uses in (2, 3, 4):
    print("  {0} messages: {2:.2f} ({1:.1f} to {3:.1f})".format(uses, *quantiles(uses, 32, 240)))
