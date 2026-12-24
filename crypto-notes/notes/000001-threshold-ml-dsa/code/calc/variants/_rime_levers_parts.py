"""Rules for more widths than two: scores, nested sets and candidates for the high bits."""
from math import sqrt

import numpy as np
from scipy.special import ndtr

from _rime_capped_parts import CELL, ML, Q, S0, Public, level

G = 4096; D = (np.arange(G) + 0.5) / G * CELL - CELL / 2; F = np.fft.rfftfreq(G, 1 / G)
hint = lambda s: ndtr((D - CELL / 2) / np.hypot(s, S0)) + ndtr((-D - CELL / 2) / np.hypot(s, S0))
blur = lambda v, s: np.fft.irfft(np.fft.rfft(v) * np.exp(-2 * (np.pi * F * s / CELL) ** 2), G)
at = lambda v, share: v[int(G - 1 - min(share, 0.499) * G)]
edge = lambda u: CELL / 2 - abs((u + CELL / 2) % CELL - CELL / 2)      # distance of a centred position from the nearer edge


def score(widths, counts, n, staged, k=0.4):
    """Expected hints of an index modulo n, with a price for each refinement. staged: each set is read from the last opening; else all from the first."""
    sa = widths[0]
    if staged:
        v = hint(widths[-1])
        for z in range(len(widths) - 2, -1, -1):
            stay, go = hint(widths[z]), blur(v, sqrt(widths[z]**2 - widths[z + 1]**2)); v = np.minimum(stay, go + at(stay - go, k * counts[z] / 1536 * (1 if z == 0 else 1.2)))
    else:
        opts = [hint(sa)] + [blur(hint(s), sqrt(sa * sa - s * s)) for s in widths[1:]]; price, v = 0.0, opts[0]
        for z in range(1, len(opts)): price += at(opts[z - 1] - opts[z], k * counts[z - 1] / 1536); v = np.minimum(v, opts[z] + price)
    x = (np.arange(64 * n) + 0.5) / (64 * n) * CELL - CELL / 2; t = np.roll(np.interp(x, D, v), 32 - 32 * n).reshape(n, 64).mean(1)
    return np.rint(255 * (t - t.min()) / (t.max() - t.min())).astype(np.int64)


class Levels(Public):
    """Public with a score for several widths, a fixed vector in each offset, and nested sets."""

    def __init__(self, ahat, widths, counts, n, outer, staged, fixed=None, k=0.4):
        super().__init__(ahat, widths[0], widths[1], counts[0], n, outer)
        self.counts, self.fixed = counts, np.zeros(1536, np.int64) if fixed is None else fixed
        if fixed is not None: self.table = np.stack([(((self.a_of(e)) + self.step // 2) // self.step % n).astype(np.uint8) for e in range(len(self.table))])
        s = score(widths, counts, n, staged, k); self.score, self.s0 = np.tile(s, 2).astype(np.int32), level(s, 4 / len(self.table)); self.cut = int(512 * s.mean() - 0.5 * sqrt(512) * s.std())

    def a_of(self, e): return (Public.offset(self, e)[1] + self.fixed) % Q
    def offset(self, e): return Public.offset(self, e)[0], self.a_of(e)

    def nested(self, low, e, ties):
        """The sets of graded widths, all read from the first opening: None, or a list of nested sets."""
        x = low + self.table[e]
        if self.score[x].sum() > self.s0: return None
        order = np.argsort((self.far[x % self.n] * 2**32 + ties).reshape(6, 256), axis=1) + 256 * np.arange(6)[:, None]
        return [np.sort(order[:, :c // 6], axis=None) for c in self.counts]


def nearest(dist, places, count, ties):
    """count / 6 places of each row among places (equal numbers in each row), by least distance and then by ties."""
    p = places.reshape(6, -1); o = np.lexsort((ties[p], dist[p]), axis=1)[:, :count // 6]
    return np.sort(np.take_along_axis(p, o, 1), axis=None)
