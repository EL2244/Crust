"""The levelled map of Lemma D1 in proofs/glaze-narrower-key.md, and the rows that this file adds to those of the joined form."""
from math import comb, log, log1p, pi, sqrt

import numpy as np

import _glaze_joined as joined
import _glaze_key_rows as keys
import group_terms as gt
from _glaze_rows import F87

WIDTHS, SIZES, SIGMA0 = (700, 450), (1792, 2048), (0.6993, 0.4489)


Row, NARROWER = joined.Row, joined.NARROWER


class Blocks(Row):
    """A key on two blocks of 12 and 13: the variance of its longest rest and its count of rests (proofs/glaze-block-keys.md)."""
    rest, rests = property(lambda r: 5.22), property(lambda r: 73133)


ADDED = [
    Row(226, F87, 17, 17, 17, 97500, 23500, 50000, 3790, 80, 802000000, 128, 161, 1473, 10, 4, 0, 4096),
    NARROWER[0]._replace(no=227, k=3),
]


def classes(t, n):
    """The variance of a piece and the classes (variance, count) of the estimates that hold the hidden piece, over rho^2."""
    alpha, noise = keys.read(keys.ROWS[t, n])
    given = [(float(v), comb(n - t + 1, g + 1)) for g, v in enumerate(noise)]
    return float(alpha), given + ([(float(keys.ALPHA_0), 1)] if keys.recentred(t, n) else [])


def plain_map(rho, sigma0, alpha, given):
    """The map of Lemma E2 at the deviation sigma0."""
    given = [(1, v * rho * rho, c) for v, c in given]
    first = gt.Map(alpha * rho * rho, given)
    return gt.Map(alpha * rho * rho, given, sqrt((first.star - sigma0 ** 2) / first.gap))


def normaliser(star, centre):
    return gt.gm.normal(star, gt.gm.span(star)[:, None] - np.atleast_1d(centre)[None, :] % 1).sum(0)


class Levelled:
    """The map whose estimates are weighed by one over the normaliser of the piece at their centre."""

    def __init__(self, x, terms=14):
        self.x, th = x, gt.gm.vartheta
        grid = np.arange(256) / 256
        b = np.fft.fft(1 / normaliser(x.star, grid)).real / 256
        chi = lambda k: np.prod([gt.gm.character(v, 2 * pi * (k * w % 1)) ** c for (w, v), c in zip(x.terms, x.counts)])
        top = int(np.ceil(1.7 / sqrt(x.gap)))
        ch = {k: chi(k) for k in range(top + terms + 1)}
        one = lambda k: sum(b[j] * ch[abs(k + j)] for j in range(-terms, terms + 1))
        k = np.arange(1, top)
        self.total = one(0) + 2 * (np.cos(2 * pi * np.outer(np.arange(64) / 64, k)) * np.array([one(j) for j in k]) * np.exp(-2 * pi * pi * x.gap * k * k)).sum(1)
        self.ends = log1p(th(4096 * x.base)) - log1p(-th(4096 * x.base * x.gap / x.star))
        self.product = sum(log1p(th(w)) for w in x.w[:-1]) + log1p(th(x.gap + x.prior - x.star)) + self.ends
        self.series = log(self.total.max()) + self.ends
        self.rate = sqrt(2 * pi * x.gap) * self.total.min() * (1 - th(x.star)) / 1.3

    def worst(self):
        """The largest true log-ratio, near 61 centres and so far out that the window of the grid moves by a whole step."""
        x, keep = self.x, self.x.total
        x.total = self.total
        far = np.rint(np.arange(65) / 64 * x.star / x.gap)
        out = max(float((x.log_ratio(np.concatenate([gt.gm.span(x.star, 8), far]), c / 61) + log(normaliser(x.star, c / 61)[0])).max()) for c in range(61))
        x.total = keep
        return out

    def direct(self):
        """The total weight at each fraction, summed over all values of the piece and of the noises of each class."""
        x, centre, mass = self.x, np.zeros(1), np.ones(1)
        for (w, v), c in zip(x.terms, x.counts):
            one, total = gt.gm.normal(v, gt.gm.span(v, 12)[:-1]).astype(float), np.ones(1)
            for _ in range(c):
                total = np.convolve(total, one / one.sum())
            keep = total > 1e-22
            centre, mass = np.add.outer(centre, w * (np.arange(len(total)) - len(total) // 2)[keep]).ravel(), np.outer(mass, total[keep]).ravel()
        mass = mass / normaliser(x.star, centre)
        near = [(f / 64 + centre + 0.5) % 1 - 0.5 for f in range(64)]
        return np.array([sum(np.exp(-(z + y) ** 2 / (2 * x.gap)) for y in (-1, 0, 1)) @ mass for z in near]) / sqrt(2 * pi * x.gap)
