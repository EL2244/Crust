"""Tests the map from grid MLWE to the estimates (Lemma E2 of proofs/rime-variants.md) on exact masses of one coefficient.

Run: python3 grid_map.py   (under a minute)
For each row of suites 7 and 8 it prints the factor of the lemma, the largest true ratio of masses, the Renyi divergence of
order 2^14 of the true pair from the map's pair (suite 8 only), and the rate and error of the map's
sampler. The control takes an eighth of the gap, and its true ratio must exceed the factor.
"""
import sys
from math import ceil, exp, log, log1p, log2, pi, sqrt

import numpy as np

from _variant_rows import SETS, TABLES, bare, rows

ORDER, LONG = 2**14, np.longdouble


def vartheta(v): return 2 * sum(exp(-2 * pi * pi * v * x * x) for x in range(1, 400))
def normal(v, x): return np.exp(-x * x / (2 * v)) / sqrt(2 * pi * v)
def span(v, deviations=14): return np.arange(-ceil(deviations * sqrt(v)), ceil(deviations * sqrt(v)) + 2)


def character(v, t):
    """The mean of exp(i t e) for a centred discrete Gaussian e with variance parameter v."""
    j = 2 * pi * np.arange(-40, 41)
    return np.exp(-v * (t + j) ** 2 / 2).sum() / np.exp(-v * j**2 / 2).sum()


class Map:
    def __init__(self, prior, given, scale=1.0):
        self.prior, self.given = prior, given
        self.star = star = 1 / (1 / prior + sum(g * g / v for g, v in given))
        self.terms = sorted(((g * star / v, v) for g, v in given), reverse=True) + [(1 - star / prior, prior)]
        self.gap = gap = max(self.terms[0][0] ** 2, 2**-10) * scale**2
        self.base, acc, self.printed, self.w = star - gap, gap, 0.0, []
        for weight, v in self.terms:
            self.w.append(1 / (1 / v + weight**2 / acc))
            self.printed, acc = self.printed + log1p(vartheta(self.w[-1])), acc + weight**2 * v
        self.printed += log1p(vartheta(acc)) + log1p(vartheta(4096 * self.base)) - log1p(-vartheta(star)) \
            - log1p(-min(vartheta(4096 * self.base * gap / star), 1 - 1e-9))
        # The total weight Z for each fraction f / 64, by Poisson summation over y and the characters of the independent terms.
        k = np.arange(1, ceil(1.7 / sqrt(gap)))
        chars = np.array([np.prod([character(v, 2 * pi * (x * c % 1)) for c, v in self.terms]) for x in k]) * np.exp(-2 * pi * pi * gap * k * k)
        self.total = 1 + 2 * (np.cos(2 * pi * np.outer(np.arange(64) / 64, k)) * chars).sum(axis=1)
        self.norm = normal(self.base, span(4096 * self.base) / 64).sum()

    def log_ratio(self, s, centre):
        """The logarithm of the true mass of s over the map's mass, given estimates with this centre. It sums the two densities as they stand."""
        s, centre = np.asarray(s, LONG)[:, None], LONG(centre)
        reach = ceil(64 * 14 * sqrt(self.gap)) + 1
        y = np.rint(64 * (centre + (s - centre) * self.gap / self.star)).astype(np.int64) + np.arange(-reach, reach + 1)
        power = (s - centre) ** 2 / (2 * self.star) - (s - y / LONG(64)) ** 2 / (2 * self.base) - (y / LONG(64) - centre) ** 2 / (2 * self.gap)
        mass = (np.exp(power) / self.total[-y % 64]).sum(axis=1) * sqrt(self.star / (2 * pi * self.base * self.gap)) / self.norm
        return -np.log(mass * normal(self.star, span(self.star) - float(centre % 1)).sum())

    def worst(self):
        """The largest log-ratio over 61 centres, near each centre and so far out that the window of y moves by a whole step."""
        far = np.rint(np.arange(65) / 64 * self.star / self.gap)
        return max(float(self.log_ratio(np.concatenate([span(self.star, 8), far]), c / 61).max()) for c in range(61))

    def centres(self):
        """The distribution of the centre, by convolution, where all estimates are of one kind."""
        (weight, v), count, total = self.given[0], len(self.given), np.array([1.0])
        one = normal(v, span(v, 12)[:-1])
        for _ in range(count):
            total = np.convolve(total, one / one.sum())
        s = span(self.prior, 12)[:-1]
        piece = normal(self.prior, s) / normal(self.prior, s).sum()
        masses = np.convolve(total, np.bincount((s - s[0]) * weight * count, piece))
        return weight * self.star / v * (np.arange(len(masses)) - (len(total) - 1) // 2 + s[0] * weight * count), masses

    def renyi(self):
        """The divergence of order 2^14 for one coefficient, where all estimates are of one kind; it also tests Z a second way."""
        centre, masses = self.centres()
        near = (np.arange(64)[:, None] / 64 + centre + 0.5) % 1 - 0.5
        assert np.abs(sum(normal(self.gap, near + y) for y in range(-3, 4)) @ masses - self.total).max() < 1e-12
        moment = mass = LONG(0)
        for c, p in zip(centre, masses):
            if p > 1e-30:
                s = np.rint(c) + span(self.star)
                true = normal(self.star, s - c)
                ratio = self.log_ratio(s, c)
                moment += p * (true / true.sum() * np.expm1((ORDER - 1) * ratio)).sum()
                mass += p * (true / true.sum() * np.exp(-ratio)).sum()
        assert abs(mass - 1) < 1e-11  # the map's masses sum to one
        rest = (1e-30 * len(masses) + 4 * exp(-12**2 / 2) * (len(self.given) + 2)) * exp(ORDER * self.printed)
        return float(np.log1p(moment + rest)) / (ORDER - 1)


def main():
    failed = []
    for suite, bound in ((7, 2**-15.8), (8, 2.04 * log(2))):
        s = SETS[TABLES[suite][0]]
        both = lambda x: s["n1"] * x[0] + s["n2"] * x[1]
        print(f"suite {suite}: T N | Lambda_grid | true largest log-ratio | control | W_1 | least later W / sigma_star^2 | rate; log2 error of the sampler"
              + " | log2 divergence" * (suite == 8))
        for r in rows(suite):
            maps = [Map(r["vp1"] / 256, bare(r, 0)), Map(r["vp2"] / 256, bare(r, 1))]
            printed, true = both([m.printed for m in maps]), both([m.worst() for m in maps])
            control = both([Map(m.prior, m.given, 1 / 8).worst() for m in maps])
            rate, top = min(sqrt(2 * pi * m.gap) * m.total.min() / 1.3 for m in maps), max(sqrt(2 * pi * m.gap) * (1 + vartheta(m.gap)) for m in maps)
            error = (s["n1"] + s["n2"]) * ((1 - rate) ** 4096 + (len(maps[0].given) + 2) * (2 * exp(-22**2 / 2) + 2.0**(14 - 448)) / rate)
            later = min(min(m.w[1:]) / m.star for m in maps)
            shown = f"{true:.3f}" if suite == 8 else ("under 1e-7" if true < 1e-7 else f"{true:.1e}")
            line = f"  {r['T']} {r['N']} | {printed:.4g} | {shown} | {control:.2g} | {min(m.w[0] for m in maps):.3f} | {later:.3f} | {rate:.4f}; {log2(error):.1f}"
            ok = true <= printed <= bound < control and rate >= 0.06 and top <= 1.3 and error <= 2.0**-307 and later >= 1 - 1e-12
            if suite == 8:
                divergence = both([m.renyi() for m in maps])
                line, ok = line + f" | {log2(divergence):.1f}", ok and divergence <= 2**-5.6
            print(line)
            failed += [] if ok else [f"suite {suite}, {r['T']} of {r['N']}"]
    print("failed: " + ", ".join(failed) if failed else "all bounds and controls hold")
    return bool(failed)


if __name__ == "__main__":
    sys.exit(main())
