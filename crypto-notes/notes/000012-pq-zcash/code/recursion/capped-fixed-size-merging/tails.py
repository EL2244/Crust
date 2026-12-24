"""Tail bounds for the norm test: Lemma (the norm test passes) in the second appendix of the page.

All bounds are Chernoff bounds. A sum of n squared subgaussian values, each scaled to mean at most 1,
has moment generating function at most (1 - theta)^(-n). Results are natural logarithms."""

from math import exp, inf, log, sqrt


def logsum(terms):
    top = max(terms)
    return top if top == -inf else top + log(sum(exp(x - top) for x in terms))


def grid(lo, hi, n):
    return [lo + (hi - lo) * (i + 0.5) / n for i in range(n)]


def gamma(n, x):
    """Pr[a sum of n terms exceeds x]."""
    return 0.0 if x <= n else n - x + n * log(x / n)


def least(f, target, lo, hi):
    """The least x in [lo, hi], to 0.1%, with f(x) <= target, for a falling f."""
    while hi - lo > 1e-3 * lo:
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if f(mid) <= target else (mid, hi)
    return hi


def product(n1, n2, x):
    """Pr[S S' > x] for means S of n1 and S' of n2 terms: S S' > x forces a S + b S' > 2 sqrt(a b x)."""
    return min(
        -n1 * log(1 - a) - n2 * log(1 - b) - 2 * sqrt(a * n1 * b * n2 * x)
        for a in grid(0, 1, 60)
        for b in grid(0, 1, 60)
    )


class Sentinel:
    """The variance of a sentinel's secret or noise at one root, given the multipliers, is
    v = own + sum over increments l of a_l X_l, where a_l is a sum of u terms and X_l one of nx terms.
    We split by the sum g and the maximum of the a_l."""

    def __init__(self, u, increments, own, nx):
        self.own, self.nx = own, nx
        n = u * increments
        sums = [0] + [n * (1 + i / 12) for i in range(37)] + [inf]
        caps = [0] + [8 * 1.2**i for i in range(18)] + [inf]

        def cell(g, a):
            """Pr[the sum exceeds g and the maximum exceeds a]."""
            both = min(
                -(n - u) * log(1 - x) - u * log((1 - x) * (1 - y)) - x * g - (1 - x) * y * a
                for x in grid(0, 1, 30)
                for y in grid(0, 1, 30)
            )
            return min(gamma(n, g), log(increments) + min(gamma(u, a), both))

        self.cells = [(cell(g0, a0), g, a) for g0, g in zip(sums, sums[1:]) for a0, a in zip(caps, caps[1:])]

    def rate(self, lam, cap):
        """Given a_l <= cap, E exp(lam sum a_l X_l) <= exp(rate * sum a_l)."""
        return -self.nx * log(1 - lam * cap) / cap

    def variance(self, v, g, cap):
        """Pr[v is exceeded], given the cell."""
        return min([0.0] + [self.rate(lam, cap) * g - lam * (v - self.own) for lam in grid(0, 1 / cap, 30)])

    def split(self, inner):
        return logsum([p + (inner(g, cap) if max(g, cap) < inf and p > -300 else 0) for p, g, cap in self.cells])

    def star(self, x, roots, entries):
        """Pr[the mean square, over the entries and the roots above one root of the subring, exceeds x]."""

        def inner(g, cap):
            best, mean = 0.0, self.own + self.nx * g
            for knee in (mean * (1 + i * i / 40) for i in range(1, 7)):
                steep = [(s, self.rate(s, cap) * g - s * (knee - self.own)) for s in grid(0, 1 / cap, 12)]
                for top in grid(knee, 4 * x, 10):
                    over = log(roots) + self.variance(top, g, cap)
                    for theta in grid(0, 1 / top, 12) if over < best else []:
                        h0, h1, h2 = (-entries * log(1 - theta * v) for v in (self.own, knee, top))
                        # slopes of two chords
                        low, high = (h1 - h0) / (knee - self.own), (h2 - h1) / (top - knee)
                        above = [h1 + y for s, y in steep if s >= high]
                        if above:
                            one = logsum([h0 + self.rate(low, cap) * g, min(above)])
                            best = min(best, logsum([over, roots * (one - entries * theta * x)]))
            return best

        return self.split(inner)

    def frobenius(self, x, entries):
        """Pr[the sum of squares of this many entries at one root exceeds x]."""
        edges = [self.own * 1.15**i for i in range(40)]
        return self.split(
            lambda g, cap: min(
                0.0,
                logsum(
                    [gamma(entries, x / edges[0]), self.variance(edges[-1], g, cap)]
                    + [self.variance(v0, g, cap) + gamma(entries, x / v) for v0, v in zip(edges, edges[1:])]
                ),
            )
        )


def common_term(u, increments, target):
    """A bound on sum a_l X_l, for X_l one term each, that fails with at most exp(target).
    With s_l = a_l + X_l and a threshold h, 4 sum a_l X_l <= h sum s_l + (h + e) e, for e = sum (s_l - h)^+."""
    total = least(lambda x: gamma((u + 1) * increments, x), target - log(2), (u + 1) * increments, 1e4)
    best = inf
    for h in range(5, 80, 5):
        e = min(
            (increments * log(1 + exp(-lam * h) * (1 - lam) ** -(u + 1)) - target + log(2)) / lam
            for lam in grid(0, 1, 100)
        )
        best = min(best, (h * total + (h + e) * e) / 4)
    return best
