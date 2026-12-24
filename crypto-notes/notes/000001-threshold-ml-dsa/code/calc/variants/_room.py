"""The ladder of small changes to ML-DSA-65's verifier: formats, sizes, bounds and pass rates (ideas/walls/more-room.md).

A format fixes d (dropped bits of t), m (cells of the commitment, of width alpha = (q - 1)/m), L (values of a hint, which names
the h-th nearest cell centre), a limit on the count of hints (None: no limit) and the bound on z.
"""
from math import erfc, exp, log, log2, pi, sqrt, ceil, lgamma

Q, N = 8380417, 256


class Format:
    def __init__(self, name, d=13, m=16, L=2, omega=None, bz=2 ** 19 - 197, k=6, l=5, tau=49, ct=48):
        self.name, self.d, self.m, self.L, self.omega, self.bz, self.k, self.l, self.tau, self.ct = name, d, m, L, omega, bz, k, l, tau, ct
        self.whole = m == Q  # a second response: the hash reads all of w, and L counts the values of the response
        self.alpha = 1 if self.whole else (Q - 1) // m
        assert self.whole or ((Q - 1) % m == 0 and self.alpha % 2 == 0)
        self.bu = (L - 1) // 2 if self.whole else L * self.alpha // 2 + 1  # the most that a hint moves the verifier's value
        self.n1, self.n2 = N * l, N * k
        self.low = tau * 2 ** (d - 1) if d else 0  # the most that c t0 can be
        self.low_var = tau * (4 ** d - 1) / 12  # the variance of a coefficient of c t0
        self.zeta = max(self.bz + 1, self.bu + self.low)  # SelfTargetMSIS, as the round-3 specification writes it
        self.zeta2 = max(2 * (self.bz + 1), 2 * self.bu)  # MSIS for strong unforgeability
        self.key = 32 + self.n2 * (23 - d) // 8
        hint = omega + k if omega else self.n2 * ceil(log2(L)) // 8
        self.sig = ct + self.n1 * ceil(log2(2 * self.bz + 1)) // 8 + hint
        self.w1bits = ceil(log2(m))

    def short(self, sigma):
        """The chance that a Gaussian z of this deviation fits."""
        return (1 - erfc((self.bz + 0.5) / sigma / sqrt(2))) ** self.n1

    def lost(self, gap):
        """The chance that one coefficient lies out of reach, for a uniform commitment and a normal gap of this deviation."""
        a, b = self.alpha, self.bu
        if self.whole:
            return erfc((b + 0.5) / gap / sqrt(2))
        g = lambda x: exp(-x * x / 2) / sqrt(2 * pi) - x * erfc(x / sqrt(2)) / 2
        return 2 * gap / a * (g((b - a / 2) / gap) - g((b + a / 2) / gap))

    def counted(self, gap):
        """The chance that the count of hints stays within the limit, with no steering."""
        if not self.omega:
            return 1.0
        p, n = min(0.5, sqrt(2 / pi) * gap / self.alpha), self.n2
        lg = lambda i: lgamma(n + 1) - lgamma(i + 1) - lgamma(n - i + 1) + i * log(p) + (n - i) * log(1 - p)
        return min(1.0, sum(exp(lg(i)) for i in range(self.omega + 1)))

    def reach(self, gap):
        """The chance that hints carry the verifier across a gap of this deviation (c t0 and all roundings included)."""
        return (1 - self.lost(gap)) ** self.n2 * self.counted(gap)

    def gap(self, second, extra_var=0.0):
        """The deviation of the whole gap for a second response of this deviation and further noise, such as roundings."""
        return sqrt(second * second + self.low_var + extra_var)

    def passes(self, first, second, extra_var=0.0):
        return self.short(first) * self.reach(self.gap(second, extra_var))

    def width(self, level, part):
        """The deviation of the first or second response at which that part passes with this chance."""
        f = self.short if part == 1 else lambda s: self.reach(self.gap(s))
        lo, hi = 1.0, 1e6
        for _ in range(60):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if f(mid) > level else (lo, mid)
        return lo


LADDER = [
    Format("0 stock", omega=55),
    Format("1 bitmap"),
    Format("2 two bits, 32 cells", m=32, L=4),
    Format("2 three bits, 64 cells", m=64, L=8),
    Format("3 d = 10, 55 hints", d=10, omega=55),
    Format("3 d = 10, three bits, 48 cells", d=10, m=48, L=8),
    Format("4 second response", m=Q, L=2 * 523777 + 1),
    Format("5 as 3, z to 724,480", d=10, m=48, L=8, bz=724480),
]
STEP = {f.name.split(",")[0]: f for f in LADDER}
F0, F1, F2A, F2, F3A, F3, F4, F5 = LADDER
F220 = Format("1 list of 220", omega=220)
F87 = Format("ML-DSA-87", omega=75, bz=2 ** 19 - 121, k=8, l=7, tau=60, ct=64)
