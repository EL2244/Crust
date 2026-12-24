#!/usr/bin/env python3
"""Narrow shapes of the self-verifying proof at other sizes: levels, bits of each round, words and hash calls.

The formulas are those of self-verifying-proof-format.md (section 4, Appendix A, section 6), with the
closed-form count of bad challenges in a row fold. Running this file prints the counts for Pool.
"""
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, isqrt, lgamma, log, log2

q = 2**192
R = 52            # rows of a narrow table
BLOCK_WORDS = 4 * R
# Unit costs in seconds, as in short-proofs/self-verifying-proof-coding/search.py. They only
# steer the search: cost.py takes its times from base/base_times.out.
PER_WORD, PER_NONCE, PER_BLOCK = 2.68e-9, 9e-9, 34e-6
PER_BYTE = 15e-6  # the search gives up this many seconds of proving for a byte of proof


def up(a, b):
    return -(-a // b)


def bits(x):
    x = Fraction(x)
    return log2(x.denominator) - log2(x.numerator)


def calls_for(words):
    """Compressions of one keyed hash: message blocks and parent calls."""
    return up(words, 8) + up(words, 128) - 1


def step_calls(words, challenge_words=3, first_block=4):
    """Calls of a transcript message: the state and up to 124 words per hash step, then output blocks."""
    steps = [min(124, words - i) for i in range(0, words, 124)]
    return sum(up(4 + w, 8) for w in steps) + up(max(challenge_words - first_block, 0), 8)


@dataclass(frozen=True)
class Shape:
    b: int
    hiding: bool
    levels: tuple     # (kappa, d, t, g) for each level
    k: int
    r: int
    A: int
    mu: int

    def dim(self, l):
        return self.k << sum(x[0] for x in self.levels[l + 1:])

    def points(self, l):
        return self.levels[l][2] << self.levels[l][1]

    def column(self, l):
        return R + 11 * self.hiding if l == 0 else 3 << self.levels[l][0]

    @property
    def blocks(self):
        return self.dim(0) // 4

    @property
    def last_rounds(self):
        """The sum rounds of the base proof's last step."""
        m = self.b + 8 - sum(x[0] for x in self.levels)
        m = max(m, (max(self.k + self.r, self.k + 3 * self.mu - 1) - 1).bit_length())
        return (self.column(len(self.levels) - 1) - 1).bit_length() + m - (self.mu.bit_length() - 1)

    def tail(self):
        """Messages after L4, as (words, challenge words)."""
        J, out = len(self.levels) - 1, []
        test = lambda l: up(self.levels[l][3] + self.levels[l][2] * self.levels[l][1], 64) + 3
        for l in range(J):
            last = l + 1 == J
            out += [(4, 2 * self.r + 2 if last else 3), ((self.k + self.r if last else 3) + 1, test(l))]
            out += [(6, 3)] * self.levels[l + 1][0]
        out += [(6, 3)] * (self.mu.bit_length() - 1)
        out += [(3 * self.k // self.mu, 3), (self.k + 3 * self.mu, test(J))]
        return out + [(6, 3)] * self.last_rounds

    def front(self):
        z = self.hiding
        return ([(4 + z * (R + 10), 3), (189, 3)] + [(6, 3)] * (self.b + 8 + z) + [(18, 3)] + [(6, 3)] * 8
                + [(3, 3)] * z + [(192, 5)] + [(6, 3)] * (6 + z))

    def opening_words(self):
        return sum(t * (self.column(l) + 4 * d) for l, (_, d, t, _) in enumerate(self.levels))

    def opening_calls(self):
        return sum(t * (calls_for(self.column(l) + 1) + d - 1) + calls_for(8 * t)
                   for l, (_, d, t, _) in enumerate(self.levels))

    def words(self):
        return sum(w for w, _ in self.front() + self.tail()) + self.opening_words()

    def calls(self):
        """Key derivation, the statement, the transcript and the Merkle trees."""
        return 1 + step_calls(8) + sum(step_calls(*m) for m in self.front() + self.tail()) + self.opening_calls()

    def work(self):
        leaf = lambda l: (R + 51 * self.hiding if l == 0 else self.column(l)) + 16
        return (PER_WORD * sum(self.points(l) * leaf(l) for l in range(len(self.levels)))
                + PER_NONCE * sum(2**x[3] for x in self.levels) + PER_BLOCK * self.blocks)

    def rounds(self, target):
        """The list size at level 0, and the bits of every kind of round in the openings (exact arithmetic)."""
        J, out, size = len(self.levels) - 1, {}, 1
        for l in range(J - 1, -1, -1):
            _, _, t, g = self.levels[l]
            n, k = self.points(l), self.dim(l)
            later = size * (t + (l + 1 < J))
            a = threshold(n, t, g, later, target)
            if l + 1 < J:
                out['zeta %d' % (l + 1)] = bits(Fraction(comb(size, 2) * (k - 1), q))
            size = n * (a - k + 1) // (a * a - n * (k - 1))
            out['test %d' % l] = bits((Fraction(a - 1, n)**t + Fraction(later, q)) / 2**g)
            out['fold %d' % l] = bits(fold_count(n, k, a) / (q - 1) + Fraction(2 * size, q))
        _, _, t, g = self.levels[J]
        n, k, r, w = self.points(J), self.k, self.r, self.column(J)
        assert self.A >= k + 3 * r and k % self.mu == 0
        out['seeds'] = bits(Fraction(w, 2**64)**(r + 1) * Fraction(comb(n, k + 2 * r + 1), comb(self.A - r - 1, k + r)))
        out['last zeta'] = bits(Fraction(k // self.mu + r - 1, q - q // 2**64))
        out['test %d' % J] = bits((Fraction(max(self.A, k + 3 * self.mu - 1 + r) - 1, n)**t + Fraction(t, q)) / 2**g)
        return size, out

    def code(self):
        """The words by which shared/recursive-proof names a shape."""
        head = [self.b, R, 1, 2 + self.hiding, 8 * self.hiding, 1, 1 << 32 | self.k, len(self.levels)]
        return ','.join(map(str, head + [x for l in self.levels for x in l] + [self.r + 1, self.A, self.mu.bit_length() - 1]))

    def __str__(self):
        return 'b %d, %d blocks, levels %s, k %d, r %d, mu %d, A %d' % (
            self.b, self.blocks, ' '.join(str(x).replace(' ', '') for x in self.levels), self.k, self.r, self.mu, self.A)


def threshold(n, t, g, later, target):
    """The largest agreement a at which the test keeps the target."""
    lo, hi = 1, n
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if (Fraction(mid - 1, n)**t + Fraction(later, q)) * 2**target <= 2**g:
            lo = mid
        else:
            hi = mid - 1
    return lo


def fold_count(n, k, a):
    """(8/3) n^2 (M + 1/2)^3 / (k - 1), for the least M >= 3 with a >= sqrt(n (k - 1)) (1 + 1/2M)."""
    root = isqrt(n * (k - 1)) + 1
    M = max(3, up(root, 2 * (a - root)) - 1)
    while 4 * M * M * a * a < n * (k - 1) * (2 * M + 1)**2:
        M += 1
    return Fraction(8, 3) * n * n * (M + Fraction(1, 2))**3 / (k - 1)


def price(t, d, g, column, leaf, weight):
    return PER_WORD * (t << d) * leaf + PER_NONCE * 2**g + weight * PER_BYTE * 8 * t * (column + 4 * d)


@lru_cache(None)
def upper_level(k, column, leaf, target, most, pin, weight):
    """The cheapest (d, t, g). The list must leave the target to a pin of the given degree, and to round L3."""
    best = None
    for d, g in product(range(8, 19), range(12, 25)):
        for t in range(8, most + 1):
            n = t << d
            a = int(n * 2**(-(target - g) / t) * (1 - 1e-9))
            if a * a <= n * k * 1.00001 or a >= n:
                continue
            size = n * (a - k + 1) / (a * a - n * (k - 1))
            if max(fold_count(n, k, a) + 2 * size, size * size * pin / 2, size * 2**31) < 2**(192 - target):
                c = price(t, d, g, column, leaf, weight)
                if best is None or c < best[0]:
                    best = (c, d, t, g)
                break
    return best


@lru_cache(None)
def last_level(k, w, target, weight):
    """The cheapest (d, t, g, r, A, mu) for the polynomial-multiplier test."""
    binom = lambda n, m: (lgamma(n + 1) - lgamma(m + 1) - lgamma(n - m + 1)) / log(2)
    best = None
    for d, t in product(range(8, 16), range(10, 41)):
        n = t << d
        for r in range(40, 124, 2):   # the seeds fit in 32 output blocks
            A = k + 3 * r
            if A > n // 4:
                break
            if (r + 1) * (log2(w) - 64) + binom(n, k + 2 * r + 1) - binom(A - r - 1, k + r) > -target - 0.01:
                continue
            for mu in 8, 16, 32:
                g = int(target - t * log2(n / (max(A, k + 3 * mu - 1 + r) - 1)) + 1.001)
                if k % mu == 0 and 8 <= g <= 24:
                    c = price(t, d, g, w, w + 16, weight) + weight * PER_BYTE * 8 * (2 * k + r + 3 * mu + 3 * k // mu)
                    if best is None or c < best[0]:
                        best = (c, d, t, g, r, A, mu)
            break
    return best


@lru_cache(None)
def search(blocks, target, hiding, weight=1):
    """The shape for at least this many blocks that costs least in proving time plus weight * PER_BYTE per byte."""
    b, best = (blocks - 1).bit_length(), None
    for J in 1, 2, 3:
        for kappas in product((3, 4, 5), repeat=J):
            s = sum(kappas)
            k = 16 * up(4 * blocks, 16 << s)
            if not 192 <= k <= 1024 or k << s > 4 << b:
                continue
            found = [upper_level(k << s, R + 11 * hiding, R + 51 * hiding + 16, target, 63 if hiding else 200, 2**(b + 8), weight)]
            for l in range(1, J):
                w = 3 << kappas[l - 1]
                found.append(upper_level(k << sum(kappas[l:]), w, w + 16, target, 200, k << sum(kappas[l - 1:]), weight))
            found.append(last_level(k, 3 << kappas[-1], target, weight))
            if None in found:
                continue
            levels = tuple((kappa,) + f[1:4] for kappa, f in zip((6,) + kappas, found))
            shape = Shape(b, hiding, levels, k, *found[-1][4:])
            c = shape.work() + weight * PER_BYTE * 8 * shape.words()
            if best is None or c < best[0]:
                best = (c, shape)
    return best[1]


POOL = Shape(12, True, ((6, 13, 48, 21), (5, 13, 16, 16)), 496, 101, 862, 16)

if __name__ == '__main__':
    size, rounds = POOL.rounds(132)
    print('Pool:', POOL)
    print('words %d, calls %d, list %d' % (POOL.words(), POOL.calls(), size))
    print(', '.join('%s %.1f' % x for x in rounds.items()))
