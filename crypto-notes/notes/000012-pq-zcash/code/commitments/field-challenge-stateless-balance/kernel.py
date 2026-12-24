"""The Klein table kernel and the exact rejection test. kernel_error.py bounds the kernel's error."""
from fractions import Fraction
from math import prod

import numpy as np
from flint import arb, arb_poly, ctx, fmpq

from core import H, ints, lib, ptr

T_BITS, R_BITS, L_BITS = 44, 52, 56
T_MAX = (5 * 2 ** 10 + 1) << T_BITS


def ball(x):
    x = Fraction(x)
    return arb(fmpq(x.numerator, x.denominator))


def nearest(x):
    """An integer within 1 of every point of the ball x, or None if the ball is too wide."""
    if not x.rad() < 0.25:
        return None
    man, exp = map(int, x.mid().man_exp())
    return man << exp if exp >= 0 else (man + (1 << -exp - 1)) >> -exp


def power_tables():
    with ctx.workprec(128):
        return [[nearest(arb(2) ** (31 - ball(Fraction(i, s)))) for i in range(256)] for s in (2 ** 8, 2 ** 16)]


TABLES = [np.array(t, dtype=np.uint64) for t in power_tables()]
lib.tables(*map(ptr, TABLES))


def factor(gram):
    """Gram-Schmidt data of the basis with Toeplitz Gram matrix gram[|i - j|], as balls, by the recursions of
    Levinson and Schur. For each i it yields b_i^2, the monic polynomial of the i-th orthogonal vector, and the
    inner products of that vector with the basis vectors i, i + 1, ..."""
    d = len(gram)
    p = rev = arb_poly([1])
    a = arb_poly([ball(x) for x in gram])
    b = a.right_shift(1)
    for i in range(d):
        yield a[0], p, a
        r = b[0] / a[0]
        p, rev = p.left_shift(1) - r * rev, rev - r * p.left_shift(1)
        a, b = (a - r * b).truncate(d - i - 1), (b - r * a).right_shift(1)


def ripple(b2):
    """An upper bound on e(b), from b^2."""
    x = (-2 * arb.pi() ** 2 / b2).exp()
    return (2 * (x + x ** 4 + x ** 9 / (1 - x))).upper()


class Kernel:
    """The precision of the factorization is raised until every table entry is within one unit of its exact value.
    If b_0 >= 5, or from a start whose inner products exceed 5 * 2^10 + 1, the kernel stays where it is."""

    def __init__(self, gram):
        self.d, self.idle, bits = len(gram), gram[0] >= 25, 192
        while not self.idle and not self.tabulate(gram, bits):
            bits *= 2

    def tabulate(self, gram, bits):
        d = self.d
        self.R, self.L = np.zeros((d, d), np.int64), np.zeros((d, d), np.int64)
        self.c, self.b2 = np.zeros(d, np.int64), []
        with ctx.workprec(bits):
            half_log2e = 1 / (2 * arb.const_log2())
            for i, (b2, p, a) in enumerate(factor(gram)):
                row = [nearest(x) for x in (p * (2 ** R_BITS / b2)).coeffs()]
                column = [nearest(x) for x in (a * (2 ** L_BITS / b2)).coeffs()]
                c = nearest(b2 * half_log2e * 2 ** L_BITS)
                if None in row or None in column or c is None:
                    return False
                self.R[i, :len(row)], self.L[i:i + len(column), i], self.c[i] = row, column, c
                self.b2.append(b2)
        return True

    def rejection_constant(self):
        """An upper bound on M(S)."""
        if self.idle:
            return arb.pos_inf()
        return prod((1 + e) / (1 - e) for e in map(ripple, self.b2)).upper()

    def run(self, t, k=None):
        """From the point whose inner products with the basis are t / 2^44: the multiples k of the basis vectors
        to add, drawn unless given, and the chosen and total weights of the steps. The mass of k is the product
        of the first over the product of the second."""
        draw = k is None
        k = np.zeros(self.d, np.int64) if draw else ints(k)
        if self.idle or max(t.max(), -t.min()) > T_MAX:
            return k, [int(not k.any())], [1]
        w, total = np.zeros(4 * self.d, np.uint64), np.zeros(4 * self.d, np.uint64)
        if not lib.klein(ptr(k), ptr(w), ptr(total), ptr(ints(t)), ptr(self.R), ptr(self.L), ptr(self.c), self.d,
                         int(draw)):
            return k, [0], [1]
        split = lambda b: [int.from_bytes(b[i:i + 32], 'little') for i in range(0, len(b), 32)]
        return k, split(w.tobytes()), split(total.tobytes())


def fixed(x, variance):
    """floor(2^44 x / variance), entry by entry."""
    return x.astype(object) * (variance.denominator << T_BITS) // variance.numerator


def bernoulli(coins, num, den, x):
    """An exact draw with probability min(1, rho), rho = prod(num) / prod(den) * exp(x). It reads binary digits
    of a uniform number until they decide the comparison. Returns the outcome and a ball for rho."""
    bits = 128
    while True:
        r = int.from_bytes(H('coin', coins, n=bits // 8), 'big')
        with ctx.workprec(bits + 64):
            rho = prod(num, start=arb(1)) / prod(den, start=arb(1)) * ball(x).exp()
            scaled = rho * arb(2) ** bits
            if scaled >= r + 1:
                return True, rho
            if scaled <= r:
                return False, rho
        bits *= 2
