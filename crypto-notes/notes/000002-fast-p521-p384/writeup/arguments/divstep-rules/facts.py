#!/usr/bin/env python3
"""Small facts of chapter 7, on integers: the rule without a counter, steps of random inputs, and the Jacobi symbol under the rule of period three."""
import math, random, statistics
from fractions import Fraction
from sympy import jacobi_symbol
p384 = 2**384 - 2**128 - 2**96 + 2**32 - 1; p521 = 2**521 - 1; R = random.Random(7)

def no_counter(f, g):
    "swap whenever g is odd; steps until g = 0"
    n = 0
    while g: f, g = (g, (g - f) // 2) if g & 1 else (f, g // 2); n += 1
    return n
print("no counter, P-521: input 1 takes", no_counter(p521, 1), "steps; random inputs",
      "%.2f a bit" % (statistics.mean(no_counter(p521, R.randrange(1, p521)) for _ in range(2000)) / 521))

def half(j, c, f, g):
    if g & 1 == 0: return c + 1, f, g // 2
    return (-c, g, (g - f) // 2) if c >= 0 else (c + 1, f, (g + f) // 2)
def three(j, c, f, g):
    s, a = (-1, -1, 1)[j % 3], (0, 1, 1)[j % 3]
    if g & 1 == 0: return c + a, f, g // 2
    return (-c, g, (g + s * f) // 2) if c >= 0 else (c + a, f, (g + s * f) // 2)
def settle(rule, f, g):
    "steps after which |f| = 1 for good"
    c = j = last = 0
    while g:
        c, f, g = rule(j, c, f, g); j += 1
        if abs(f) != 1: last = j
    return last + 1
for name, rule in (("half-delta", half), ("period three", three)):
    for b, p in ((384, p384), (521, p521)):
        v = [settle(rule, p, R.randrange(1, p)) for _ in range(20000)]
        print("%s, %d bits, 20000 random inputs: mean %.1f, deviation %.1f, largest %d" % (name, b, statistics.mean(v), statistics.pstdev(v), max(v)))
v = [-(-x // 51) for x in v]
print("period three, 521 bits, batches of 51 steps: %s; mean %.2f" % (", ".join("%d for %.1f%%" % (n, 100 * v.count(n) / len(v)) for n in sorted(set(v))), statistics.mean(v)))

def radix4(f, g):
    "two halvings a step, the sign forced by g + s f = 0 mod 4; steps until g = 0"
    c = n = 0
    while g:
        n += 1
        if g % 4 == 0: c, g = c + 2, g // 4
        elif g % 2 == 0: c, f, g = (-c, g // 2, (g // 2 - f) // 2) if c >= 0 else (c + 2, f, (g + 2 * f) // 4)
        else:
            h = (g + f if (g + f) % 4 == 0 else g - f) // 4
            c, f, g = (1 - c, g, h) if c >= 0 else (c + 2, f, h)
    return n
print("radix 4, P-521: random inputs %.2f steps a bit" % (statistics.mean(radix4(p521, R.randrange(1, p521)) for _ in range(2000)) / 521))

jacobi = lambda top, odd: int(jacobi_symbol(top % odd, odd))
bit = lambda f, j: f >> j & 1
bad = 0
for _ in range(20000):                              # the sign of a swap with s = +1
    f = R.randrange(-3000, 3000) | 1; g = R.randrange(-3000, 3000) | 1
    if math.gcd(f, g) != 1: continue
    t = bit(g, 1) + bit(g, 2) + bit(g, 1) * bit(f, 1) + (f < 0 and g < 0)
    bad += jacobi(g, abs(f)) != (-1)**t * jacobi((g + f) // 2, abs(g))
print("symbol at a swap with s = +1: wrong in", bad, "cases")
def count(c, f, g, w, j0):
    "26 steps; swaps with s = -1 that take w from + to -, swaps with s = +1 from - to -; last first component; swaps with s = +1"
    a, b = map(Fraction, w); n = m = 0
    for j in range(j0, j0 + 26):
        s, inc = (-1, -1, 1)[j % 3], (0, 1, 1)[j % 3]
        if g % 2 == 0: b /= 2; c += inc; g //= 2
        elif c < 0: b = (b + s * a) / 2; c += inc; g = (g + s * f) // 2
        else:
            n += (a > 0 and b < 0) if s < 0 else (a < 0 and b < 0); m += s > 0
            a, b = b, (b + s * a) / 2; c = -c; f, g = g, (g + s * f) // 2
    return n, a, m
bad = 0
for _ in range(4000):                               # N(f, g) = N(word) + (beta + kappa)(beta + alpha + m) modulo 2
    f = R.randrange(-2**100, 2**100) | 1; g = R.randrange(-2**100, 2**100); c = R.randrange(-9, 9); j0 = R.randrange(3)
    n1, F, m = count(c, f, g, (f, g), j0); n2, W, _ = count(c, f, g, (f % 2**26, g % 2**26 + 2**55), j0)
    bad += (n1 - n2 - ((F < 0) + (W < 0)) * ((F < 0) + (f < 0) + m)) % 2
print("lemma for a group, with the swaps of sign + counted: wrong in", bad, "cases")
bad = 0
for _ in range(20000):                              # a swap changes the packed word
    b = R.choice((4, 26)); f = R.randrange(2**b) | 1; g = R.choice((f, R.randrange(2**b))) + 2**55; c = R.randrange(-9, 9); j0 = R.randrange(3)
    for j in range(j0, j0 + 26):
        swap = g % 2 == 1 and c >= 0; c, f1, g = three(j, c, f, g); bad += swap != (f1 != f); f = f1
print("a step swaps just when the packed word changes: wrong in", bad, "cases")
