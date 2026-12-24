#!/usr/bin/env python3
"""A discrete Gaussian sampler for the library of Moulin's counted reductions, with its distance and its steps.

Run: python3 counted-sampler.py
It serves proofs/counted-reductions.md. The widths are those of width in lean/MoulinHelped/Counted/Library.lean (the same in
MoulinMajority), and the centre is u / P with |u| < 2^80. Steps follow lean/Cost/Statement/Machine.lean: a coin is one step, a sum or
comparison costs the bits that it reads and writes, a product or quotient the product of the lengths plus one, and a read in a table twice the bits
of its key. Each operation is charged 64 steps more for the pairs and projections around it, each pass of a loop 160 for its counter and the
parity of a run, and each draw 4,000 for signs, which the machine keeps beside magnitudes, and for the constants of the width.
"""
import random
from decimal import Decimal, getcontext
from fractions import Fraction
from math import exp, lgamma, log, log2, pi, sqrt

getcontext().prec = 130
P, B, TRIES, CAP, TAIL, AROUND, PASS, ONCE = 16476570255361, 304, 55, 60, 20, 64, 160, 4000


def chain(i, last):  # weights in lean/Moulin/Statement/Sampler.lean, squared and summed
    w = [1, 1]
    while len(w) <= 21:
        w.append(7 * w[-1] - w[-2])
    return sum(x * x for x in w[1:i + 1]) + last * last


def narrow(f, d):  # narrowChain in Model/Task.lean
    share = -(-chain(*d) // (f + 1))
    n = max((k for k in range(1, 21) if chain(k, 0) <= share), default=0)
    rest = share - chain(n, 0)
    e = max(next(b for b in range(64) if rest <= (2 ** b - 1) ** 2) - 10, 0)
    return n, next(a for a in range(1025) if rest <= (a * 2 ** e) ** 2) * 2 ** e


D = [(20, 715 * 2 ** 44), (19, 925 * 2 ** 41), (20, 658 * 2 ** 44), (19, 754 * 2 ** 41)]
S2 = Fraction(132, 10) ** 2
VARIANCES = [S2 * chain(13, 0)] + [S2 * chain(*d) / P ** 2 for d in D] + [S2 * chain(*d) for d in D] + [
    S2 * (((i - 7) // 2 + 1) * chain(*narrow((i - 7) // 2, D[(i - 7) % 2])) - chain(*D[(i - 7) % 2])) for i in range(9, 135)]


class Sampler:
    def __init__(self, v):
        self.v, s = v, sqrt(v)
        self.a = int(log2(s / 16))            # strips of w = 2^a integers, with s / w in [16, 32)
        self.w = 2 ** self.a
        self.K = int(TAIL * s / self.w) + 1   # K w passes 20 s
        self.table = None
        half = 1 / (4 * v * P * P)            # half the exponent is E F times this
        self.shift = B + 16 - (half.numerator.bit_length() - half.denominator.bit_length())
        self.c = half.numerator * 2 ** self.shift // half.denominator

    def cdt(self):
        if self.table is None:
            r = Decimal(self.w ** 2 * self.v.denominator) / Decimal(2 * self.v.numerator)
            x = [(-r * k * k).exp() for k in range(self.K)]
            total, run, self.table = sum(x), Decimal(0), []
            for y in x:
                run += y
                self.table.append(int(run / total * 2 ** B))
            self.table[-1] = 2 ** B
        return self.table

    def draw(self, u, rng, test=True):
        steps = ONCE

        def pay(n):
            nonlocal steps
            steps += n + AROUND

        def even_run(x):  # von Neumann: x > U1 > U2 > ... has even length with chance exp(-x)
            for n in range(CAP):
                y = rng.getrandbits(B); pay(B); pay(2 * B + 1 + PASS)
                if y >= x:
                    return n % 2 == 0
                x = y
            return False

        c, r = -(-u // P), -u % P; pay(82 * 45); pay(82 * 45)   # c - u / P = r / P
        for _ in range(TRIES):
            t, lo, hi = rng.getrandbits(B), 0, self.K - 1; pay(B + PASS)
            while lo < hi:
                mid = (lo + hi) // 2; pay(46); pay(2 * 18); pay(2 * B + 1 + PASS)
                lo, hi = (mid + 1, hi) if t >= self.cdt()[mid] else (lo, mid)
            left, j = rng.getrandbits(1), rng.getrandbits(self.a) if self.a else 0; pay(1); pay(self.a)
            E = j * P + (P - r if left else r); pay((self.a + 1) * 45); pay(3 * 44); pay(3 * (self.a + 45))
            F = 2 * lo * self.w * P + E; pay((self.a + 12) * 45); pay(3 * (self.a + 56))
            EF = E * F; pay((self.a + 46) * (self.a + 57))
            x = EF * self.c >> (self.shift - B); pay((2 * self.a + 102) * (B + 18)); pay(2 * (2 * self.a + B + 118))
            if not test or even_run(x) and even_run(x):
                n = lo * self.w + j; pay(3 * (self.a + 11)); pay(3 * 70)
                return (c - 1 - n if left else c + n), steps
        return c, steps

    def worst(self):
        a, op = self.a, lambda *n: sum(n) + AROUND * len(n)
        search = (self.K - 1).bit_length() * op(46, 36, 2 * B + 1 + PASS)
        exponent = op(1, a, (a + 1) * 45, 132, 3 * (a + 45), (a + 12) * 45, 3 * (a + 56), (a + 46) * (a + 57), (2 * a + 102) * (B + 18), 2 * (2 * a + B + 118))
        return op(82 * 45, 82 * 45) + TRIES * (op(B + PASS) + search + exponent + 2 * CAP * op(B, 2 * B + 1 + PASS)) + op(3 * (a + 11), 210) + ONCE

    def distance(self):
        s = sqrt(self.v)
        most = float((2 * self.K - 1) * self.w ** 2 / (4 * self.v))             # the largest half exponent
        reject = 1 - (1 - 2 ** -100) / (1 + self.w / (sqrt(2 * pi) * s))       # by Poisson summation, for s / w >= 16
        tail = -(TAIL - 1 / s) ** 2 / 2 / log(2) + log2(2 / (TAIL * sqrt(2 * pi))) + 0.1
        long_run = (CAP * log(most) - lgamma(CAP + 1)) / log(2)
        each = (self.K + 2 * (CAP + 2)) * 2.0 ** -B + 2 * 2.0 ** long_run
        return most, reject, tail, long_run, log2(TRIES * each + reject ** TRIES + 2.0 ** tail)


all_ = [Sampler(v) for v in VARIANCES]
rows = [x.distance() for x in all_]
print("widths: %d, from 2^%.1f to 2^%.1f" % (len(all_), min(log2(v) / 2 for v in VARIANCES), max(log2(v) / 2 for v in VARIANCES)))
print("worst over the widths: half exponent %.3f; a try fails with chance %.4f; tail 2^%.1f; a run passes %d draws with chance 2^%.1f"
      % (max(r[0] for r in rows), max(r[1] for r in rows), max(r[2] for r in rows), CAP, max(r[3] for r in rows)))
print("distance at most 2^%.1f; steps at most 2^%.2f; values within %.2f widths of the centre; tables 2^%.1f bits"
      % (max(r[4] for r in rows), log2(max(x.worst() for x in all_)), max(x.K * x.w / sqrt(x.v) for x in all_) + 0.005, log2(sum(x.K * B + B + 17 for x in all_))))


def chi(x, u, n, test, seed):
    """Draws against the exact masses, in bins of a quarter width. Gives the statistic, the error of the second moment in deviations, mean and most steps."""
    rng, s, m = random.Random(seed), sqrt(x.v), u / P
    place = lambda z: max(-12, min(11, int((z - m) / s * 4 // 1)))
    step = max(1, int(s / 2000))
    mass = [0.0] * 24
    for z in range(int(m - 9 * s), int(m + 9 * s), step):
        mass[place(z + (step - 1) / 2) + 12] += exp(-(z + (step - 1) / 2 - m) ** 2 / (2 * s * s))
    total, seen, steps, second = sum(mass), [0] * 24, [], 0.0
    for _ in range(n):
        z, k = x.draw(u, rng, test)
        seen[place(z) + 12] += 1; steps.append(k); second += ((z * P - u) / P / s) ** 2
    return sum((o - n * p / total) ** 2 / (n * p / total) for o, p in zip(seen, mass)), (second / n - 1) / sqrt(2 / n), sum(steps) / n, max(steps)


print("width | centre | chi-square on 23 degrees, 200,000 draws (under 49.7 passes); second moment in deviations (under 3.3 passes) | mean and most steps | without the test of acceptance")
ok = lambda r: r[0] < 49.7 and abs(r[1]) < 3.3
for i, u in ((4, 3 * P // 7), (1, -2 ** 79 + 12345), (0, 1), (5, 2 ** 80 - 1)):
    a, b = chi(all_[i], u, 200000, True, i), chi(all_[i], u, 200000, False, i)
    print("2^%.1f | %.4g | %.1f; %.1f, %s | 2^%.1f; 2^%.1f | %.1f; %.1f, %s" % (log2(all_[i].v) / 2, u / P, a[0], a[1], "pass" if ok(a) else "WRONG",
          log2(a[2]), log2(a[3]), b[0], b[1], "DID NOT FAIL" if ok(b) else "fails, as it must"))
small = Sampler(Fraction(17 ** 2))
exact = lambda z, u: exp(-(z - u / P) ** 2 / 578)
u, n, rng, seen = P // 3, 400000, random.Random(9), {}
for _ in range(n):
    z = small.draw(u, rng)[0]; seen[z] = seen.get(z, 0) + 1
total = sum(exact(z, u) for z in range(-400, 400))
stat = sum((seen.get(z, 0) - n * exact(z, u) / total) ** 2 / (n * exact(z, u) / total) for z in range(-50, 51))
off = sum((seen.get(z, 0) - n * exact(z, 0) / total) ** 2 / (n * exact(z, 0) / total) for z in range(-50, 51))
print("width 17, centre 1/3, value by value on 101 values (the 99.9%% point is 150.7): %.1f, %s; against centre 0: %.1f, %s"
      % (stat, "pass" if stat < 150.7 else "WRONG", off, "fails, as it must" if off >= 150.7 else "DID NOT FAIL"))


# The same sampler as code of lean/Cost/Statement/Machine.lean, run at that file's prices. A constant costs its bits at each use, so each table is a tree of tests.
pad = False


def size(n):  # with pad, numbers of a run count at full length
    return B if pad and 290 < n.bit_length() < B else n.bit_length()


def run(c, v, rng):
    k = c[0]
    if k in ("id", "fst", "snd"):
        return (v if k == "id" else v[k == "snd"]), 1
    if k == "num":
        return c[1], size(c[1]) + 1
    if k == "draw":
        return (rng.getrandbits(v[1]) if v[1] else 0), v[1] + 1
    if k == "op":
        x, y = v
        value = {"add": lambda: x + y, "sub": lambda: max(x - y, 0), "shr": lambda: x >> y, "mul": lambda: x * y, "div": lambda: x // y, "mod": lambda: x % y}[c[1]]()
        return value, (size(x) + 1) * (size(y) + 1) if c[1] in ("mul", "div", "mod") else size(x) + size(y) + 1
    if k == "loop":
        (n, s), t = v, 0
        while n:
            (go, s), a = run(c[1], s, rng); t += a + size(n); n -= 1
            if go == 0:
                return s, t
        return s, t + 1
    a, m = run(c[2 if k == "comp" else 1], v, rng)
    b, n = run(c[1], a, rng) if k == "comp" else run(c[2] if k == "pair" or a != 0 else c[3], v, rng)
    return ((a, b) if k == "pair" else b), m + n + 1


def length(c):
    return size(c[1]) + 1 if c[0] == "num" else 2 if c[0] == "draw" else 1 if c[0] == "op" else 1 + sum(map(length, c[1:]))


ID, FST, SND, OFF = ("id",), ("fst",), ("snd",), 2 ** 64   # values are kept with OFF added, and get their sign at the end
num, pair, comp, ite = (lambda n: ("num", n)), (lambda f, g: ("pair", f, g)), (lambda f, g: ("comp", f, g)), (lambda c, t, e: ("ite", c, t, e))
op = lambda o, f, g: comp(("op", o), pair(f, g))
var = lambda k: comp(var(k - 1), SND) if k else FST          # place k of a list
let = lambda e, body: comp(body, pair(e, ID))                # put a value in front of the list
coins = lambda b: comp(("draw",), pair(num(0), num(b)))
rest = lambda k: comp(rest(k - 1), SND) if k > 1 else SND
# A run has the state (x, even, stopped on even).
PASS_CODE = let(coins(B), ite(op("sub", var(1), var(0)), pair(num(1), pair(var(0), pair(op("sub", num(1), var(2)), num(0)))),
                              pair(num(0), pair(num(0), pair(num(0), var(2))))))
RUN = comp(comp(rest(2), ("loop", PASS_CODE)), pair(num(CAP), pair(ID, pair(num(1), num(0)))))


def search(T, lo, hi):
    m = (lo + hi) // 2
    return num(lo) if lo == hi else ite(op("sub", num(T[m]), ID), search(T, lo, m), search(T, m + 1, hi))


def tries(s):  # on (r, c, 0); a try puts k, the side, j, E and x in front
    value = let(op("add", op("mul", var(4), num(s.w)), var(2)), ite(var(4), op("sub", var(7), op("add", var(0), num(1))), op("add", var(7), var(0))))
    accept, refuse = pair(num(0), pair(num(0), pair(value, num(0)))), pair(num(1), rest(5))
    E = op("add", op("mul", var(0), num(P)), ite(var(1), op("sub", num(P), var(3)), var(3)))
    x = op("shr", op("mul", op("mul", var(0), op("add", op("mul", var(3), num(2 * s.w * P)), var(0))), num(s.c)), num(s.shift - B))
    body = let(comp(search(s.cdt(), 0, s.K - 1), coins(B)), let(coins(1), let(coins(s.a), let(E, let(x,
               ite(comp(RUN, var(0)), ite(comp(RUN, var(0)), accept, refuse), refuse))))))
    return comp(comp(var(1), ("loop", body)), pair(num(TRIES), ID))


def pick(lo, hi):
    m = (lo + hi) // 2
    return comp(tries(all_[lo]), SND) if lo == hi else ite(op("sub", FST, num(m)), pick(m + 1, hi), pick(lo, m))


sign, mag = var(1), rest(2)
r0 = ite(sign, op("mod", mag, num(P)), op("mod", op("sub", num(P), op("mod", mag, num(P))), num(P)))
c0 = ite(sign, op("sub", num(OFF), op("div", mag, num(P))), op("add", num(OFF), op("div", op("add", mag, num(P - 1)), num(P))))
signed = ite(op("sub", num(OFF), ID), pair(num(1), op("sub", num(OFF), ID)), pair(num(0), op("sub", ID, num(OFF))))
CODE = comp(signed, comp(pick(0, 134), pair(FST, pair(r0, pair(c0, num(0))))))
code = lambda z: (int(z < 0), abs(z))


class Full:
    """Coins that fill each try: the last strip, the largest j, a run of 58 that passes and one of 60 that refuses."""
    def __init__(self, s, left, u):
        E = (s.w - 1) * P + (P - -u % P if left else -u % P)
        top = (E * (2 * (s.K - 1) * s.w * P + E) * s.c >> (s.shift - B)) - 1
        self.n, self.coins = -1, [2 ** B - 1, left, s.w - 1] + [top - k for k in range(58)] + [2 ** B - 1] + [top - k for k in range(60)]

    def getrandbits(self, b):
        self.n += 1
        return self.coins[self.n % len(self.coins)]


rng, differ = random.Random(1), 0
for n in range(4000):
    i, u = rng.randrange(135), rng.choice([rng.randrange(1 - 2 ** 80, 2 ** 80), rng.randrange(-3 * P, 3 * P), P * rng.randrange(-5, 5)])
    differ += code(all_[i].draw(u, random.Random(n))[0]) != run(CODE, (i, code(u)), random.Random(n))[0]
text, pad = length(CODE), True
full = [run(CODE, (i, code(u)), Full(s, left, u))[1] for i, s in enumerate(all_) for left in (0, 1) for u in (2 ** 80 - 1, 1 - 2 ** 80)]
print("as code of the machine: 2^%.2f symbols; %d of 4,000 draws differ on the same coins; with all tries and runs full, 2^%.2f to 2^%.2f steps"
      % (log2(text), differ, log2(min(full)), log2(max(full))))
