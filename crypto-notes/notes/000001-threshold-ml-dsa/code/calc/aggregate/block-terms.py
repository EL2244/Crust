#!/usr/bin/env python3
"""The figures of proofs/aggregate-blocks.md: where values stand in the blocks of SHA-512, the constants of its
lemmas, and how much precomputation each bound bears.

Command: python3 block-terms.py
Logarithms are to base 2. Target, prices and counts are those of code/calc/security/recursion-advice.py: the terms
that precomputation adds must stay under an eighth of max(2^-50, U 2^-c) + g 2^-145 for all g up to 2^143. A call is
one compression, at 2^17.2 gates, and honest parties make 2^85 calls and draw 2^54 salts. Part E also counts what a
factor adds to the terms that stand with no precomputation, and part F takes the line of AES-192."""
from fractions import Fraction
from math import ceil, e, exp, log, log2

CALL, CALL_IN, HONEST, DRAWN, LATTICE, FORGE = 17.2, 16.2, 85.0, 54.0, 310.8, 203.8
US = (12, 20, 28)


def add(*xs):
    top = max(xs)
    return top + log2(sum(2 ** (x - top) for x in xs))


def calls(g, price=CALL):
    return add(HONEST, g - price)


def bears(terms, U, c, top=143):
    grid = [x / 4 for x in range(4 * 40, 4 * top + 1)]
    ok = lambda x: all(add(*[t(x, g, U) for t in terms]) <= add(max(-50.0, U - c), g - top - 2) - 3 for g in grid)
    if not ok(0.0):
        return None
    lo, hi = 0.0, 500.0
    for _ in range(18):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if ok(mid) else (lo, mid)
    return lo


def row(name, terms, c=67, top=143):
    at = {U: bears(terms, U, c, top) for U in (1, 11, 12, 17, 20, 28)}
    out, every = [at[U] for U in US], list(at.values())
    least = None if None in every else min(every)
    print('  %-72s %s' % (name, ' '.join('%6s' % ('none' if x is None else '%.2f' % x) for x in out + [least])))
    return least


def blocks(body_bytes):
    """Blocks after the first: head, body, the byte 0x80 and 16 bytes of length."""
    return ceil((8 + body_bytes + 17) / 128)


print('A. The framing')
longest, L = 1 + blocks(1952 * 1024), blocks(64 * 16384)
streams = [ceil(57936 / 64), ceil(51600 / 64), ceil(8 * 5474 / 64)]
print('  blocks of the longest call on keys: %d; blocks after the first of a call for a salt on 16,384 keys, more than a list of two layers holds: %d' % (longest, L))
print('  blocks of a stream (module, ring, flat): %d, %d, %d; cells of all flat streams: 2^%.2f' % (*streams, log2(1 + streams[2] * 2 ** 64)))
assert longest == 15618 and L == 8193 and 1 + streams[2] * 2 ** 64 < 2 ** 74
print('  offsets of tr in the calls for a name or a salt:', sorted({(1 + 8 * i) % 16 for i in range(16384)}))
cut = [b for b in range(1, 257) if (3 + b) % 16 > 8]
print('  words of bitmap, modulo 16, at which the call for st cuts kd or the name:', sorted({b % 16 for b in cut}))
for b in cut[:7]:
    o = (3 + b) % 16
    print('    %d to %d keys: offset %d, %d and %d bits' % (64 * b - 63, 64 * b, o, 64 * (16 - o), 64 * (o - 8)))

print('B. Constants')
repeat = e * 1.001 / 2
t = 1 / (64 * L)
step, const = (exp(t) - 1) / (t * (1 - t)), log(2) / (t * t * (1 - t))
whole = step ** (L - 1)
levels = 1.924 * whole * ((L - 1) * const + L)
print('  repeats: %.4f J Q^2 2^-512; levels: factor %.5f over %d steps, with the first %.4f; constant 2^%.2f' % (repeat, whole, L - 1, 1.924 * whole, log2(levels)))
print('  2^(1/16) = %.4f; times 1.971 = %.4f' % (2 ** (1 / 16), 1.971 * 2 ** (1 / 16)))
assert repeat < 1.37 and whole < 1.024 and 1.924 * 1.024 < 1.971 and log2(levels) < 51.5
assert all(sum(3 * i - 2 for i in range(1, q + 1)) <= Fraction(3, 2) * q * q for q in range(1, 200))
for j in (1, 2, 5, 100):
    assert 2 * j + j * 2 ** -10 <= 2.001 * j and 20 * j + 7 * (j - 1) * j + 5 + 1.37 * j <= 7 * j * j + 15 * j + 5
print('  calls at which 1.5 Q^2 2^-512 reaches one half: 2^%.1f' % ((511 - log2(1.5)) / 2))

sq = lambda g: 2 * calls(g)
seeds = lambda phi=0.0: lambda m, g, U: phi + U + 1 + add(m, 0) + calls(g) - 256
inner = lambda phi, salts: lambda m, g, U: phi + U + log2(2 * e) + m + add(1 + 2 * calls(g, CALL_IN) - 507, salts(g) - 443)
# the flat forms at J = r m
keys = lambda ent=256, r=1: lambda m, g, U: 1 / r + log2(2.001 * r) + m + U + calls(g) - ent
cut_at = lambda r: lambda m, g, U: 1 / r + add(log2(7 * r * r) + 2 * m, log2(15 * r) + m, log2(5)) + sq(g) - 512
uncut_at = lambda r: lambda m, g, U: 1 / r + add(log2(7.37 * r) + m, log2(5)) + sq(g) - 512
cuts, uncut = cut_at(1), uncut_at(1)
R, PHI = 1 / 16, log2(1.971)
drawn = [lambda m, g, U: R + 4 + m + DRAWN + calls(g) - 448, lambda m, g, U: R + add(log2(6 * 16) + m, log2(5)) + sq(g) - 512]
hashed = [lambda m, g, U: 51.5 + m + sq(g) - 512, lambda m, g, U: PHI + R + 4 + m + sq(g) - 448,
          lambda m, g, U: PHI + R + add(log2(4 * 16) + m, log2(3)) + sq(g) - 512]
source = [lambda m, g, U: log2(10.68) + m + U + calls(g) - 256, lambda m, g, U: PHI + R + 65 + U - 256]

print('C. Largest advice m, log2 bits, at U = 2^12, 2^20, 2^28, and the least over U up to 2^28')
lst = row('plain list, the generic term for seeds', [seeds()])
f1 = row('whole flat forms at category 1', [keys(), uncut, seeds()])
f3 = row('flat forms at category 3 and registered flat', [keys(), cuts, seeds()])
d2 = row('two layers, drawn salts', drawn + [seeds(), inner(0.0, lambda g: DRAWN)])
h2 = row('two layers, hashed salts', source + hashed + [seeds(PHI), inner(PHI, calls)])
print(' the terms on chains, names and salts alone')
row('no value cut, flat', [uncut])
row('values cut', [cuts])
row('drawn salts', drawn)
row('hashed salts', hashed)
row('hashed salts, the levels alone', hashed[:1])
none = row('control: keys with no entropy', [keys(0)])
assert none is None and 94 < f3 <= f1 < lst and 96 < d2 <= lst and 93 < h2 < 94

print('D. Largest count of offline calls Q0, log2, at U = 2^12, 2^20, 2^28, and the least over U up to 2^28')
lin = lambda k: lambda x, g, U: k + x + U - 256
off = lambda bits, n=0.0: lambda x, g, U: n + x + calls(g) - bits
hop = lambda k: lambda x, g, U: k(U) + x + CALL - LATTICE
step1 = lambda x, g, U: log2(1.5) + x + add(x, 1 + calls(g)) - 512
W = log2(1008)
game = lambda k, salts: lambda x, g, U: k(U) + x + add(salts(g) - 443, 1 + calls(g, CALL_IN) - 507)  # Lemma 5.3
table = [lambda x, g, U: W + log2(2 ** 24 + 3) - 448 + x, game(lambda U: W, calls)]
N = lambda x: add(x, 74)
K = lambda x: log2(1.001) + 2 * N(x) - 513
own = row('the step to blocks alone, 1.5 Q0 (Q0 + 2Q) 2^-512', [step1])
a = row('flat, held keys', [lin(0), off(512, 1), lin(0), step1])
b = row('registered flat', [lambda x, g, U: U + add(1 + N(x), 64 + K(x)) - 256, lin(0),
                            lambda x, g, U: calls(g) + add(log2(20) + N(x), log2(7) + K(x) + N(x)) - 512])
c = row('two layers, hashed salts', [lin(1), off(443), off(512, log2(3)), lin(0), hop(lambda U: U + 1), step1, game(lambda U: U, calls)])
d = row('two layers, drawn salts', [lambda x, g, U: DRAWN - 443 + x, off(512, log2(3)), lin(0), hop(lambda U: U + 1), step1,
                                    game(lambda U: U, lambda g: DRAWN)])
u = row('unregistered keys', [lin(1), off(443, log2(5)), lin(W), hop(lambda U: W), step1] + table, 61)
assert own > 229 and a > 184.99 and b > 184 and c > 184 and d > 185.99 and u > 182

print('E. Largest advice m if what the factors add to extraction and forgery counts too')
ext = lambda kappa, lam: lambda g: add(calls(g) - kappa, sq(g) - lam - 1)
more = lambda factor, base: lambda m, g, U: log2(factor - 1) + base(g)
small, large = ext(142, 256), ext(203, 384)
print('  extraction at 2^143 gates and digests of 256 bits: 2^%.2f, beside an eighth of the target, 2^-5.00' % small(143))
for r in (1, 2, 4):
    e1 = row('whole flat forms at category 1, J = %d m' % r, [keys(256, r), uncut_at(r), seeds(), more(2 ** (1 / r), small)])
    e2 = row('registered flat at category 1, J = %d m' % r, [keys(256, r), cut_at(r), seeds(), more(2 ** (1 / r), small)])
    if r == 2:
        assert e1 > 93 and e2 > 93
row('flat forms at category 3, J = m', [keys(), cuts, seeds(), more(2, large)])
e3 = row('two layers, drawn salts', drawn + [seeds(), inner(0.0, lambda g: DRAWN), more(2 ** R, small)])
e4 = row('two layers, hashed salts', source + hashed + [seeds(PHI), inner(PHI, calls), more(1.971 * 2 ** R, small),
                                                        lambda m, g, U: log2(0.971) + U + g - FORGE])
assert e3 > 96 and 90 < e4 < 92

print('F. Largest advice m on the target max(2^-50, U 2^-67) + g 2^-209, for all g up to 2^207')
row('plain list', [seeds()], top=207)
row('flat forms at category 3', [keys(), cuts, seeds()], top=207)
row('values cut, alone', [cuts], top=207)
