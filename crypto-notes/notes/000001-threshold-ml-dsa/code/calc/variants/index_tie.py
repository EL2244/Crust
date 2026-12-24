#!/usr/bin/env python3
# The relations of the tie to Z_q and the order of the key check in Nunatak on oblivious transfer (steps 6 and 7 of a batch).
# Run: python3 index_tie.py   (standard library, a few seconds)
import math, random
from fractions import Fraction

q, beta, omega, tau = 8380417, 196, 55, 49
ROWS = {'H left alone': ((2, 17, 14), (3, 17, 14), (5, 18, 15), (7, 19, 16), (17, 20, 16)),
        'H programmed': ((2, 15, 14), (3, 16, 15), (5, 18, 16), (7, 20, 17), (17, 20, 19))}
weight = lambda i, B: 2**(i + 23 - B) - (2**(i + 13 - B) if i >= B - 13 else 0) + (2**(i - B) if i >= B else 0)
window = lambda T, B: ((T - 1) * (-(-q // 2**B) + 4) + 2) // 2 + 1          # epsilon of Lemma 1

def small(B, top):
    """the error of the weights, and the larger side of the relation modulo 2^top, with the least number of bits for its quotient"""
    m, e = 2**top, [Fraction(2**i * q, 2**B) - weight(i, B) for i in range(B + top)]
    left = sum(weight(i, B) % m for i in range(B + top)) + 2**(23 - B) + 2 * m
    right = 2 * (m - 1) + m * (2**(left // m).bit_length() - 1)
    return max(sum(x for x in e if x > 0), -sum(x for x in e if x < 0)), max(left, right)

def movable(B):
    """share of the pairs (index, pad) for which number + 2^(B+4) wrap = index + 2^B pad has a false solution modulo q"""
    hi, n = 2**(B + 5), 0
    for pad in range(16):
        lo, up = pad * 2**B, pad * 2**B + 2**(B + 4)          # the right side runs over [lo, up)
        a, b = max(0, min(up, hi - q) - lo), max(0, up - max(lo, q))
        n += a + b - max(0, min(up, hi - q) - max(lo, q))
    return Fraction(n, 2**(B + 8))

print("1. The printed precisions; q is 2^%.3f" % math.log2(q))
for form, rows in ROWS.items():
    print('   ' + form)
    for T, B, B2 in rows:
        (e1, s1), (e2, s2) = small(B, 3), small(B2, 4)
        assert all(weight(i, b) == 2**(i - b) * q for b, t in ((B, 3), (B2, 4)) for i in range(b, b + t))
        print("      T = %d, B = %d, B' = %d: weights err by under 1: %s; small relations under %d; one relation on all bits has sides under 2^%d, and a share %s of the indices can move"
              % (T, B, B2, e1 < 1 and e2 < 1, max(s1, s2) + 1, B2 + 5, movable(B2)))
print("   B' = 18: share %s, the indices under %d with pad 0" % (movable(18), 2**23 - q))

def low(B, weight=weight):
    """the least and the largest low part over all X; the top bits have weights 2^(i - B) q, so X below q suffices"""
    sums = [0]
    for i in range(B): sums += [x + weight(i, B) for x in sums]
    first = lambda I: -(-I * q >> B)          # the least X with index I
    return min(first(I) - x for I, x in enumerate(sums)), max(first(I + 1) - 1 - x for I, x in enumerate(sums))
used = sorted({b for rows in ROWS.values() for row in rows for b in row[1:]})
ends = {B: low(B) for B in used}
print('   the low part of an honest index, over all X: %s; each from 0 to 2^(23 - B): %s'
      % (', '.join('%d to %d at B = %d' % (*ends[B], B) for B in used), 'pass' if all(ends[B] == (0, 2**(23 - B)) for B in used) else 'FAIL'))
print('   control, weights 2^(i + 23 - B) alone: %d to %d at B = 14' % low(14, lambda i, B: 2**(i + 23 - B)))

print('2. The relation on the top four bits, all 8,192 cases modulo q')
ok = [(n, w, i, z) for n in range(16) for w in range(2) for i in range(16) for z in range(16) if (n + 16 * w - i - z) % q == 0]
print('   solutions: %d, one for each pair (top of the index, pad): %s; all true: %s'
      % (len(ok), len({(i, z) for n, w, i, z in ok}) == len(ok) == 256, all(n == (i + z) % 16 for n, w, i, z in ok)))

def lie(B, index, pad):
    """a false number that meets the one relation modulo q, or None"""
    right = index + 2**B * pad
    for left in (right + q, right - q):
        if 0 <= left < 2**(B + 5): return left % 2**(B + 4)
rnd = random.Random(1)
for B in (17, 19):
    moves = set(); passed = top = 0
    for _ in range(3072):
        index, pad = rnd.randrange(2**(B + 4)), rnd.randrange(16)
        n = lie(B, index, pad)
        if n is None: continue
        passed += 1; d = (n - index - 2**B * pad) % 2**(B + 4); moves.add(min(d, 2**(B + 4) - d))
        top += n % 2**B == index % 2**B
    print("   control, one relation at B' = %d: %d of 3072 indices move, by %s cells; %d of these keep the low bits" % (B, passed, sorted(moves), top))
print("   8,191 cells at B' = 19 are %d values, q/64 is %d, and epsilon' at T = 17 is %d" % (8191 * q // 2**19, q // 64, window(17, 19)))

def passes(T, B, B2):
    """chance that an attempt passes steps 2 and 3 in the programmed form, as in ot_rounds.py"""
    tail = lambda x: 0.5 * math.erfc(x / math.sqrt(2))
    eps, eps2, g2, n = window(T, B), window(T, B2), (q - 1) // 32, 4000
    s, half = math.sqrt(tau * 2**26 / 12), (q / 2 - eps2 - 16 * beta) / 16
    p = sum(tail((g2 - x) / s) + tail((g2 + x) / s) for x in (half * (2 * (i + 0.5) / n - 1) for i in range(n))) / n
    hints = sum(math.comb(1536, k) * p**k * (1 - p)**(1536 - k) for k in range(omega + 1))
    return (1 - 2 * (eps2 + 16 * beta) / q)**1536 * hints * (1 - 2 * (eps + 8 * beta) / q)**1280
print("3. T = 17, H programmed, B = 20: an attempt passes with %.3f at B' = 19 and with %.3f at B' = 17" % (passes(17, 20, 19), passes(17, 20, 17)))

# Step 7 with an ideal product, over F_q in place of its extension of degree 9, on a share of 20 values.
def step7(false, rush):
    d = lambda n=None: rnd.randrange(q) if n is None else [rnd.randrange(q) for _ in range(n)]
    dot = lambda x, y: sum(a * b for a, b in zip(x, y)) % q
    s, pad, delta, keys, kpad = d(20), d(), d(), d(20), d()
    macs, mpad = [(k + delta * x) % q for k, x in zip(keys, s)], (kpad + delta * pad) % q
    nu, chi = d(), d(20)
    held = d(20) if false else s                                  # the matrix holds this share and pad + nu
    sent = (nu + dot(chi, held) - dot(chi, s)) % q if rush else nu          # the value on which the corrections are made
    zh = d(); zj = (delta * sent - zh) % q
    y = (dot(chi, held) + pad + nu) % q
    return (dot(chi, macs) + mpad + zj) % q == (dot(chi, keys) + kpad - zh + delta * y) % q
print('4. Step 7 in a toy, 200 runs each')
for name, false, rush in (('true share', False, False), ('false share, corrections before the coin', True, False), ('false share, corrections after the coin', True, True)):
    print('   %s: %d pass' % (name, sum(step7(false, rush) for _ in range(200))))
