#!/usr/bin/env python3
# Key generation on oblivious transfer (proofs/nunatak-ot-keys.md): the terms of its error bound, and both circuits run in the clear.
# The second circuit is the root of section 4 of proofs/nunatak-ot.md.
# Run: python3 ot_keygen_costs.py   (standard library, under a minute)
import math
from fractions import Fraction

ceil = lambda a, b: -(-a // b)
check = lambda text, good: print('%s: %s' % (text, 'pass' if good else 'FAIL'))
q, PLACES = 8380417, 2816
lg = math.log2

def adders(parties, bits):
    """the gates of a tree of ripple adders over the integers, as (count, group, first owners, second owners); and the width of the sum"""
    if len(parties) == 1: return [], bits
    left, right = parties[:len(parties) // 2], parties[len(parties) // 2:]
    (a, wa), (b, wb) = adders(left, bits), adders(right, bits)
    need = (len(parties) * (2**bits - 1)).bit_length()
    return a + b + [(1, parties, left, right), (need - 2, parties, parties, parties)], need

def program(T, bits, old):
    """gates, early rows, late rows and output rows, with the number of groups of slots in stage 1"""
    D = tuple(range(T)); left, right = D[:T // 2], D[T // 2:]
    out = (T * (2**bits - 1) + 15).bit_length()
    if old:      # a carry-save step on both halves and 15 - v, then an addition whose bits open, with no gate at place 0
        (a, wa), (b, wb) = adders(left, bits), adders(right, bits)
        root = [(4, D, D, D), (wa - 4, D, left, right), (wa - 1, D, D, D), (wb - wa, D, right, D), (out - 1 - wb, D, D, ())]
        return a + b + [(3, D, D, D)] + root, 4 + bits, 0, 1 + out, 1
    a, w = adders(D, bits)
    return a + [(6, D, D, D), (4, D, D, D), (out - 5, D, D, ())], 8 + bits, 4, 2 + out, 2

points = lambda bits: len(range(0, 2**bits, 9)) + ((2**bits - 1) % 9 > 0)      # the multiples of nine and the last value

print('1. Terms')
n = 2 * 7 * ceil(PLACES, 7)
tail = sum(Fraction(math.comb(n, k) * 9**k * 7**(n - k), 16**n) for k in range(PLACES))
print('   %d slots keep fewer than 2,816 with chance 2^%.1f' % (n, lg(tail.numerator) - lg(tail.denominator)))
W = 2**20; meets = lambda last: all(any(0 <= S < W and (S % 9 == 0 or S == last) for S in range(y, y + 9)) for y in range(-8, W))
check('   each nine values from y on hold a multiple of nine or 2^20 - 1, and these points number (2^20 + 14)/9', meets(W - 1) and 9 * points(20) == W + 14)
print('   control, the multiples of nine alone: %s' % ('FAIL' if meets(-1) else 'differs'))
check('   the factor (1 + 14 * 2^-20)^2816 is 2^%.4f, under 2^0.055' % (PLACES * lg(1 + 14 / W)), PLACES * lg(1 + 14 / W) < 0.055)
check('   keys of 18 and 27 digits: 2^%.2f and 2^%.2f' % (-6 * lg(256 * 256 * 127), -9 * lg(256 * 256 * 127)), 6 * lg(256 * 256 * 127) > 137.9 and 9 * lg(256 * 256 * 127) > 206.8)
worst = max(lg((27 + max(c * (N - c) for c in range(N)) * (27 * 27 + math.comb(27, 2))) / N**2) - 7 * lg(q) for N in range(2, 256))
check('   columns that meet under the weights: N^2 2^%.2f, under N^2 2^-152.8' % worst, worst < -152.8)
run = lambda N: 2**-126.4 + 2**-137.9 + N * N * 2**-152.8 + N * 2**-206.8
print('   all terms of a run at N = 25, with 2^-126.4 for the batch: 2^%.2f' % lg(run(25)))
calls = lambda T, N: math.comb(N, 2) + N * (N - 1) + 2 * T * (T - 1)
check('   calls of a run stay within 3.5 N (N - 1)', all(calls(T, N) <= 3.5 * N * (N - 1) for N in range(2, 60) for T in range(2, N + 1)))
print('   links of a run at 17 of 25: %d set-ups, %d calls; statistical terms 2^%.1f, Q_h 2^%.1f, and 2^%.1f uses of each term of MLWE'
      % (300, calls(17, 25), lg(300 * 2**-125 + calls(17, 25) * 1.5 * 2**-128), lg(300) - 248.9, lg(300 * 256)))
check('   g stays under 2^25 at T = 17 and under 2^26 at T = 40', (17 * (W - 1) + 15).bit_length() == 25 and (40 * (W - 1) + 15).bit_length() == 26)

print('2. The circuit in the clear, gate by gate')
import random
bit = lambda x, i: x >> i & 1
def add(a, b, width):
    out = carry = 0
    for i in range(width):
        x, y = bit(a, i), bit(b, i)
        out |= (x ^ y ^ carry) << i
        carry ^= (x ^ carry) & (y ^ carry)
    return out
def tree_sum(S): return S[0] if len(S) == 1 else add(tree_sum(S[:len(S) // 2]), tree_sum(S[len(S) // 2:]), (len(S) * (W - 1)).bit_length())
def opened(S, v, public=True):
    s, out, carry = tree_sum(S), 0, 0
    for i in range((len(S) * (W - 1) + 15).bit_length()):
        x, y = bit(s, i), 1 - bit(v, i) if i < 4 else 0
        o = x ^ y ^ carry
        out |= o << i
        carry = carry ^ (x ^ carry) & (y ^ carry) if i < 4 else carry & (1 - o) if public else 0
    return out
check('   the three gates give [v < 9] for all 16 values', all(1 ^ bit(v, 3) ^ (bit(v, 3) & 1 - bit(v, 2)) & (1 - bit(v, 1) & 1 - bit(v, 0)) == (v < 9) for v in range(16)))
rnd = random.Random(1)
cases = [([rnd.choice((0, W - 1, rnd.randrange(W))) for _ in range(T)], v) for T in (2, 3, 5, 7, 16, 17, 33, 40) for v in range(16) for _ in range(40)]
check('   both chains give the sum of the S_j plus 15 - v over the integers, in %d cases with ends of the range' % len(cases), all(opened(S, v) == sum(S) + 15 - v for S, v in cases))
print('   control, no carry of the second chain from place 4 on: %s' % ('differs' if any(opened(S, v, False) != sum(S) + 15 - v for S, v in cases) else 'FAIL'))
def saved(S, v, low=4):
    """the root of section 4: the opened sum, and the owners of both operands of each gate. A wire is a bit with its owners, and a wire with no owner is public."""
    D = tuple(range(len(S))); halves = D[:len(S) // 2], D[len(S) // 2:]
    gates = []
    xor = lambda *ws: (sum(w[0] for w in ws) % 2, tuple(sorted(set().union(*(w[1] for w in ws)))))
    def gate(x, y):
        if not x[1] and not y[1]: return x[0] & y[0], ()
        gates.append((x[1] or y[1], y[1] if x[1] else ()))
        return x[0] & y[0], D
    wire = lambda h, i: (bit(tree_sum([S[j] for j in h]), i), h if i < adders(h, 20)[1] else ())
    out, carries, carry, width = 0, (0, ()), (0, ()), (len(S) * (W - 1) + 15).bit_length()
    for i in range(width):
        l, r, w = wire(halves[0], i), wire(halves[1], i), (1 - bit(v, i), D) if i < 4 else (0, ())
        p = xor(l, r, w); o = xor(p, carries, carry)[0]
        out |= o << i
        if 0 < i < width - 1: carry = xor(gate(xor(p, (1 - o, ())), xor(carries, (1 - o, ()))), (1 - o, ()))
        carries = xor(l, gate(xor(l, r), xor(l, w))) if i < low else gate(l, r) if l[1] else (0, ())
    return out, sorted(gates)
listed = lambda T: sorted((a, b) for c, _, a, b in program(T, 20, True)[0][-5:] for _ in range(c))
check('   the root of section 4 gives the same sums, with the gates and owners that program() lists', all(saved(S, v) == (sum(S) + 15 - v, listed(len(S))) for S, v in cases))
print('   control, a product of left and right alone from place 3 on: %s' % ('differs' if any(saved(S, v, 3)[0] != sum(S) + 15 - v for S, v in cases) else 'FAIL'))
