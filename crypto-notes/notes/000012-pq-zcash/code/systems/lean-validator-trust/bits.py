#!/usr/bin/env python3
"""Bits of the bounds of Theorem 1 under the hypothesis Priced, generic values of the terms of Delta, and the payer's cost.

A bound gives b bits at probability p if it stays at or below p up to T = 2^b.
Usage: python3 bits.py"""
from fractions import Fraction as Q
from math import log2

N = 2 ** 140
wide = lambda T, R: T * (1 + R) / (Q(7071, 10000) * 2 ** 240)


def broken(T, load=110):
    return T / 2 ** 130 + 32 * (T + 1) ** 2 / 2 ** 256 + Q(1, 2 ** load) + T / (4 * N) + T / 2 ** 127 + wide(T, T / 4)


def theft(T, U):
    """Without Delta and the term for the matrix."""
    return T / 2 ** 125 + 128 * (T + U + 1) ** 2 / 2 ** 256 + Q(1, 2 ** 110) + 1025 * T / N + T / 2 ** 127 + wide(T, 1025 * T)


def delta(T, U):
    """The four terms if guessing a 256-bit key is the best attack. At most T/15 approvals; each has one tape key and 1,024 salts.
    The game for sigma reads at most T keys. 3U/2^128 is the distance between three blocks of a permutation and of a function."""
    P = T / 15
    return P * T / 2 ** 256, 2 * (T * T / 2 ** 256 + T * T / 2 ** 480), 1024 * P * T / 2 ** 256, U * T / 2 ** 256 + Q(3 * U, 2 ** 128)


def bits(f, p):
    lo, hi = 0.0, 140.0
    for _ in range(50):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(Q(2.0 ** mid)) <= p else (lo, mid)
    return lo


U = 2 ** 100
print('bits at 1/2 and at 2^-20, N = 2^140, U = 2^100')
for name, f in [('Broken', broken), ('Thf', lambda T: theft(T, U)),
                ('Thf or Broken', lambda T: theft(T, U) + broken(T)),
                ('Thf with the generic Delta', lambda T: theft(T, U) + sum(delta(T, U)))]:
    print(f'  {name:34} {bits(f, Q(1, 2)):7.2f} {bits(f, Q(1, 2 ** 20)):7.2f}')
print('Thf for one key at T = 2^114, 2^115 and 2^120:', *(f'{float(theft(Q(2 ** b), 1)):.4g}' for b in (114, 115, 120)))
assert theft(Q(2 ** 114), U) < Q(1, 2) and theft(Q(2 ** 115), 1) > 1  # the 120 bits of Broken do not carry over
print('with the term M U / 2^119')
for lu in (0, 30, 64):
    for name, M in [('M = 1', lambda T: 1), ('M = T', lambda T: T)]:
        f = lambda T: theft(T, 2 ** lu) + sum(delta(T, 2 ** lu)) + Q(M(T) * 2 ** lu) / 2 ** 119
        print(f'  U = 2^{lu:<3} {name:24} {bits(f, Q(1, 2)):7.2f} {bits(f, Q(1, 2 ** 20)):7.2f}')
T = Q(2.0 ** 120.2)
w, s = wide(T, T / 4), T / 2 ** 127
print(f'at T = 2^120.2: work 2^{log2(T * (1 + T / 4)):.1f}, wide {float(w):.3f}, short {float(s):.3f}, rest {float(broken(T, 120) - w - s):.3f}, '
      f'share of the hypotheses {float((w + s) / broken(T, 120)):.3f}')
T = Q(2.0 ** 114.2)
print('at T = 2^114.2, lg of the terms of Delta:', *(f'{log2(x):.1f}' for x in delta(T, U)), f'sum {log2(sum(delta(T, U))):.1f}')
hops = T / 15 + 2 * T + 1024 * T / 15 + U
print(f'  hybrid to one key: Delta <= 2^{log2(hops):.2f} eps + 2^{log2(2 * T * T / 2 ** 480 + Q(3 * U, 2 ** 128)):.1f}, '
      f'which is 2^{log2(hops / 2 ** 129):.1f} at eps = 2^-129')

full = lambda T, U: theft(T, U) + sum(delta(T, U)) + Q(U, 2 ** 119)
print('M = 1, with Delta and U / 2^119: bits at 2^-20 for Thf, and for Thf or Broken')
for lu in (90, 98, 99):
    print(f'  U = 2^{lu:<3} {bits(lambda T: full(T, 2 ** lu), Q(1, 2 ** 20)):8.3f} {bits(lambda T: full(T, 2 ** lu) + broken(T), Q(1, 2 ** 20)):8.3f}')
D = Q(2 ** 91)  # the finder's decoding, per run, on the longest chains
print(f'at T = 2^91: Broken 2^{log2(broken(D)):.1f}, Thf 2^{log2(theft(D, 1)):.1f}')
late = lambda T: 2 ** 30 * full(T, 1)
print(f'a victim guessed among 2^30 keys: {bits(late, Q(1, 2)):.2f} bits at 1/2, {bits(lambda t: late(t + D), Q(1, 2)):.2f} after the 2^91; '
      f'2^{log2(late(D)):.1f} at T = 2^91')

# The payer of Takes (Acceptance/WalletRows/HonestProver.lean) computes its messages by plain formulas. The table sizes be and NB are those
# of the wallet proof with 128 epochs (logged-design/chain/payment/test_Q.out).
be, NB = 5, 7
m3, nw = 4 * be + 1, 64 * NB - 8
sL = [0]
for n in range(13):
    sL.append(sL[-1] + (2 ** n + 1) ** 2)  # sL n squares sL (n - 1) by schoolbook
XL = lambda i: sum(sL[n] + (i % 2 ** n + 1) * (2 ** n + 1) for n in range(13) if i >> n & 1)
nvL = lambda k: sum(XL(i) + i + 1 for i in range(k))
m1 = nw * nvL(6496) + (nw - 8) * (nvL(640) + 640 * 6496)
print(f'payer: at least 2^{log2(m1):.1f} multiplications for one evaluation of m1, '
      f'2^{log2(512 * 32 * m3 * 1624 * nw * 64):.1f} table reads for one of message 2')
