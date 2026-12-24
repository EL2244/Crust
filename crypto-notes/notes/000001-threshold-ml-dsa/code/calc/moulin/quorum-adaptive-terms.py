#!/usr/bin/env python3
"""Error terms of the theorems in proofs/moulin-quorum-adaptive.md.

Run:  python3 quorum-adaptive-terms.py

Each term is copied from its Lean statement: lean/Adaptive/Stmt, Side, Many, Guess, Priced and lean/Moulin/Stmt, QStmt under
machine/quorum-65 and quorum-87, and lean/Adaptive/Cca under machine/shared/quorum. The advantages against MLWE, SelfTargetMSIS, MSIS and ML-KEM, and the failure rate of
ML-KEM, are set to zero. Logarithms are binary; whole ones are rounded up, those with a decimal to the nearest."""
from fractions import Fraction as F
from math import ceil, comb, log2

two = lambda e: F(2) ** e
lg = lambda x: log2(F(x).numerator) - log2(F(x).denominator)
up = lambda x: "trivial" if x >= 1 else str(ceil(lg(x)))
K = F(21, 20)
SET = {65: (195, 209, 384), 87: (259, 242, 512)}   # exponents: rejection, equal challenges in a list, collision on the mark
sets = lambda N, f: sum(comb(N, j) for j in range(f + 1))
def sigma(q, n): return q*(n + 1)*two(-321) + (n + 1)**2*two(-300) + q*q*two(-512)
def alpha(q): return two(-258) + q*two(-407)
def check(u, v): return u*(v + two(110))*two(-384)
def delta(y, q, n, c): return two(-278) + 65*q*two(-262) + 6*q*q*two(-512) + (c*(c + two(8)*n) + n*q*two(-239))*y
def delta_a(y, q, n, c): return two(-278) + 17*q*two(-259) + 85*q*q*two(-512) + (c*(c + two(10)*n) + q*q*two(-253))*y
def sigma_q(s, q, n): return q**3*two(-509) + n*two(-196) + n*q*two(-259) + (n + 1)*((s + 1)**2*two(-312) + q*two(-319)) + (n + 1)**2*two(-299)
def delta_q(y, s, q, n, c): return two(-278) + 9*s*q*two(-250) + q*q*two(-269) + q**3*two(-500) + (c*(c + two(9)*n) + n*q*two(-236))*y

k = r = g = two(10); c = k*r; y = two(-255); v = two(127)
print("k = r = g = 2^10, gamma = 2^-255, u = n, nu = 2^127")
print("set, log q_H, log n | static forgery | Theorem 1, its check term | consistency, shares | 4(b) adds, 4(c) | Proposition 2 adds, static hybrid adds | bits lost: to Theorem 1, to IND-CCA, static hybrid")
for level, (e, m, h) in SET.items():
    for a, b in [(64, 40), (64, 59), (128, 40), (128, 59)]:
        qh, n = two(a), two(b); s = qh + two(33)*(n + 1); q = qh + two(34)*(n + 1)
        static = K*(g*(two(-e) + sigma(s, n)) + delta(y, s, n, c))
        one = K*(g*(two(-e) + sigma(q, n)) + check(n, v) + delta_a(y, q, n, c))
        sure = K*(g*alpha(q) + check(n, v) + delta_a(y, q, n, c))
        hidden = one + K*(g*alpha(q) + check(n, v))
        twin = K*(g*(q*q*two(-h) + sigma(q, n)) + check(n, v) + delta_a(y, q, n, c))
        cca = K*c*(2*two(9)*n*y + q*two(-256))
        hyb = K*c*(r + two(9)*n)*y   # the hybrid of the static proof, section 2 there
        print(level, a, b, "|", up(static), "|", up(one), up(K*check(n, v)), "|", up(sure), up(hidden), "|", up(K*g*n*two(-m)), up(twin), "|", up(cca), up(hyb),
              "|", *[f"{lg(x):.1f}" for x in (one/static, (one + cca)/one, (static + hyb)/static)])
print("the check, nobody corrupt at the start: N, f, log nu | 1.05 chi at u = 1, 2^40, 2^59 | log binom(2f + 1, f)")
SIZES = [(5, 1), (25, 8), (100, 33), (128, 42), (128, 63)]
for N, f in SIZES:
    print(N, f, f"{lg(sets(N, f)):.1f}", "|", *[up(K*check(u, sets(N, f))) for u in (1, two(40), two(59))], "|", f"{lg(comb(2*f + 1, f)):.1f}")
assert all(K*check(two(b), v) < (two(34)*(two(b) + 1))*two(-290) for b in range(60))
print("at u = n the check term is below qhat 2^-290")
print("last term of Proposition 2 for one key generation, k = r = N: N, log of 1.05 k r 2^-256")
for N in (5, 25, 100, 128): print(N, up(K*N*N*two(-256)))
print("the guess, q_H = 2^64, n = 2^40: set, N, f | classical terms for j = 1, 2, 4 committees | quantum terms")
qh, n = two(64), two(40); q1 = qh + two(31)*n
for level, (e, m, h) in SET.items():
    s = q1 + two(33)*(n + 1); w = q1 + two(32)*(n + 1)
    cl = K*(g*(two(-e) + sigma(s, n)) + delta(y, s, n, c))
    qu = K*(K*g*2*two(-e) + g*sigma_q(q1, w, n) + delta_q(y, q1, w, n, c))
    print(level, "one choice |", up(cl), "|", up(qu))
    for N, f in SIZES[:4]:
        print(level, N, f, "|", *[up(cl*sets(N, f)**j) for j in (1, 2, 4)], "|", *[up(qu*sets(N, f)**j) for j in (1, 2, 4)])
print("honest calls of a lattice solver for each call, on tables: 2j + 6 at j = 8, 16, 126:", *[2*j + 6 for j in (8, 16, 126)],
      "| log of all calls at n = 2^59:", up(F(1, 258*2**59)).lstrip("-"), "to", ceil(lg(258*two(59))))
print("signatures on one approval at each party, floor((N - f) / (T - f)): T, N, f")
for T, N, f in [(3, 5, 1), (17, 25, 8), (9, 25, 8), (67, 100, 33)]: print(T, N, f, (N - f)//(T - f), "2T - N > f" if 2*T - N > f else "2T - N <= f")
print("the same at 17 of 25 with e = 8 parties whose clones approve again, floor((N - f - e) / (T - f - e)):", (25 - 16)//(17 - 16))
print("decapsulations 2^9 n pass 2^64 from log n =", 64 - 9, "| corruptions in 32 committees at f = 8:", 32*8)
print("a check of error 2^-249 (chained Moulin), paid for each set, u nu 2^-249 at u = 2^40: (N, f) = (25, 8), (100, 33), (128, 63) |",
      *[up(two(40)*sets(N, f)*two(-249)) for N, f in [(25, 8), (100, 33), (128, 63)]])
