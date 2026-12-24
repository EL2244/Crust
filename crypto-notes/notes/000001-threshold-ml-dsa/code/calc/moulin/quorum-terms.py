#!/usr/bin/env python3
"""Error terms of the static theorems on Moulin on a quorum and on chained Moulin (proofs/moulin-quorum.md).

Run: python3 quorum-terms.py

Each term is copied from its Lean statement: lean/Moulin/Stmt, QStmt, Sound, Hidden, Heard, Priced and lean/SelfTarget/OneOracle,
PermStmt under machine/quorum-65, quorum-87, chained-65 and chained-44, where a folder has them, and
lean/Coordinator/Stage under machine/shared/quorum; the last lines take seedLoss from lean/Model/PG/Seed. The advantages against MLWE,
SelfTargetMSIS and ML-KEM are set to zero. Logarithms are binary and rounded up."""
from fractions import Fraction as F
from math import ceil, log2

two = lambda e: F(2) ** e
lg = lambda x: log2(F(x).numerator) - log2(F(x).denominator)
up = lambda x: "trivial" if x >= 1 else str(ceil(lg(x)))
K = F(21, 20)

# Moulin on a quorum: L, L_Q and the exponent of beta
QUORUM = {65: (F(153, 100), F(159, 100), 195), 87: (F(34, 25), F(141, 100), 259)}
def delta(y, q, n, c): return two(-278) + 65*q*two(-262) + 6*q*q*two(-512) + (c*(c + two(8)*n) + n*q*two(-239))*y
def sigma(q, n): return q*(n + 1)*two(-321) + (n + 1)**2*two(-300) + q*q*two(-512)
def alpha(q): return two(-258) + q*two(-407)
def sigma_q(s, q, n): return q**3*two(-509) + n*two(-196) + n*q*two(-259) + (n + 1)*((s + 1)**2*two(-312) + q*two(-319)) + (n + 1)**2*two(-299)
def delta_q(y, s, q, n, c): return two(-278) + 9*s*q*two(-250) + q*q*two(-269) + q**3*two(-500) + (c*(c + two(9)*n) + n*q*two(-236))*y

def quorum(level, qh, n, k, r, g, y):
    b = two(-QUORUM[level][2]); c = k*r
    a = qh + two(33)*(n + 1); w = qh + two(32)*(n + 1)
    forgery = K*(g*(b + sigma(a, n)) + delta(y, a, n, c))
    quantum = K*(K*g*2*b + g*sigma_q(qh, w, n) + delta_q(y, qh, w, n, c))
    consistent = K*(g*alpha(a) + delta(y, a, n, c))
    shares = forgery + K*(g*alpha(a) + n*two(-384))
    dispute = K*delta(y, qh + two(33)*(n + 3), n + 2, c)
    m = min(n, two(58)); o = 2*qh + two(34)*(m + 129)
    output = K*(g*alpha(o) + delta(y, o, m + 128, c) + o*two(-256) + o*o*two(-512))
    return forgery, quantum, consistent, shares, dispute, output

# chained Moulin: the exponents of beta and of the first term of delta
CHAINED = {65: (195, 200), 44: (131, 278)}
def chained(form, qh, n, k, r, g, y):
    e, d = CHAINED[form]; b = two(-e); c = k*r
    a = qh + two(33)*(n + 1); w = qh + two(32)*(n + 1)
    dl = two(-d) + a*two(-252) + n*a*two(-362) + a*a*two(-505) + (c*(c + two(9)*n) + n*a*two(-237))*y
    sg = a*(n + 1)*two(-318) + (n + 1)**2*two(-300)
    dq = two(-d) + w*w*two(-245) + w**3*two(-372) + (c*(c + two(9)*n) + n*w*two(-236))*y
    sq = w**3*two(-509) + n*two(-196) + n*w*two(-259) + (n + 1)*w*w*two(-309) + (n + 1)**2*two(-299)
    return K*(g*(b + sg) + dl), K*(K*g*2*b + g*sq + dq), K*(g*two(-146) + dl)

k = r = g = two(10); y = two(-255)
print("k = r = g = 2^10, gamma = 2^-255")
print("Moulin on a quorum: set, log q_H, log n | forgery, quantum, consistency, shares, dispute, output (n at most 2^58)")
for level in QUORUM:
    for qh, n in [(64, 40), (64, 59), (96, 40), (128, 40), (128, 59), (192, 59)]:
        print(level, qh, n, "|", *map(up, quorum(level, two(qh), two(n), k, r, g, y)))
print("chained Moulin: set, log q_H, log n | forgery, quantum, consistency")
for level in CHAINED:
    for qh, n in [(64, 40), (64, 59), (96, 40), (120, 59)]:
        print(level, qh, n, "|", *map(up, chained(level, two(qh), two(n), k, r, g, y)))
for e0 in (40, 59):
    print(f"least log q_H at which the quantum terms reach 1, n = 2^{e0}:",
          *[(l, min(e for e in range(253) if quorum(l, two(e), two(e0), k, r, g, y)[1] >= 1)) for l in QUORUM])
print("factors on the lattice advantages for each unit of g: classical, quantum; with one oracle, on SelfTargetMSIS")
for level, one in [(65, F(51, 40)), (87, F(81, 40))]:
    L, LQ, _ = QUORUM[level]
    print(level, *[f"{ceil(100*x)/100:.2f}" for x in (K*L, K*K*LQ, K*L*one, K*K*LQ*one)], "| in bits", *[f"{ceil(100*lg(x))/100:.2f}" for x in (K*L, K*K*LQ, K*L*one, K*K*LQ*one)])
print("one try of key generation, g = N: N, f, floor(g / (N - f)), bits of g")
for N, f in [(5, 1), (25, 8), (100, 33), (128, 42)]:
    print(N, f, N // (N - f), f"{lg(N):.1f}")
print("quorum, overlap of two quorums, silent or false holders, cloned parties tolerated, at T = 17, f = 8, m = 25")
for cap in (17, 13, 9):
    nq = max(17, (25 + cap + 1) // 2); print(cap, nq, 2*nq - 25, 25 - nq, cap - 8 - 1)
P = 1944*8380417 + 1
print("bits of a late coin or key, ten values modulo P:", f"{10*lg(P):.1f}")
print("quantum solvers, 2 t^2 products at t = 9 qhat: log q_H, log n, log products")
for qh, n in [(64, 30), (64, 40), (64, 59), (96, 40)]:
    w = two(qh) + two(32)*(two(n) + 1); print(qh, n, ceil(lg(2*(9*w)**2)))
print("signatures within 2^59 moves if all N parties take part (4 calls a phase, 21 calls a batch of at most 24 phases): N, moves a signature at least, log signatures at most")
for N in (5, 25, 100, 128):
    m = N*(4 + F(21, 24)); print(N, float(m), f"{ceil(10*(59 - lg(m)))/10:.1f}")
print("the same with fewer moves, to the nearest: honest parties that are called, calls a phase, log signatures")
for N, calls in [(25, 3), (17, 4), (17, 3)]:
    print(N, calls, f"{59 - lg(N*(calls + F(21, 24))):.1f}")
print("seedLoss in five62 at 2^64 nonces (2^62 fours) and 2^64 other moves: form, log q_H, log of the term")
def seed_loss(form, qh, n=two(62), m=two(64)):
    a, b = qh + 384*m + 3, 8*m
    return ((a + 512*b + 1)*(n + 1)*two(-324 if form == "quorum" else -322) + (n + 1)**2*two(-306) + (a + 1024*b + 4)**2*two(-512)
            + ((a + 96*b + 2)*two(-437) if form == "quorum" else 0))
for form, qh in [("quorum", 64), ("quorum", 129), ("quorum", 225), ("quorum", 254), ("chained", 128)]:
    print(form, qh, f"{lg(seed_loss(form, two(qh))):.1f}")
a = two(129) + two(33)*(two(59) + 1)
print("sigma, and delta without its part in gamma, at 2^59 other moves and 2^129 queries:", f"{lg(sigma(a, two(59))):.1f}", f"{lg(delta(0, a, two(59), 0)):.1f}")
