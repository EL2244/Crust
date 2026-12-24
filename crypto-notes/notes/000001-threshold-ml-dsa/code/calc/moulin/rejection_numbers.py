#!/usr/bin/env python3
"""Numbers behind the rejection theorem of Moulin's nonce (proofs/moulin-rejection.md).

Command: python3 code/calc/moulin/rejection_numbers.py   (about a minute; needs mpmath)

It recomputes, outside Lean:
  1. the exact law of one entry t (14 signs, 7 bits), its variance and the variance of a coordinate;
  2. the coefficients d_k = rho^k E h_k(t/sigma) of the smoothed entry in orthonormal Hermite polynomials,
     rho^2 = 160/161, and checks them against the table of upper bounds on d_{2j}^2 that Lean uses;
  3. the weighted sums X(z) = sum_k d_k^2 z^k at Lean's grid;
  4. the L2 norms of the terms F_{1,k} of one source coordinate, for the degrees k = 4, ..., 24 that the
     gradient treats, against Lean's bounds n1;
  5. in exact rationals, the closing inequalities that give the three constants of the theorem
     (the factor per block s0, the factor per use sigma and the added term eps), with one control each.
The values of items 1 to 4 come from the weights of the entry alone. The bounds that items 2 to 4 meet and all constants of item 5
are Lean's, copied from Spec.lean and Close2Chk.lean in lean/Moulin/Proof/Nonce.
Lean checks items 2, 3 and 5 in its kernel; this script only repeats them for a reader.
"""
from fractions import Fraction as Fr
from itertools import product
import math
import mpmath as mp

mp.mp.dps = 60

M = [3619, -315, 3996, -16632, 12137, -2316, -488, 2319, -309, 406, -1354, -8323, -446, -3430]
V = [102, 745, 99, 3126, -2489, 877, 569, 242, 746, 718, 851, 1997, 727, 1440]
H = 11264
RHO2 = mp.mpf(160) / 161

# 1. the law of t = A + B n, 2A = <M, e>, 2B = <V, e>, n = number of set bits among 7
law = {}
binom7 = [math.comb(7, n) for n in range(8)]
for e in product((1, -1), repeat=14):
    a2 = sum(m * s for m, s in zip(M, e)); b2 = sum(v * s for v, s in zip(V, e))
    assert a2 % 2 == 0 and b2 % 2 == 0
    for n in range(8):
        t = a2 // 2 + (b2 // 2) * n
        law[t] = law.get(t, 0) + binom7[n]
total = 2 ** 21
assert sum(law.values()) == total
mean = Fr(sum(t * c for t, c in law.items()), total)
var = Fr(sum(t * t * c for t, c in law.items()), total)
print("entry: values", len(law), "max |t|", max(abs(t) for t in law), "mean", mean, "var", var, "=", float(var))
print("coordinate variance H var(t) =", H * var, "(the text: 472,433,829,120)")
assert H * var == 472433829120

# 2. Hermite coefficients d_k, k <= 80
K = 80
sig = mp.sqrt(mp.mpf(var.numerator) / var.denominator)
acc = [mp.mpf(0)] * (K + 1)
for t, c in law.items():
    x = mp.mpf(t) / sig
    h0, h1 = mp.mpf(1), x            # probabilists' He_0, He_1
    He = [h0, h1]
    for k in range(1, K):
        He.append(x * He[k] - k * He[k - 1])
    for k in range(K + 1):
        acc[k] += c * He[k]
d = [acc[k] / total / mp.sqrt(mp.factorial(k)) * RHO2 ** (mp.mpf(k) / 2) for k in range(K + 1)]
print("d_0 =", mp.nstr(d[0], 5), " d_2 =", mp.nstr(d[2], 3), " odd d_k vanish:", all(abs(d[k]) < mp.mpf(10) ** -40 for k in range(1, K + 1, 2)))
print("log2 |d_k| for k = 4, 6, ..., 16:", [round(float(mp.log(abs(d[k]), 2)), 2) for k in range(4, 17, 2)])

ub = [(0, 0), (0, 0), (13750849, 91), (14808182, 86), (10263770, 84), (11207163, 69), (14488985, 61), (8396227, 54), (8789754, 51), (13909135, 52), (16506306, 49), (10608577, 46), (12671723, 47), (9606867, 50), (8558925, 45), (12477182, 45), (15136026, 47), (8847723, 49), (8447095, 45), (12239618, 45), (13093444, 46), (14336389, 49), (13485603, 52), (14719111, 50), (8732220, 53), (12366004, 50), (10160053, 48), (15427629, 49), (15445148, 53), (15558698, 50), (14814012, 48), (15584331, 48), (8642023, 49), (10238527, 51), (10375092, 47), (12392353, 46), (15355498, 46), (11656940, 46), (10171775, 47), (12441370, 50), (14561936, 54)]
ok = all(d[2 * j] ** 2 <= mp.mpf(ub[j][0]) / 2 ** ub[j][1] for j in range(2, 41))
print("table of bounds on d_{2j}^2, 2 <= j <= 40, met:", ok)

# 3. X(z) at Lean's grid (only degrees <= 80 here; Lean bounds the tail by Mehler's sum)
zq = [Fr(1, 2), Fr(3, 5), Fr(7, 10), Fr(4, 5), Fr(17, 20), Fr(9, 10), Fr(93, 100), Fr(19, 20), Fr(97, 100), Fr(49, 50), Fr(99, 100), Fr(199, 200), Fr(499, 500), Fr(1)]
Xl = [(99158, 59), (99660, 54), (80678, 49), (115027, 45), (68215, 42), (82726, 40), (110213, 39), (110053, 38), (119586, 37), (94859, 36), (84081, 35), (122768, 35), (82535, 34), (106406, 34)]
for z, (m, e) in zip(zq, Xl):
    X = sum(d[k] ** 2 * (mp.mpf(z.numerator) / z.denominator) ** k for k in range(4, K + 1))
    print(f"  X({z}) over k <= 80 = 2^{float(mp.log(X, 2)):.2f}, Lean's bound 2^{math.log2(m) - e:.2f}, below: {X <= mp.mpf(m) / 2 ** e}")

# 4. For a flat mixer and uniform last signs, ||F_{1,k}||_2^2 = d_k^2 sum_{i,i'} E (sum_a eta_a U_ai U_ai')^k = H^2 d_k^2 m_k(H) / H^k,
#    where m_k(H) = E (sum of H uniform signs)^k. Lean bounds it through L2 with beta_{1,k} <= min(Khintchine, Tropp).
def sign_moment(n, k):
    return sum(math.comb(n, i) * (n - 2 * i) ** k for i in range(n + 1)) / mp.mpf(2) ** n
n1l = [(4, 40314, 48), (6, 39888, 51), (8, 52982, 56), (10, 35411, 53), (12, 40263, 54), (14, 47121, 56), (16, 39810, 59), (18, 44022, 64), (20, 44567, 67), (22, 34907, 70), (24, 39008, 75)]
for k, m, e in n1l:
    exact = mp.sqrt(H * H * d[k] ** 2 * sign_moment(H, k) / mp.mpf(H) ** k)
    print(f"  k = {k}: ||F_(1,k)||_2 = 2^{float(mp.log(exact, 2)):.2f}, Lean's bound 2^{math.log2(m) - e:.2f}, below: {exact <= mp.mpf(m) / 2 ** e}")

# 5. the closing inequalities, in exact rationals (Lean: decide +kernel)
qv = [10, 6, 3, 1]; Nq = [Fr(1, 2**20), Fr(1, 2**22), Fr(1, 2**42), Fr(1, 2**111)]; NAq = Fr(1, 2**58)
gbq, cbq, r0q = Fr(369, 500), Fr(99, 100), Fr(1, 2**41)
bq, gamq, om1q, psi1q, mu1q = Fr(99, 25000), Fr(141, 50), Fr(10049, 10000), Fr(1, 2**33), Fr(1, 2**66)
m1cq, m2cq, m1rq, m2rq, m1tq, m2tq = Fr(3, 2**71), Fr(1, 2**35), Fr(16, 5), Fr(4), Fr(1, 2**204), Fr(3, 2**103)
eta1, eta, mu = Fr(99, 2**41), Fr(25952257, 2**57), Fr(1, 2**60)
om, eb, mc, sW = Fr(17108475, 2**24), Fr(4261271, 2**22), Fr(6294529, 2**92), Fr(2)
chi, al1, al2, al3 = Fr(9267987, 2**64), Fr(18536207, 2**65), Fr(30011997, 2**65), Fr(3147383, 2**89)
Lo, sr = Fr(1071601126285, 2**40), Fr(11141, 2**76)
tcq = [Fr(1, 2**14)] * 4; ttq = [Fr(1, 2**5), Fr(1, 2**5), Fr(1, 2**8), Fr(1, 2**8)]
Tl = [[Fr(24335, 2**31), Fr(14763, 2**30), Fr(48201, 2**44), Fr(34437, 2**72)],
      [Fr(66329, 2**31), Fr(37279, 2**29), Fr(60937, 2**40), Fr(37461, 2**62)],
      [Fr(43695, 2**29), Fr(44569, 2**27), Fr(17407, 2**34), Fr(32191, 2**52)],
      [Fr(59753, 2**28), Fr(28297, 2**24), Fr(11123, 2**29), Fr(17963, 2**41)],
      [Fr(9201, 2**24), Fr(60705, 2**23), Fr(41567, 2**27), Fr(19305, 2**32)],
      [Fr(34279, 2**25), Fr(20725, 2**20), Fr(8393, 2**22), Fr(46897, 2**27)],
      [Fr(46433, 2**25), Fr(16919, 2**19), Fr(5215, 2**20), Fr(49051, 2**24)]]
Wl = [4, 5, 6, 7, 8, 9, 9]; thl = [87, 101, 113, 122, 131, 138, 138]
dell = [Fr(32285, 2**82), Fr(64637, 2**111), Fr(64687, 2**138), Fr(64715, 2**166), Fr(64761, 2**191), Fr(64851, 2**208), Fr(32497, 2**215)]
ns = 6
chq = {4: Fr(528457, 2**19), 6: Fr(265277, 2**18), 8: Fr(532659, 2**19), 10: Fr(1069545, 2**20), 12: Fr(1073789, 2**20), 14: Fr(539025, 2**19), 16: Fr(1082327, 2**20), 18: Fr(543311, 2**19), 20: Fr(1090933, 2**20), 22: Fr(547631, 2**19), 24: Fr(137451, 2**17)}
laq = {4: Fr(57, 1000), 6: Fr(17, 250), 8: Fr(77, 1000), 10: Fr(17, 200), 12: Fr(91, 1000), 14: Fr(97, 1000), 16: Fr(51, 500), 18: Fr(107, 1000), 20: Fr(111, 1000), 22: Fr(23, 200), 24: Fr(119, 1000)}
lam2q = {4: Fr(1075987, 2**20), 6: Fr(1088491, 2**20), 8: Fr(275273, 2**18), 10: Fr(1113795, 2**20), 12: Fr(1126599, 2**20), 14: Fr(1139505, 2**20), 16: Fr(2251, 2**11), 18: Fr(1165625, 2**20), 20: Fr(1178839, 2**20), 22: Fr(1192161, 2**20), 24: Fr(301397, 2**18)}
xiq = {4: Fr(909075, 2**61), 6: Fr(1190871, 2**64), 8: Fr(1956715, 2**69), 10: Fr(778673, 2**65), 12: Fr(2057513, 2**67), 14: Fr(1375073, 2**68), 16: Fr(327479, 2**69), 18: Fr(808575, 2**75), 20: Fr(453329, 2**77), 22: Fr(195361, 2**79), 24: Fr(119465, 2**83)}
n1q = {k: Fr(m, 2**e) for k, m, e in n1l}
s0q = Fr(604462909807314587410781, 2**79); sigq = Fr(151115727451828646958907, 2**77); epsq = Fr(44477, 2**215)
a2 = 510
tq = lambda i: Tl[min(i, ns)]
tau = lambda i: sum(tq(i))
Dq = lambda t, m, e: (1 + (2 * t + m) / (1 - t)) * (1 + e) - 1
zq_ = lambda t: sum((om * Nq[p]) ** qv[p] * ((1 + eb) / 2) / t[p] ** (qv[p] - 1) for p in range(4))
assert Wl[0] <= sW ** 2 and Dq(tau(0), mu, eta + 4 * mc) <= 1 and sum(tcq) < 1 and tau(ns) < Fr(1, 2)
assert (4 * mc * (1 + eta) * (1 + mu + tau(0))) ** 2 <= al3 ** 2 * (1 - tau(0))
assert all(lam2q[k] >= max(om1q ** 2, gbq * (2 * chq[k] ** 2 - 1) + (1 - gbq) * om1q ** 2) for k in xiq)
assert all(1 <= Wl[i] <= Wl[i + 1] and all(Tl[i][p] <= Tl[i + 1][p] for p in range(4)) for i in range(ns))
assert r0q <= eta1 and r0q * cbq <= eta1 * (1 - cbq) and (1 + eta1) ** 4 <= 1 + eta and eta + 4 * mc <= Fr(1, 2)
assert (1 + mu1q) ** 4 <= 1 + mu and om1q ** 4 <= om
assert 1 + 4 * bq + (4 * bq) ** 2 / 2 + (4 * bq) ** 3 / 6 + (4 * bq) ** 4 * Fr(5, 96) <= eb
assert m1cq * (1 + eta) * (1 + sum(tcq)) <= mc * (1 - eta) * (1 - sum(tcq))
for i in range(ns + 1):
    assert eb ** (thl[i] * (thl[i] + 1) // 2) / Fr(Wl[i]) ** thl[i] + sum((Wl[i] * om ** (2 * qv[p]) + 1) * (Nq[p] / Tl[i][p]) ** (2 * qv[p]) for p in range(4)) <= dell[i]
for k in sorted(xiq):
    x2 = (1 + laq[k]) ** 4 * lam2q[k] ** 4 * 4 * (bq * chq[k] ** 2 * (gbq + (1 + 1 / laq[k]) * Fr(17, 16) * gamq * (bq * k) / 4) * Fr(k, 11264) + (1 + 1 / laq[k]) * 17 * psi1q ** 2) * n1q[k] ** 2
    assert x2 <= xiq[k] ** 2 and 1 + bq * k / 2 + (bq * k) ** 2 * Fr(5, 96) <= chq[k]
assert mu + sum(xiq.values()) + (om * sW + 1) * NAq <= chi
assert chi ** 2 <= al1 ** 2 * (1 - tau(0))
assert Lo <= (1 - tau(0)) * (1 - Dq(tau(0), mu, eta + 4 * mc)) ** (a2 + 2)
assert Fr((a2 + 2) * (a2 + 1), 2) * (1 + Dq(tau(0), mu, eta + 4 * mc)) ** a2 * ((al1 + al2 + al3) / al2 * (1 + Dq(tau(0), mu, 0))) * (((1 + eta) ** 2 * r0q ** 2 * m1rq + 4 * eta * m1cq) * (1 + mu + sum(tcq))) <= sr * Lo
s0 = (1 + dell[0] + (a2 + 2) * (4 * (((1 + eta) * m2cq + mc) * zq_(tcq)) + (1 + 2 * tau(ns)) * dell[ns])
      + Fr((a2 + 2) * (a2 + 1), 2) * (((al1 + al2 + al3) * (al1 + al3) + (al1 + al2 + al3) / al2 * (1 + Dq(tau(0), mu, 0)) * (4 * (((1 + eta) ** 2 * r0q ** 2 * m2rq + 4 * eta * m2cq) * zq_(tcq)))) * (1 + Dq(tau(0), mu, eta + 4 * mc)) ** a2
      + sum(dell[i] * (1 + tau(i + 1)) * Dq(tau(i + 1), mu, eta + 4 * mc) ** 2 * (1 + Dq(tau(i + 1), mu, eta + 4 * mc)) ** a2 for i in range(ns))))
sg = (1 + mc) ** (a2 + 2) * (1 + sr)
ep = (1 + eta) * ((1 + mu + 2 * tau(ns)) * dell[ns] + tau(ns) * (eb ** ((thl[ns] + 1) * (thl[ns] + 2) // 2) / Fr(Wl[ns]) ** thl[ns])) + 4 * ((1 + eta) * (m1tq * (1 + mu + sum(ttq)) + m2tq * zq_(ttq)))
print("s0 - 1  = 2^%.3f, bound 2^%.3f, holds: %s" % (math.log2(s0 - 1), math.log2(s0q - 1), s0 <= s0q))
print("sigma - 1 = 2^%.3f, bound 2^%.3f, holds: %s" % (math.log2(sg - 1), math.log2(sigq - 1), sg <= sigq))
print("eps = 2^%.3f, bound 2^%.3f, holds: %s" % (math.log2(ep), math.log2(epsq), ep <= epsq))
print("controls refused:", not (s0 <= 1 + (s0q - 1) / 2), not (ep <= epsq * Fr(999, 1000)), not (sg <= 1 + (sigq - 1) / 2))
# the constants in numbers: N blocks and Q uses with N <= Q; (s0^N sigma^Q)^(1/512) and N eps at Q = 2^60, 2^64
for Q in (60, 64):
    f = mp.exp((mp.mpf(2) ** Q * (mp.log(mp.mpf(s0q.numerator) / s0q.denominator) + mp.log(mp.mpf(sigq.numerator) / sigq.denominator))) / 512)
    print(f"  at 2^{Q} uses: factor {mp.nstr(f, 6)}, added term 2^{math.log2(epsq) + Q:.2f}")
