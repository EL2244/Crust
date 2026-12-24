"""The figures of proofs/rime-wider-adaptive.md.

Run: python3 rime-wider-adaptive.py   (about three minutes)

1. The guess, the lower bound and the bound for MSIS in it. 2. Keys under falls: increments, embedding, samplers and the factor
for failed key checks. 3. The moment Xi' of a first use, with the certified Xi as control, and the loss of Theorem 3.
4. A toy that sums Xi' by brute force. 5. What waived releases would cost. 6. A larger guessed set. 7. Terms for quantum queries.
8. The caps of Games 9 and 10. 9. The terms that are read with all parties honest.
"""
import importlib
import sys
from itertools import product
from math import ceil, comb, erfc, exp, factorial, log, log2, perm, pi, sqrt
from pathlib import Path

import numpy as np
from scipy.signal import fftconvolve
from scipy.special import ndtr

from _ramp_moments import EPS, Rule, tables, xi

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "margins"))
core = importlib.import_module("_coresvp")
Q, V0, HARD, LEVEL, QS = 8380417, 2 * 1183**2, (7.04**2 * 2**20, 1.403**2 * 2**20), 192, 2.0**64
RAMP = {  # T, N, f: V, bits, K, piece, noise, weights, log10 of the rate of failed keys, table, log2 Xi at orders 181 and 256 (variants/rime_wider_tables_certify.out)
    (7, 10, 3): (66.5e6, 10, 6, (8738330, 347056), (28620558, 1136706), (231694, 112516, 77813), -4.2, "FOUR_7_10", (-61.27, -59.39)),
    (9, 13, 4): (55.5e6, 10, 9, (3324659, 132044), (70630292, 2805182), (102376, 48276, 33214), -4.3, "RAMP_9_13", (-61.02, -59.36)),
    (13, 19, 6): (41.6e6, 11, 20, (359523, 14279), (243070389, 9653884), (33003, 14348, 9865), -4.3, "RAMP_13_19", (-61.04, -59.66)),
    (17, 25, 8): (33.2e6, 11, 50, (29849, 1186), (580856828, 23069550), (14840, 5904, 4184), -4.1, "RAMP_17_25", (-61.32, -60.08))}
GROUPS = {(3, 10): (159.4e6, 1.70, (153945, 6461)), (3, 25): (163.1e6, 1.90, (61047, 2563)), (3, 64): (165.0e6, 2.03, (50165, 2106)), (5, 25): (109.6e6, 2.37, (61047, 2563))}
failed = []
need = lambda ok, what: failed.extend([] if ok else [what])
choose = lambda n, k: comb(n, k) if 0 <= k <= n else 0


def kernel(b1, b2):
    """log2 of a union bound on the chance of a kernel vector in a box, as in adaptive-rime-nilas.py."""
    terms = [log2(comb(256, r)) + (256 - r) * (5 * log2(2 * b1 + 1) + (6 * log2(2 * b2 + 1) if Q**(r / 256) <= 16 * b2 else 0) - 6 * log2(Q))
             for r in range(256) if Q**(r / 256) <= 16 * b1]
    return max(terms) + log2(sum(2**(x - max(terms)) for x in terms))


print("1. T of N, f | bits: sets of f; sets up to f; lower bound | MSIS bound, millions; core-SVP bits | log2 eps_u | an honest value fails a test")
price = lambda b: core.sis(1536, 2816, log2(Q), b, "linf", "classical")["lattice"]["bits"]
PASS = {7: 0.779, 9: 0.791, 13: 0.803, 17: 0.809}
FITS = 0.62  # under the share of accepted sums that fit the format on each row; the family has the least, 0.625 by the cost model
rows = [(t, n, f, r[0], 1 / PASS[t], 2**(23 - r[1]) + 16, [sqrt(comb(n, t - 1) * v / 2**20) for v in r[3]]) for (t, n, f), r in RAMP.items()]
rows += [(17, 25, 8, 34.5e6, 1 / 0.781, 4112, [sqrt(30000 * v / 2**20) for v in (968439, 38463)])]
rows += [(t, n, t - 1, r[0], r[1], 8208, [sqrt(comb(n, t - 1) * v / 256) for v in r[2]]) for (t, n), r in GROUPS.items()]
for t, n, f, V, M, cell, key in rows:
    s1, s2, left = sqrt(32 * V), sqrt(V), t - f
    first, second = 7.25 * (sqrt(left * s1**2 + 49 * key[0]**2) + left * s1) + 221 * key[0], t * (7.25 * s2 + cell) + 2**19 + 221 * key[1]
    others = sum(comb(t, j) * choose(n - t, f - j) * M**(t - j) for j in range(f + 1)) / comb(n, f)  # the mean of M to the number of signers outside K
    miss = comb(n, t) * (t * f / n * 2816 * M + 1280 * others) / FITS * erfc(7.25 / sqrt(2)) + 2816 * erfc(4.5 / sqrt(2))
    eu, bound = kernel(9 * key[0], 9 * key[1]), max(first, second)
    print(f"   {t} of {n}, {f} | {log2(comb(n, f)):.1f}; {log2(sum(comb(n, j) for j in range(f + 1))):.1f}; {log2(comb(n, f) / comb(t - 1, f)):.1f}"
          f" | {bound / 1e6:.2f}; {price(bound):.0f} | {eu:.0f} | {miss:.3f}")
    need(bound < Q / 2 and miss < 0.06 and 7.25 * sqrt(t) * s2 + t * cell + 221 * key[1] < 2**19 and (eu < -100 or (t, n) == (5, 25)), f"the lower bound at {t} of {n}")
w = np.arange(Q, dtype=np.int64)
gap = [int(abs(w - (((w + (w >> 10)) >> 23 - b) * Q >> b)).max()) for b in (10, 11)]
print(f"   a value lies within {gap[0]:,} and {gap[1]:,} of the foot of its cell, at 10 and 11 bits")
need(gap[0] <= 8208 and gap[1] <= 4112, "the cells")
print(f"   controls: ML-DSA-65's own bound {price(1048184):.1f} bits (176.1); pieces in [-4, 4] {kernel(8, 8):.0f} (-16431)")
need(round(price(1048184), 1) == 176.1 and round(kernel(8, 8)) == -16431, "controls of part 1")


def stage(t, n, k, v, w):
    g = n - t + 1
    var = 1 / (1 / (comb(n - k, g) * v) + comb(g, 3)**2 / (comb(n - k, 3) * w))
    return var, 1 - var * comb(g, 3) * comb(g - 1, 3) / (comb(n - k, 3) * w)


def checks(t, n, f, v, w, beta, union, power=1):
    """The variance of a rest, the largest correlation of two rests of two parties, and eta_chk, as in ../variants/adaptive_keys_pairs.py."""
    g, b, sets = n - t + 1, [x / 2**20 for x in beta], comb(n - 1, t - 1)
    weight = lambda a: 1 / a - sum(choose(a - 1, x) * choose(g - a, 2 - x) * b[x] for x in range(3))
    var = v * sum(choose(t - 1, a - 1) * choose(n - t, g - a) * weight(a)**2 for a in range(1, g + 1)) + w * sum(choose(t - 1, x) * choose(n - t, 2 - x) * b[x]**2 for x in range(3))
    rate, two, top = union / n / sets, 0, 0
    for i_in, j_in, both in product((0, 1), (0, 1), range(n - 1)):
        c = (both, t - 1 - j_in - both, t - 1 - i_in - both, n - 2 - (2 * t - 2 - i_in - j_in - both))
        if min(c) < 0:
            continue
        ways = lambda size: [(x, y, z, choose(c[0], x) * choose(c[1], y) * choose(c[2], z) * choose(c[3], size - x - y - z)) for x, y, z in product(range(size + 1), repeat=3)]
        cov = v * sum(m * weight(1 + j_in + x + y) * weight(1 + i_in + x + z) for x, y, z, m in ways(g - 2) if m) + w * sum(m * b[j_in + x + y] * b[i_in + x + z] for x, y, z, m in ways(1) if m)
        two, top = two + factorial(n - 2) // np.prod([factorial(x) for x in c], dtype=object) * rate**(2 / (1 + abs(cov / var))), max(top, abs(cov / var))
    return var, top, 1 + union + min(two, union / n) * (sum(comb(n, k) for k in range(f + 1)) - n - 1)


print("2. T of N | deviation of the hidden sum in part 2, no fall and f falls, steps | ell: least, largest | least V_k | spare over a hard key, steps^2 | log2 Lambda_emb; Lambda_K"
      " | variance of a rest (control) | correlation | eta_chk")
ETA, theta = {}, lambda x: 1 - 2 * pi**2 * x / log(2)
for (t, n, f), r in RAMP.items():
    st = [[stage(t, n, k, r[3][p], r[4][p]) for k in range(f + 1)] for p in (0, 1)]
    Vk = min((x[0] - y[0]) * (y[0] - s[f][0] + 16) / (y[1]**2 * (x[0] - s[f][0] + 16)) for s in st for x, y in zip(s, s[1:]))
    g, ells = n - t + 1, [x[1] for s in st for x in s[1:]]
    least = min(1 / (1 / v + comb(g, 3) / w) for v, w in zip(r[3], r[4]))
    emb = log2(2816) + np.logaddexp2.reduce([log2(4 * comb(n, g)) + theta(least / 2), log2(f) + theta(Vk), -112.8])
    lk = log2((comb(n, g) + comb(n, 3)) * (2816 * 2**-92.43 + 2**-118.1))
    var, top, ETA[t] = checks(t, n, f, r[3][0] / HARD[0], r[4][0] / HARD[0], r[5], 10**(r[6] + 0.05))
    print(f"   {t} of {n} | {sqrt(st[1][0][0]):,.0f}; {sqrt(st[1][f][0]):,.0f} | {min(ells):.2f}; {max(ells):.2f} | {Vk:.0f} | {min(s[f][0] - h for s, h in zip(st, HARD)):.1f}"
          f" | {emb:.1f}; {lk:.1f} | {var:.3f} | {top:.2f} | {ETA[t]:.4f}")
    need(Vk > 15 and 0 < min(ells) and max(ells) < 1 and emb < -101 and lk < -59.9 and all(s[f][0] >= h for s, h in zip(st, HARD)), f"the keys at {t} of {n}")
    need(abs(var - {7: 0.289, 9: 0.238, 13: 0.175, 17: 0.139}[t]) < 0.001, f"the control on rests at {t} of {n}")
old = checks(17, 25, 8, 0.0005744, 11.18, (14840, 5904, 4183), 0.0006)[2]
print(f"   control: Pingo's row at 17 of 25 gives {old:.3f} (printed 1.046)")
need(round(old, 3) == 1.046, "the control on eta_chk")

print("3. T of N | control: log2 Xi as printed at 181, 256 (certified) | log2 Xi' at orders 128, 152, 181, 215, 256, 304, 362, 431 | what the victims add at 181, 256 | worst h, k at each order | hot attempts per session, at most | log2 of the small sums: bits, falls"
      " | log2 M | loss at 2^-192: static, rounded up; static with the sharper damping and the same count; Theorem 3 at its best order | log2 Lambda_s'")
inside = lambda v: 0 < np.argmin(v) < len(v) - 1  # no minimum lies at an end of the grid
TAB, ORDERS, RULES = tables(), (128, 152, 181, 215, 256, 304, 362, 431), {}
for (t, n, f), r in RAMP.items():
    R, gamma, qa = RULES.setdefault(t, Rule(*TAB[r[7]])), 1 - V0 / r[0], QS * r[2]
    plain = [xi(R, t - f, 0, 1.0, a) for a in (181, 256)]
    pairs = [(h, k) for h in range(t - f, t + 1) for k in range(h - t + f + 1)]
    all_ = {(hk, a): xi(R, *hk, gamma, a) for hk in pairs for a in ORDERS}
    worst = {max(pairs, key=lambda hk: all_[hk, a]) for a in ORDERS}
    late = [max(all_[hk, a] for hk in pairs) for a in ORDERS]
    hot = 1.01 * qa * (R.p * (1 + 2**-50))**(t - f) + 2**14
    y, M = 2.1 * t * R.D0 * R.p / (1 - R.p) + 2**-107, log2(sum(perm(n, k) for k in range(f + 1)))
    bit = lambda a: t * qa * (a * a * y * y * exp(5 * a * y) / (2 * (1 / R.p - 1)) + a * 2.1 * EPS)
    fall = lambda a: (f + 1) * qa * a * a * y * y * exp(a * y) / 2
    ls = t * QS * (r[2] + 1) * (2816 * 2**-92.43 + 2**-118.1) + t * qa * 2**-118 + (4 * t * t * QS * 1280 + comb(t, 2) * qa * 1536 + comb(n, 2) * 1536) * 2**-105.1 + 2**-59.9
    static = min(4 * QS * 2**x / a / log(2) + LEVEL / a for a, x in zip((181, 256), r[8]))
    sharp = [hot * 2**all_[(t - f, 0), a] / a / log(2) + LEVEL / a for a in ORDERS]
    loss = [(hot * 2**x + bit(a) + fall(a)) / a / log(2) + (LEVEL + M) / a + log2(ETA[t]) for a, x in zip(ORDERS, late)]
    print(f"   {t} of {n} | {plain[0]:.1f}, {plain[1]:.1f} ({r[8][0]}, {r[8][1]}) | " + ", ".join(f"{x:.1f}" for x in late) + f" | {late[2] - all_[(t - f, 0), 181]:.1f}, {late[4] - all_[(t - f, 0), 256]:.1f} | {sorted(worst)} | {hot / QS:.1f} | {log2(bit(256)):.0f}, {log2(fall(256)):.0f}"
          f" | {M:.1f} | {ceil(100 * static) / 100:.2f}; {min(sharp):.2f}; {min(loss):.2f} at {ORDERS[int(np.argmin(loss))]} | {log2(ls):.1f}")
    need(y < 2**-50 and ls < 0.007, f"the counts at {t} of {n}")
    need(inside(sharp) and inside(loss), f"the grid of orders at {t} of {n}")
    need(all(0 <= x - c + 0.05 < 0.4 for x, c in zip(plain, r[8])), f"the control on Xi at {t} of {n}")
b, d, cells, entries = TAB["RAMP_17_25"]
moved = Rule(b, d, cells, [v + (2**34 if j == 100 else 0) for j, v in enumerate(entries)])
print(f"   controls at 17 of 25, order 256: an entry moved by 2^-30 {xi(moved, 17, 8, 1 - V0 / 33.2e6, 256):.1f}; eight signers left, of nine {xi(RULES[17], 9, 1, 1 - V0 / 33.2e6, 256):.1f}")
need(xi(moved, 17, 8, 1 - V0 / 33.2e6, 256) > -56, "the control on a moved entry")
need(xi(RULES[17], 9, 1, 1 - V0 / 33.2e6, 256) > late[4] + 1, "the control on eight signers left")  # late still holds the row 17 of 25
need(xi(RULES[17], 17, 8, 1 - V0 / 33.2e6, 256, True) < late[4] - 0.1, "the control on the victims' norms")

print("   bytes of B1 and B2 over those of a session with one response: T of N | sent; received | kB of veils per attempt")
for (t, n, f), r in RAMP.items():
    up, down = 64 + 192 * r[1] * r[2] + 48 + (r[2] + 7) // 8 + 3680, 8 + 112 * t + 192 * r[1] * r[2] + 2
    print(f"   {t} of {n} | {100 * (32 * t + 32) / up:.1f}%; {100 * (96 * t - 24 + (t - 1) * ((r[2] + 7) // 8)) / down:.1f}% | {15.36 * (t - 1):.0f}")
print("4. A toy on one line: five signers, two fall, B = 0.2, order 8 | E L^8 - 1 by brute force; the bound")
B, gam, a, step = 0.2, 0.9, 8, 0.05
toy = [2**64 - 1] + [int(min(1, exp(-B * (-10 + (j + 0.5) / 10 + B + 3.5))) * (2**64 - 1)) for j in range(200)] + [0]
T5 = Rule(1, 5, 10, toy)
x = np.arange(-400, 401) * step
phi = lambda u, v=1: np.exp(-u * u / (2 * v)) / sqrt(2 * pi * v)
accept = T5.psi[0] + ndtr((sqrt(gam) * (x[:, None] - sqrt(gam) * B) - T5.e[None, :]) / sqrt(1 - gam)) @ T5.jump
conv = lambda u, v: np.maximum(fftconvolve(u, v, "same") * step, 1e-300)


def brute(first, tilt=True):
    """E_Q L^a - 1 for a first victim with the law first; without tilt the simulator splits the sum as plain Gaussians."""
    acc = phi(x - sqrt(gam) * B) * accept / T5.p
    rest, one, two = conv(conv(acc, acc), acc), (first if tilt else phi(x)), (acc if tilt else phi(x))
    F, G1, G2 = rest / phi(x, 3), conv(one, phi(x, 4)) / phi(x, 5), conv(two, phi(x, 3)) / phi(x, 4)
    near, wide, total = np.arange(260, 541), np.arange(180, 621), 0.0
    for i in near:
        y1 = wide[:, None] + near[None, :] - 400
        y0 = np.clip(y1 + i - 400, 0, 800)
        L = F[wide][:, None] * G2[np.clip(y1, 0, 800)] * G1[y0] * (1 if tilt else first[i] / one[i] * (acc[near] / two[near])[None, :])
        total += first[i] * step**3 * np.sum(rest[wide][:, None] * acc[near][None, :] * (L**(a - 1) - 1))
    return total


acc = phi(x - sqrt(gam) * B) * accept / T5.p
got, bound, flat, waived = brute(acc), 2**xi(T5, 5, 2, gam, a), brute(acc, False), brute(phi(x - sqrt(gam) * B) * (1 - accept) / (1 - T5.p))
print(f"   accepted victims {got:.2e}; {bound:.2e} | controls: a plain split {flat:.2e}, a waived victim {waived:.2e}")
need(0 < got < bound < min(flat, waived), "the toy")

print("5. T of N | chi-square in the sum: a refused nonce; log2 for an accepted one | bits if each fall meets one open session; ten | the guess")
u = np.arange(-12, 12.001, 0.01)
for (t, n, f), r in RAMP.items():
    R, gamma = Rule(*TAB[r[7]], refused=True), 1 - V0 / r[0]
    G = [1 + R.smoothed(sqrt(gamma / h) * u, sqrt(1 - gamma / h)) for h in range(t - f + 1, t + 1)]
    cost = lambda m: min((m * r[2] * R.p * sum(log(phi(u) @ g**b * 0.01) for g in G) + LEVEL * log(2)) / b / log(2) for b in 2**np.arange(1, 8.01, 0.125))
    print(f"   {t} of {n} | {R.norm(gamma / (t - f + 1))**2:.4f}; {2 * log2(RULES[t].norm(gamma / (t - f + 1))):.0f} | {cost(1):.1f}; {cost(10):.1f} | {log2(comb(n, f)):.1f}")

print("6. T of N | a guessed set of f + 1: bits gained; core-SVP bits lost; bits lost on the table | f + 2, f + 3: gained; core-SVP bits lost")
lwe = lambda s: min(v["bits"] for v in core.lwe(1280, log2(Q), [(1.403 * s, 1536), (7.04 * s, 1280)], "classical").values())
for (t, n, f), r in RAMP.items():
    share, R, gamma = stage(t, n, f + 1, r[3][1], r[4][1])[0] / stage(t, n, f, r[3][1], r[4][1])[0], RULES[t], 1 - V0 / r[0]
    tab = [[4 * QS * 2**min(0, xi(R, h, 0, gamma, a)) / a / log(2) + LEVEL / a for a in (16, 32, 64) + ORDERS] for h in (t - f, t - f - 1)]
    need(all(map(inside, tab)), f"the grid of orders on the table at {t} of {n}")
    tab = [min(x) for x in tab]
    print(f"   {t} of {n} | {log2(f + 1):.1f}; {lwe(1) - lwe(sqrt(share)):.1f}; {tab[1] - tab[0]:.1f} | "
          + ", ".join(f"{log2(comb(f + j, f)):.1f}; {lwe(1) - lwe(sqrt(stage(t, n, f + j, r[3][1], r[4][1])[0] / stage(t, n, f, r[3][1], r[4][1])[0])):.1f}" for j in (2, 3)))
print(f"   control: the hidden sum's price {lwe(1):.1f} bits (182.2 at slightly narrower widths)")
need(abs(lwe(1) - 182.2) < 0.5, "the control on the price")

print("7. 17 of 25, one run, Q = 2^128 | D | log2 of x_K^2 with no advantage; with CCA at 4 D Q 2^-256; x_hid^2 | factor on CCA, bits | search among challenges")
for ld, cd in ((32, 11.26), (64, 21.52)):
    u256, pairs = 2.0**(ld + 128 - 256), comb(25, 2)
    xk, xh = 4 * sqrt(pairs * 2 * u256), 2 * sqrt(u256) * (sqrt(625) + sqrt(comb(24, 16)) + sqrt(pairs + 1) + sqrt(1.01 * 9))
    print(f"   2^{ld} | {2 * log2(xk):.1f}; {2 * log2(xk + cd * sqrt(pairs * 4 * u256)):.1f}; {2 * log2(xh):.1f} | {log2(pairs * (cd + sqrt(2))**2):.1f} | {ld + 128 - 223:.0f}")
far = log2(9 * 68 * 1.5 * erfc(22 / sqrt(2)) / 2)
chernoff = 2**14 * 0.0198 / log(2)  # exp(t) - 1 <= 1.01 t at t = 0.0198
least = min(min(v for v in e[3][:-1]) / 2**64 for e in TAB.values())
print(f"8. projections beyond 22 deviations, for one first use and one list: 2^{far:.1f} | too many hot attempts 2^-{chernoff:.0f} | least entry below the top cell {least:.2f} | 1,500 tries all fail: 2^{1500 * log2(1 - min(least / 2, 0.19)):.0f}")
need(far < -345 and exp(0.0198) - 1 <= 1.01 * 0.0198 and chernoff > 460 and 22 / sqrt(5) < 10 and 1500 * log2(1 - min(least / 2, 0.19)) < -350, "the caps")
seeds, pairs = (comb(17, 9), comb(25, 9)), (comb(17, 2), comb(25, 2))
hidden = 7 * pairs[1] + seeds[1] + comb(25, 3) + 2 * 25  # the count of ../margins/_data/further.json, with the three added terms of Lemma 2
print(f"9. 17 of 25, with 8 corrupt and with none | hidden seeds {seeds[0]:,}; {seeds[1]:,} ({log2(seeds[1] / seeds[0]):.1f} bits) | hops of ML-KEM {pairs[0]}; {pairs[1]}"
      f" | all hidden 32-byte values, per query and run 2^{log2(hidden) - 256:.1f}")
print("failed: " + ", ".join(failed) if failed else "all checks and controls hold")
sys.exit(bool(failed))
