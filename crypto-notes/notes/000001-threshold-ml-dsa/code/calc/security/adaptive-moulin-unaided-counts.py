#!/usr/bin/env python3
"""Figures of security/adaptive-attacks-unaided.md on unaided Moulin.

Run: python3 adaptive-moulin-unaided-counts.py
Lines marked "control" change one input, and the effect must vanish. It needs mpmath.
"""
from mpmath import mp, mpf, binomial as C, log, exp, sqrt, pi, quad

mp.dps = 60
L2 = lambda x: float(log(x, 2))
q = 8380417


def loss(T, N, Q, lam=64):
    """Theorem A: log2 of the least loss, when Q signer sets of size T are drawn at random."""
    if Q >= C(N, T):
        return L2(C(N, T - 1))
    for g in range(T, N + 1):
        if Q * C(g, T) / C(N, T) >= log(C(N, g)) + lam * log(2):
            return L2(C(N, T - 1) / C(g - 1, T - 1))
    return 0.0


def tail(s, top):
    w = lambda j: exp(-mpf(j) ** 2 / (2 * mpf(s) ** 2))
    inner = 1 + 2 * sum(w(j) for j in range(1, top + 1))
    outer = 2 * sum(w(j) for j in range(top + 1, 4 * top))
    return outer / (inner + outer)


print("Table 2: T, N, log2 binom(N, T-1), loss at Q = 2^20, 2^30, 2^40, 2^60")
for T, N in [(2, 3), (3, 5), (7, 10), (17, 25), (67, 100)]:
    print(T, N, "%.1f" % L2(C(N, T - 1)), " ".join("%.1f" % loss(T, N, mpf(2) ** k) for k in (20, 30, 40, 60)))
print("control, one signer set:", " ".join("%.1f" % loss(T, N, mpf(1)) for T, N in [(17, 25), (67, 100)]))

print("Theorem A, bounds on the kernel vector at 14 deviations (q/4 = %d)" % (q // 4))
sx = sqrt(mpf(472433829120))
for name, T, g1, g2, e1, e2 in [("17 signers", 17, 5, 20, 11432, 1810), ("67 signers", 67, 6, 24, 10731, 1544), ("80 signers", 80, 6, 24, 10731, 1544), ("control, 81 signers", 81, 6, 24, 10731, 1544)]:
    b1 = 524092 + 1 + 14 * sqrt((sx / (2 * g1)) ** 2 + T * e1**2)
    b2 = 724481 + 261888 + 256 * (T + 3) + 14 * sqrt((sx / (2 * g2)) ** 2 + T * e2**2)
    print(" ", name, int(b1), int(b2), "under q/4" if max(b1, b2) < q / 4 else "NOT under q/4")
wt = (3619, -315, 3996, -16632, 12137, -2316, -488, 2319, -309, 406, -1354, -8323, -446, -3430)
wt2 = (102, 745, 99, 3126, -2489, 877, 569, 242, 746, 718, 851, 1997, 727, 1440)
t = 14 / sx  # Chernoff at the normal optimum; given the count of bits, an entry is a sum of 14 independent signs
mgf = sum(C(7, b) * mp.fprod(mp.cosh(t * (u + b * v) / 2) for u, v in zip(wt, wt2)) for b in range(8)) / 128
print("  chance that one of 2,816 nonce values passes 14 deviations: 2^%.1f" % L2(2 * 2816 * mgf**11264 * exp(-14 * 14)))

h = quad(lambda r: -(r * log(r, 2) + (1 - r) * log(1 - r, 2)), [0, 0.5, 1])
print("O1: bits that a wrap tells on a share: %.3f; an attempt: %.0f on w, %.0f on z" % (h, 1536 * h, 1280 * h))

print("O4: a ratio step with a cut tail in place of the Renyi step of share conversion")
sW, tau, sg = mpf(2) ** mpf("36.865"), sqrt(2 * 130 * log(2)), sqrt(mpf(256**2 - 1) / 12)
for name, var in [("standard key", mpf(20) / 3), ("lopsided key", mpf("77.5"))]:
    shift = sqrt(21) * sg * sqrt(2 * 1280 * var)  # 21 weighted sums of the difference of two keys
    per = tau * shift / sW
    print("  %s: 2^%.1f a session, %.0f bits at 2^22 sessions" % (name, L2(per), float(per * 2**22 / log(2))))
print("  control, 2^10 sessions with the standard key: %.2f bits" % float(tau * sqrt(21) * sg * sqrt(2 * 1280 * mpf(20) / 3) / sW * 2**10 / log(2)))

print("O5: mass outside the tables: 2^%.2f (13.2, cut at 155), 2^%.2f (4.2, cut at 48)" % (L2(tail("13.2", 155)), L2(tail("4.2", 48))))
run = 191952601 * tail("13.2", 155) + 154112 * tail("4.2", 48)  # the draws of one run of the engine, at most
print("  tails of one run: 2^%.1f; of 2^64 runs: 2^%.1f" % (L2(run), L2(run) + 64))
print("  control, a table cut at 23 deviations: 2^%.1f" % L2(tail("13.2", 304)))
