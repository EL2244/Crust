"""The constants of Lemma 5 and of the Renyi step of proofs/glaze-pooled-pick.md.

Run: python3 pooled_pick_renyi.py   (seconds)
1 the grid of delta; 2 the table T under normal windows, for every offset; 3 images of the grids; 4 premises and aborts on the rows; 5 the terms of Lambda_r and the best order.
Controls: the nearest grid, plain rounding of T, a dither of one step and a window of one step must miss their bounds. terms(v, K, R, T, hmax, cap) serves other rows, and it reads SPREAD.
"""
from fractions import Fraction
from math import exp, expm1, log, log2, pi, sqrt
from pathlib import Path
import numpy as np
from mpmath import mp, mpf, floor, nint, power
from scipy.integrate import quad
from scipy.special import log_ndtr

mp.prec = 200
P = 524243 * 2 ** 53 + 1
G = 64 * mp.log(2) / P                       # one residue, in nats
STEP, SPREAD, QA, QS = log(2) / 128, 0.42, 2.0 ** 68, 2.0 ** 64
tail = lambda x: log_ndtr(-x) / log(2)       # log2 of a normal tail
ok = True


def check(name, good):
    global ok
    ok = ok and bool(good)
    print(("ok   " if good else "FAIL ") + name)


def off(n):
    """Relative distance of delta^2/16 from a multiple of a residue, for delta = n residues."""
    x = n * n * G / 16
    return abs(x - nint(x)) / x


n0 = int(nint(mpf(2) ** -12 / G))
nd = min(range(n0 - 2 ** 14, n0 + 2 ** 14), key=off)
DELTA = float(nd * G)
print("1. delta = %d residues, 2^-12 (1 %+.1e); delta^2/16 = %d residues" % (nd, float(nd * G * 4096 - 1), int(nint(nd * nd * G / 16))))
check("the grid of v/2 errs by 2^%.1f; control, the nearest grid by 2^%.1f" % (log2(off(nd)), log2(off(n0))), off(nd) < 2 ** -53 and off(n0) > 2 ** -45)

line = [x for x in (Path(__file__).resolve().parent / "pooled_pick_exp_table.out").read_text().splitlines() if x.startswith("T -")][0]
exact = [power(2, 40 - mpf(j) / 128) for j in range(128)]
shaped = np.array([float((floor(t) + int(d)) / t - 1) for t, d in zip(exact, line.split(":")[1].split(), strict=True)])
plain = np.array([float(nint(t) / t - 1) for t in exact])


def window(e, sigma):
    """sup over all offsets of |s sum_n phi(a - n s)(1 + e_n) - 1| for a normal of sigma steps: a grid of 1/64 step and a bound on the derivative."""
    l = np.arange(-640, 641); c = np.fft.fft(e)[l % 128] / 128 * np.exp(-2 * pi ** 2 * sigma ** 2 * (l / 128) ** 2)
    a = np.arange(128 * 64) / 64
    top = np.abs(np.exp(2j * pi * np.outer(a, l) / 128) @ c).max() + (np.abs(c) * 2 * pi * np.abs(l) / 128).sum() / 128
    return top + 2.001 * exp(-2 * pi ** 2 * sigma ** 2)


def images(tau, least, along, dither, root=0.0):
    """Terms m != 0 of the Poisson sum, over all frequencies l/ln 2. least: deviation of the latent in steps of delta; along: of the score; root: sqrt(v) for a complex tilt."""
    l = np.arange(0, 12000); b = l * DELTA / log(2); w = np.where(l % 128 == 0, 1.0, 2.0 ** -38) * np.where(l > 0, 2, 1) * np.exp(-2 * pi ** 2 * dither ** 2 * b ** 2)
    n = np.arange(-6, 7)[:, None]; k = 2 * pi ** 2 * least ** 2 * (0.9 if root else 1)      # (a - b)^2 >= 0.9 a^2 - 9 b^2
    e = -k * (b + n) ** 2; near = e.max(axis=0); rest = np.where(n == n[e.argmax(axis=0), 0], 0, np.exp(e - near)).sum(axis=0)      # in logarithms, since the other terms vanish beside the largest in floats
    side = np.exp(tau * near) * np.expm1(tau * np.log1p(rest) + (256 - tau) * np.log1p(2.001 * exp(-k)))      # all m but the nearest multiple of c
    q = np.maximum(2 * pi * np.abs(b + n) * along - root, 0); on = np.where(n != 0, np.exp(-q * q / 2), 0).sum(axis=0)
    return float((w * (side * exp(4.5 * root ** 2) + on)).sum())


p0, f0 = window(shaped, 1.3), window(shaped, 7)
eta = float(G) / 2 * 1.25 / (1.5 * DELTA) + float(G)
print("2. T: largest error 2^%.1f; windows of 1.3 and 7 steps 2^%.2f and 2^%.2f; rounding of the mask 2^%.1f" % (log2(abs(shaped).max()), log2(p0), log2(f0), log2(eta)))
check("control: plain rounding gives 2^%.1f and 2^%.1f, and a window of one step 2^%.1f" % (log2(window(plain, 1.3)), log2(window(plain, 7)), log2(window(shaped, 1))), window(plain, 7) > 8 * f0 and window(shaped, 1) > 2 ** -30)
ip = max(images(t, 1.6, 1.3 * STEP / DELTA, 1.5) for t in (49, 60)); jf = max(images(t, 7, 7 * STEP / DELTA, 1.5, 0.7) for t in (49, 60))
print("3. images of the grids: given the nonces 2^%.1f; with no nonce, under a complex tilt, 2^%.1f" % (log2(ip), log2(jf)))
check("control: with a dither of one step 2^%.1f" % log2(images(49, 1.6, 1.3 * STEP / DELTA, 1.0)), ip < 2 ** -61 and jf < 2 ** -95 and images(49, 1.6, 1.3 * STEP / DELTA, 1.0) > 2 ** -47)
poly = 11 * exp(16 * log(2) + 1) * (jf + 2 * exp(-(2 * pi * 7 - 0.7) ** 2 / 2))
check("an envelope jointly with y errs by 2^%.0f, against a mass of failure over 2^-11" % log2(poly), poly < 2 ** -74)
EP, EF = p0 + ip + eta, f0 + jf + eta + 2 ** -54
check("e_p = 2^%.2f under 2^-42.2, e_f = 2^%.2f under 2^-49" % (log2(EP), log2(EF)), EP < 2 ** -42.2 and EF < 2 ** -49)


def terms(v, K, R, T, hmax, cap, order=2 ** 13):
    """T_a, T_b, T_1, the factor for large p/Q, and log2 of the aborts and of the mass on edge views, per nonce."""
    n = 15 if v > 0.3 else 14
    lam = 1 - 1 / float(floor(mpf(2) ** (-40 - n) * (P - 1) / (4 * R)) + 1); x = 1.5 * R * 2.0 ** -48; eps = x / (lam * 2.0 ** -16 - x)
    vh = lambda h: (1 + SPREAD) * v * h / T
    vc = lambda h: 1.01 * (1 + SPREAD) * v * (T - h) / T
    def big(u):
        s = sqrt(u); g = lambda z: (exp(-u / 2 - s * z) - 1) ** 2 * exp(order * eps * exp(-u / 2 - s * z) - z * z / 2) / sqrt(2 * pi)
        lo = -(12 * log(2) + u / 2) / s
        return sum(quad(g, a, b, limit=200)[0] for a, b in ((lo, lo / 2), (lo / 2, 0), (0, 40))) / expm1(u)
    kap = max(big(vh(h)) for h in (1, hmax))
    tb = QA * K * 1.084 * R * 2.0 ** -96 / lam * (1 + eps) * max(expm1(vh(h)) * exp(vc(h) + 0.034) for h in range(1, hmax + 1))
    t1 = QA * K / R * 360 * 2.0 ** -98
    low = max(log2(K) + tail((16 * log(2) - vc(h) / 2 - 0.034) / sqrt(vc(h))) for h in range(1, hmax + 1) if h < T)
    far = log2(K / R) + tail((12 * log(2) - vh(hmax) / 2) / sqrt(vh(hmax)))
    top = log(cap) + v / 2
    edge = log2(2 * EF * K / R * 1.04) + max(np.logaddexp2(tail((top - vh(h) - vc(h) - 0.034) / sqrt(vc(h))), tail((log(1.01) - 1e-5) / (1.5 * DELTA * sqrt(T - h)))) for h in range(1, hmax + 1) if h < T)
    return QS * 2 ** -84.4, tb, t1, kap, low, far, edge, lam


if __name__ == "__main__":
    from _block_keys_model import Line, gr
    print("4. Rows: omega^2, steps given the nonces, steps with no nonce, least deviation over delta with no nonce | lambda | log2 per nonce: W^c under 2^-16, p/Q over 2^12, edge views")
    print("5. log2 T_a, T_b, T_1; factor | best order, Lambda_r with the power | g mu at eta = 2^-12, 2^-8 | with Z, masks and the cut: bits at eta = 2^-12")
    rows = (("65, 7 of 10", gr.F65, gr.WIDE, 115000, 25000, .051, 16, 32, 7, 4, 9), ("65, 13 of 19", gr.F65, gr.WIDE, 125000, 27000, .190, 64, 182, 13, 7, 77),
            ("65, 17 of 17", gr.F65, gr.WIDE, 122500, 26500, .144, 32, 91, 17, 1, 43), ("65, 17 of 25", gr.F65, gr.WIDE, 132500, 28500, .319, 128, 560, 17, 9, 286),
            ("87, 17 of 25", gr.F87, gr.NARROW, 105000, 24000, .087, 32, 67, 17, 9, 18), ("87, two blocks", gr.F87, gr.NARROW, 110000, 25000, .168, 64, 165, 17, 9, 59),
            ("87, fours", gr.F87, gr.NARROW, 107500, 24500, .105, 32, 74, 17, 9, 25), ("87, triples", gr.F87, gr.NARROW, 110000, 25000, .119, 32, 79, 17, 9, 30))
    good = True
    for name, fmt, widths, first, second, v, K, R, T, hmax, cap in rows:
        w2 = float(Line(gr.Row(fmt, widths, T, 25, T, first, second, 0, 0, 0, 11), 45000).row.omega2); s = sqrt((1 - SPREAD) * v / T)
        ta, tb, t1, kap, low, far, edge, lam = terms(v, K, R, T, hmax, cap)
        r = 0.51 * ((sqrt(ta) + sqrt(tb)) ** 2 + t1)
        g = lambda a, e: expm1(a * e) / (a * e)
        cost = lambda a, e: a * r + 192 * log(2) / a + g(a, e) * 0.0342
        best = min(range(200, 8193, 20), key=lambda a: cost(a, 2 ** -12)); b8 = min(range(200, 8193, 20), key=lambda a: cost(a, 2 ** -8))
        print("  %s: %.3f, %.2f, %.1f, %.1f | 1 - 2^%.1f | %.0f, %.0f, %.0f" % (name, w2, sqrt(w2) * s / STEP, s / STEP, 1.6 / sqrt(w2), log2(1 - lam), low, far, edge))
        print("      %.1f, %.1f, %.1f; %.3f | %d, %.3f nat | %.3f; at 2^-8, order %d, all three %.3f nat | %.2f bit" % (log2(ta), log2(tb), log2(t1), kap, best, best * r + 192 * log(2) / best,
              g(best, 2 ** -12) * 0.0342, b8, cost(b8, 2 ** -8), (cost(best, 2 ** -12) + 0.14 + 6 * QA / P) / log(2)))
        good = good and sqrt(w2) * s >= 1.3 * STEP and s >= 7 * STEP and 1.6 / sqrt(w2) >= 7 and low < -180 and far < -190 and edge < -84 and kap < 1.01 and lam > 1 - 2 ** -5.5
    check("the premises and bounds hold on all rows", good)
    SPREAD = 0.44; plain = [terms(*x) for x in ((.052, 16, 38, 7, 4, 9.7), (.141, 32, 125, 17, 1, 46), (.182, 64, 288, 13, 7, 79), (.090, 32, 79, 17, 9, 20.7), (.109, 32, 93, 17, 9, 28.4), (.124, 32, 107, 17, 9, 35.8), (.174, 64, 246, 17, 9, 71.6))]
    print("6. The rows of the plain rule at the wider filter, the same three chances: " + "; ".join("%.0f, %.0f, %.0f" % x[4:7] for x in plain))
    check("they meet the same bounds", all(x[4] < -180 and x[5] < -190 and x[6] < -84 and x[3] < 1.01 and x[7] > 1 - 2 ** -5.5 for x in plain)); SPREAD = 0.42
    check("control: at v = 0.02 and T = 17 the premise of 7 steps fails", sqrt((1 - SPREAD) * 0.02 / 17) < 7 * STEP)
    print("ok" if ok else "FAIL")
    raise SystemExit(0 if ok else 1)
