"""Names for Rime with earned responses: the chance of a false name, the least time for any judge of flags, times to a name in a model of flags, excuses, and bytes.

Run: python3 earned_names_costs.py   (about a minute)
The bound on what unnamed cheaters take is in earned_names_rates.py.
"""
import json
from math import comb, exp, lcm, log, log2, pi, sqrt
from pathlib import Path

import numpy as np
from numba import njit
from scipy.optimize import brentq
from scipy.special import ndtr
from scipy.stats import binom

from _rime_earned import smooth

ROWS = json.load(open(Path(__file__).with_name("_rime_earned_rows.json")))
PICK = {2: "rated||13|13|sample|44|1.25", 10: "narrower|two|17|17|sample", 14: "narrower|two|17|25|groups 5"}
NUZ, CELL, Q, KAPPA, S0 = {2: .0825, 10: .0319, 14: .0508}, 523776, 8380417, 96, 1 / 30      # nu_Z of Table 7 of the proof file
LAM = 2.0 ** (1 - np.arange(24) / 2)
PSI = np.expm1(LAM) - LAM
ok = []
def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name)


def drop(r):
    """A bound on the chance that an honest party drops a named attempt, over its top bits: slack and ripple of N_B, and the one longer gap in 16 cells."""
    T, n, count = r["T"], r["grid"][0] * r["grid"][1], r["m"] * (5 if r["fm"] == 65 else 7)
    va, vb = r["sa"] ** 2 / T, r["sb"] ** 2 / T
    rip = lambda v: 2 * sum(exp(-2 * pi ** 2 * k * k * v * (n / CELL) ** 2) for k in range(1, 6))
    return 2 ** -19 + count * (rip(vb * (va - vb) / va) + rip(va - vb) + 2 / (16 * sqrt(2 * pi * (va - vb))))


def flags_v(M, K, q): return min(.25, (1 - 1 / M) * q * (q / M + 1 / (2 - q)), K * q * q * (M - 1) / M ** 2)


def taken(v, kappa, f): return np.sort([((kappa * log(2) + PSI * x) / LAM).min() for x in v])[-f:].sum()


def last_step(om, s):
    """The largest gain of a smoothing by s on equal places beyond an edge, with one honest noise."""
    return max(binom.cdf(om, n, ndtr(d / sqrt(1 + s))) - binom.cdf(om, n, ndtr(d)) for n in range(om + 1, om + 30) for d in np.arange(.5, 2.5, .05))


def least(r, f, bits):
    """Sessions below which no judge of flags names a cheater with chance 1/2, if it names an honest party with chance 2^-bits at most."""
    M = exp(r["lm"])
    p, m = 1 / M, int(log(2 ** bits / (4 * f)) / -log(1 - 1 / M))
    return next(n for n in range(1, 10 ** 5) if binom.sf(m, n * r["K"], p ** (f - 1) * (1 - p) / (1 - p ** f)) >= 1 / (4 * f))


@njit
def value(alive, q, c):
    """The mean of the product of 1 - c over the first four that all flag, and of its square."""
    a, b = np.zeros(5), np.zeros(5)
    a[0] = b[0] = 1.0
    for _ in range(alive):
        for x in range(3, -1, -1):
            a[x + 1] += a[x] * q * (1 - c); b[x + 1] += b[x] * q * (1 - c) ** 2
            a[x] *= 1 - q; b[x] *= 1 - q
    return a.sum(), b.sum()


@njit
def play(seed, T, f, K, live, M, c, how, cut, kappa, most, lam, psi):
    """Flags alone, on equal values c. The last f parties cheat. how: 0 honest, 1 honest flags given that not all cheaters pass, 2 each cheater drops the share cut[k] of what is left,
    3 the last party is honest, and the others see its flags and never all pass where it passes.
    Gives the session of the first name, the named place, the share of sessions that would sign, and the largest W."""
    np.random.seed(seed)
    tab, mean, var = np.empty((T + 1, K + 1)), np.empty((T + 1, K + 1)), np.empty((T + 1, K + 1))
    for k in range(T + 1):
        for x in range(K + 1):
            tab[k, x] = 1 - value(x, M ** (k - T), c)[0]
    for k in range(1, T + 1):
        for x in range(K + 1):
            w, m1, m2 = (1 - 1 / M) ** x, 0.0, 0.0
            for y in range(x + 1):
                m1 += w * tab[k, y]; m2 += w * tab[k, y] ** 2
                w *= (x - y) / (y + 1) / (M - 1)
            mean[k, x], var[k, x] = m1, max(m2 - m1 * m1, 0.0)
    W, won, top, b = np.zeros((T + 1, len(lam))), 0.0, 0.0, np.empty(T, np.bool_)
    for n in range(1, most + 1):
        left = np.zeros(T + 1, np.int64)
        for j in range(K):
            if np.random.random() > live:
                continue
            while True:
                every = True
                for k in range(T):
                    b[k] = np.random.random() < (1 - (cut[k] if how == 2 and k >= T - f else 0.0)) / M
                    every = every and (b[k] or k < T - f)
                if how != 1 or not every:
                    break
            while how == 3 and b.all():
                for k in range(T - 1):
                    b[k] = np.random.random() < 1 / M
            left[0] += 1
            for k in range(T):
                if not b[k]:
                    break
                left[k + 1] += 1
        won += tab[T, left[T]]
        for k in range(1, T + 1):
            d, v = tab[k, left[k]] - mean[k, left[k - 1]], var[k, left[k - 1]]
            for x in range(len(lam)):
                W[k, x] = max(W[k, x], 0.0) - lam[x] * d - psi[x] * v
                top = max(top, W[k, x])
                if W[k, x] >= kappa * 0.6931471805599453:
                    return n, k, won / n, top
    return most, 0, won / most, top


def excuse(nu, M, K):
    """p_F M at K p_A = 1/16 (Lemma O2 of the variants), and at a shortfall of 2^-57 (Lemma O1)."""
    put = lambda x: x * ndtr(log(x) / nu + nu / 2) - ndtr(log(x) / nu - nu / 2)
    return brentq(lambda x: K * put(x) / M - 1 / 16, 1e-6, 5), M * brentq(lambda x: put(x) - 2 ** -57, exp(-12 * nu), 1)


if __name__ == "__main__":
    print("kappa %d; 24 values of lambda; six lists at most for a step; an attempt gives at most 3/K + 1/D steps of a party" % KAPPA)
    for no, name in PICK.items():
        r = ROWS[name]; T, K, M, f, whole = r["T"], r["K"], exp(r["lm"]), r["T"] - 1, r["N"] == r["T"]
        a0, steps = r["a"] * (1 - 1 / r["R"]), 44 + log2(3 / K + whole / r["D"])
        print("row %d, %d of %d: M %.3f, K %d, D %d, %.3f of the sessions sign, on %.2f responses; K M^-T %.2f; drop at most %.5f; steps 2^%.1f; false name in the ideal game 2^%.1f, with the exponent and two bits 2^%.1f"
              % (no, T, r["N"], M, K, r["D"], 1 / r["sessions"], r["rel"] / r["sessions"], K * M ** -T, drop(r), steps, steps + log2(150) - KAPPA, (steps + log2(150) - KAPPA) * (1 - 1 / a0) * (1 - 2 ** -14) + 2))
        if whole:
            e1, en = smooth(r, z1=1 / 31)
            d2 = last_step(55 if r["fm"] == 65 else 75, S0)
            print("   at zeta_1 = 1/31: eps_1 2^%.0f, eps_n 2^%.0f; the last step on equal places: %.3f at s_0 = 1/30, %.3f at 1/6" % (e1, en, d2, last_step(55 if r["fm"] == 65 else 75, 1 / 6)))
            check("row %d: smoothing holds at zeta_1 = 1/31" % no, e1 < -300 and en < -20)
        else:
            print("   with four responses in each session %.1f open for one revealed" % (1 + 4 * r["D"] / K))
        print("   any judge of flags, %d cheaters who block all: %d sessions or more at 2^-48, %d at 2^-80" % (f, least(r, f, 48), least(r, f, 80)))
        run = lambda how, cut, most, seeds, kap=KAPPA: [play(s, T, f, K, r["live"], M, r["c"], how, cut, kap, most, LAM, PSI) for s in range(seeds)]
        w = np.sqrt([flags_v(M, K, M ** (k - T)) for k in range(1, T + 1)])
        moves = {"honest flags given that not all pass": (1, np.zeros(T)), "the last refuses all": (2, np.eye(T)[-1]), "equal cuts to a tenth": (2, np.full(T, 1 - .1 ** (1 / f))),
                 "equal cuts to a half": (2, np.full(T, 1 - .5 ** (1 / f))), "cuts by the deviation to a half": (2, w * brentq(lambda x: np.prod(1 - x * w[1:]) - .5, 0, 1.9))}
        for text, (how, cut) in moves.items():
            got = run(how, cut, 200000, 9)
            print("   model, %s: first name after %d sessions (median of 9; %d to %d), share that signs %.3f, honest party named %d times" % (text, np.median([x[0] for x in got]), min(x[0] for x in got), max(x[0] for x in got), np.mean([x[2] for x in got]), sum(x[1] == 1 for x in got)))
        calm = run(0, np.zeros(T), 20000, 3)
        check("row %d: honest flags name nobody in 3 runs of 20,000 sessions (largest W %.1f of %.1f), and the share that signs is %.3f beside %.3f" % (no, max(x[3] for x in calm), KAPPA * log(2), np.mean([x[2] for x in calm]), 1 / r["sessions"]),
              all(x[1] == 0 for x in calm) and abs(np.mean([x[2] for x in calm]) - 1 / r["sessions"]) < .02)
        seen = run(3, np.zeros(T), 20000, 5)
        check("row %d, control: if cheaters see the flags of the honest party first, a party is named after %s sessions, at the places %s" % (no, [x[0] for x in seen], [x[1] for x in seen]), sum(x[1] == T for x in seen) >= 3)
        x = excuse(NUZ[no] / sqrt(.86), M, K)
        print("   excuses: p_F M %.3f by abstentions and %.3f by the shortfall, so %d cheaters keep a factor %.0f on attempts" % (*x, f, min(x) ** -f))
        n1, n2 = (1280, 1536) if r["fm"] == 65 else (1792, 2048)
        lenB = r["m"] * (n2 // 256 - 1) * log2(r["grid"][2]) / 8
        print("   bytes for a signature: %.1f kB sent and %.1f received, plus %.0f and %.0f bytes; fraction once %d bytes; potentials for a signature %.0f"
              % (r["kB"], r["down"], r["sessions"] * (16 + K * drop(r) * lenB) + whole * r["rel"] * n1 / 8, r["sessions"] * 16, (n1 + n2) * 10 // 8 * whole, r["attempts"] * (T + 1) + whole * r["rel"] * T))
        print("   for outsiders: plus %.2f kB sent, %.1f received, %.1f rounds in place of %.1f; the log of a session %.2f MB; a signature on each reply %.0f kB, on each session %.0f"
              % ((r["sessions"] + r["rel"]) * .064, (3 * r["sessions"] + r["rel"]) * T * .064, r["rounds"] + r["sessions"] + r["rel"], r["rounds"], T * r["kB"] / r["sessions"] / 1e3,
                 (5 * r["sessions"] + r["rel"]) * 4.627, r["sessions"] * 4.627))
        d1 = (524092 if r["fm"] == 65 else 524168) / (r["s1"] / sqrt(T))
        dig = r["grid"][2] / 2 * CELL / (r["grid"][0] * r["grid"][1]) / sqrt((r["sa"] ** 2 - r["sb"] ** 2) / T)
        print("   digits: L''/2 lies at %.1f deviations, passed with chance 2^%.0f in an attempt" % (dig, log2(2 * r["m"] * (n2 // 256 - 1)) - dig * dig / 2 / log(2)))
        print("   (N4): the bound on z lies at %.1f deviations; an honest response fails with chance 2^%.0f" % (d1, log2(2 * n1 * exp(-d1 * d1 / 2) + 2 * n2 * exp(-(14 - 60 * sqrt(T) / r["sb"]) ** 2 / 2))))
    print("entries of a kernel vector over lcm(1..g): " + ", ".join("g %d: %.0f" % (g, Q / 2 / lcm(*range(1, g + 1))) for g in range(2, 10)))
    print("search among sets at 17 of 25, j spoilers: " + "; ".join("j %d: R %.1f, any rule %.1f" % (j, R, (R + 1) / 2) for j in (1, 2, 3, 8) for R in [comb(25, 17) / comb(25 - j, 17)]))
    print("masks on fractions at 17 of 25: denominator %d, entries of a kernel vector over it under %.0f, narrowest deviation of row 14 %.0f" % (lcm(*range(1, 10)), Q / 2 / lcm(*range(1, 10)), ROWS[PICK[14]]["sb"] / sqrt(17)))
    check("control: rows give the printed 395, 41.9 and 511 kB", [round(ROWS[PICK[x]]["kB"], 1) for x in (2, 10, 14)] == [395.0, 41.9, 511.2])
    x = excuse(sqrt(2 * 97075000 / (64 * 210900000)), exp(12396000000 / (64 * 210900000)), 52)[0]
    check("control: open Rime's row for 3 of 5, first place, gives p_F M = %.3f, printed 0.833" % x, abs(x - .833) < .002)
    check("control: at zeta_1 = 0.14 smoothing returns under the printed 2^-2900, and at 0.02 it fails", smooth(ROWS[PICK[2]])[0] < -2900 and smooth(ROWS[PICK[2]], z1=.02)[0] > 0)
    print("%d of %d checks hold" % (sum(ok), len(ok)))
