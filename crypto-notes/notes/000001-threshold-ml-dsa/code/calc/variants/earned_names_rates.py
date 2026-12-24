"""Names for Rime with earned responses, on stand-ins: the constants of the lemmas on rates, the sessions from which unnamed cheaters lose, and two plays on the rule for stand-ins.

Run: python3 earned_names_rates.py   (under a minute)
"""
from math import comb, erfc, exp, log, log2, pi, sqrt

import numpy as np
from numba import njit
from scipy.optimize import brentq
from scipy.special import ndtr

from earned_names_costs import CELL, KAPPA, LAM, PICK, PSI, ROWS, drop, last_step, taken

SHAPE = {65: (6, 5, 4, 48, 55, 524092), 87: (8, 7, 2, 59, 75, 524168)}      # k, l, eta, terms of c', omega, gamma_1 - beta
ROOT, TAIL = sqrt(2 * pi), sqrt(42 * log(2) / 2)
assert 3 * TAIL <= 11.5
ok = []
def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name)


def constants(r):
    """beta of Lemma 3, the two parts of delta_0 in Lemma 1, delta_1 of Lemma 2, and the model's value of 1 - (1 - M^-T phi)^K."""
    k, l, eta, _, _, top = SHAPE[r["fm"]]
    T, K, m, qt = r["T"], r["K"], r["m"], exp(-r["lm"] * r["T"])
    v1, vw, va, vb = (r[x] ** 2 / T for x in ("s1", "sr", "sa", "sb"))
    n2 = 256 / vw + (k - 1) * (m / vb + (256 - m) / va)
    n = n2 + 256 * l / v1
    far = 2 * 256 * k * exp(-(CELL / 2 - eta - 2) ** 2 / (2 * vw)) + 2 * 256 * l * exp(-(top - eta - 2) ** 2 / (2 * v1))
    b0, rho = eta * sqrt(n) / ROOT + far, exp((eta * (eta + 1) / 3 + 1 / 12) * n / 2 + 2.0 ** -100)
    carry, gap = sqrt(T * n2) / (2 * ROOT), sqrt(T * (k - 1) * m) * (sqrt(va - vb) + .5) / (2 * (va - vb))
    return dict(N=sqrt(n), N2=sqrt(n2), far=far, rho=rho, beta=b0 + (rho - 1) * (1 + b0), carry=carry, gap=gap, d0=K * qt * (carry + gap) + 2.0 ** -35, d1=comb(K, 5) * qt ** 5,
                ref=1 - (1 - qt * r["live"] * r["c"]) ** K, vp=va - vb, fine=CELL / (r["grid"][0] * r["grid"][1]), qt=qt)


def sums_v(r, n, nr, family):
    """V_k (family 0) or V'_k (family 1) of Theorem 2."""
    T, K, M, p = r["T"], r["K"], exp(r["lm"]), drop(r)
    out = []
    for k in range(1, T + 1):
        q, w = M ** (k - T), .25 if k == T else min(.25, 1 / (2 * pi * (T - k)))
        mk = K * q * q * (M - 1) / M ** 2
        out.append(n * min(.25, 9 / 16 * mk, 9 / 4 * (1 - 1 / M) * q) + 9 / 16 * nr * w if family else
                   n * (M ** (-2 * T) * K * (p + K * p * p + .5) + min(.25, mk, (1 - 1 / M) * q / (2 - q))) + nr * w)
    return out


def asked(r, c, n):
    top = n * (r["K"] * c["qt"] + 2.0 ** -23)
    gap = lambda x: top + 3 * x * c["beta"] + 4 * taken(sums_v(r, n, x, 1), KAPPA, r["T"]) - x
    return 4 * n if gap(4 * n) > 0 else brentq(gap, top, 4 * n)


def lost(r, c, whole, n):
    """The loss of Theorem 2 over n sessions, as a share of the reference value."""
    nr = whole * asked(r, c, n)
    return (n * (c["d0"] + c["d1"] + r["T"] * r["K"] * c["qt"] * drop(r) + 2.0 ** -25) + nr * c["beta"] + taken(sums_v(r, n, nr, 0), KAPPA, r["T"]) + 11.5 * sqrt(n)) / (n * c["ref"])


def until(r, c, whole, share):
    """Sessions from which the loss of Theorem 2 lies under this share of the reference value."""
    return exp(brentq(lambda x: lost(r, c, whole, exp(x)) - share, 0, 40))


def gap_kl(fine, vp):
    """The largest divergence of the plain distribution of a digit from its distribution beside the longer gap, over the place of the gap."""
    t = np.arange(-60, 61)
    P = np.exp(-(fine * t) ** 2 / (2 * vp)); P /= P.sum()
    worst = 0
    for t0 in range(1, 40):
        W = np.exp(-(fine * t + (t >= t0)) ** 2 / (2 * vp))
        worst = max(worst, float((P * np.log(P * W.sum() / W)).sum()))
    return worst


@njit
def fits(x, sd, f):
    """The chance of at most len(f) - 1 hints: f for the other places, and places at the distances x past an edge."""
    from_ = f.copy()
    for y in x:
        p = 0.5 * erfc(-y / (sd * 1.4142135623730951))
        for j in range(len(from_) - 1, 0, -1):
            from_[j] = from_[j] * (1 - p) + from_[j - 1] * p
        from_[0] *= 1 - p
    return from_.sum()


def plays(r, c, count=6000):
    """A model of the refined places of one attempt: the last party is honest. Means of its step on digits and of the step to challenges, in units of M^-T."""
    k, _, _, terms, om, _ = SHAPE[r["fm"]]
    T, n, rng = r["T"], (k - 1) * r["m"], np.random.default_rng(7)
    t = np.arange(-30, 31)
    mass = np.exp(-(c["fine"] * t) ** 2 / (2 * c["vp"])); mass /= mass.sum()
    other = np.array([exp(-30) * 30.0 ** j / np.prod(np.arange(1., j + 1)) for j in range(om + 1)])
    sd, s0 = r["sb"], sqrt(terms * 2 ** 26 / 12)
    draw = lambda *shape: rng.choice(t, shape, p=mass) * c["fine"]
    base, rest, real, other_digits = rng.random((count, n)) * 60000, draw(count, T - 1, n).sum(1), draw(count, n), draw(count, n)
    ct, ct2 = rng.normal(0, s0, (count, n)), rng.normal(0, s0, (count, n))
    F = lambda x, few=count: np.array([fits(y, sd, other) for y in x[:few]])
    shift = brentq(lambda a: F(rest + real + ct - base - a, 300).mean() - r["c"], -50000, 200000, xtol=50)
    at = lambda cheat, own, noise: F(cheat + own + noise - base - shift)
    step = lambda x: (float(x.mean()), float(x.std() / sqrt(len(x))))
    fit = -np.rint(ct2 / c["fine"]) * c["fine"]
    return {"value of an attempt": step(at(rest, real, ct)),
            "all rules, step of the honest party": step(at(rest, real, ct2) - at(rest, other_digits, ct2)), "all rules, step to challenges": step(at(rest, real, ct) - at(rest, real, ct2)),
            "its stand-in digits shown early, step of the honest party": step(at(rest - other_digits, real, ct2) - at(rest - other_digits, other_digits, ct2)),
            "stand-in list shown early, steps of the cheaters": step(at(rest + fit, other_digits, ct2) - at(draw(count, T - 1, n).sum(1), other_digits, ct2)),
            "stand-in list shown early, step to challenges": step(at(rest + fit, real, ct) - at(rest + fit, real, ct2))}


if __name__ == "__main__":
    for no, name in PICK.items():
        r = ROWS[name]; c = constants(r); T, K, whole = r["T"], r["K"], r["N"] == r["T"]
        print("row %d, %d of %d: K M^-T %.3f; N %.6f, N_2 %.6f; carry %.5f, gap %.5f, delta_0 %.5f; delta_1 %.6f; p_d %.5f; reference value on the model %.4f, u-bar %.4f, printed share %.3f"
              % (no, T, r["N"], K * c["qt"], c["N"], c["N2"], c["carry"], c["gap"], c["d0"], c["d1"], drop(r), c["ref"], c["ref"] - c["d0"], 1 / r["sessions"]))
        kl = gap_kl(c["fine"], c["vp"])
        check("row %d: the divergence at the gap, %.3g, lies under its bound %.3g" % (no, kl, (sqrt(c["vp"]) + .5) ** 2 / (2 * c["vp"] ** 2)), kl <= (sqrt(c["vp"]) + .5) ** 2 / (2 * c["vp"] ** 2))
        n = [until(r, c, whole, s) for s in (1, .5, .25)]
        if whole:
            print("   beta %.5f (far side 2^%.0f, rho - 1 = %.2g); a share s_0 = 1/30 kept for the last step would cost %.4f or more" % (c["beta"], log2(c["far"]), c["rho"] - 1, last_step(SHAPE[r["fm"]][4], 1 / 30)))
            check("row %d: rho < 1.001 and the far side lies under 2^-128" % no, c["rho"] < 1.001 and c["far"] < 2.0 ** -128)
            nr = [asked(r, c, x) / x for x in n]
            print("   Theorem 2 leaves all up to %.0f sessions, a half up to %.0f, a quarter up to %.0f; n_r / n %.2f, %.2f, %.2f; opened for one revealed %.1f, %.1f, %.1f, at 10^16 sessions %.2f; share lost there %.4f"
                  % (*n, *nr, *(1 + x * r["D"] / K for x in nr), 1 + asked(r, c, 1e16) / 1e16 * r["D"] / K, lost(r, c, whole, 1e16)))
        else:
            print("   Theorem 2, to the flags, leaves all up to %.0f sessions, a half up to %.0f, a quarter up to %.0f; share lost at 10^16 sessions %.4f" % (*n, lost(r, c, whole, 1e16)))
    check("the factor on the term for MLWE: 144 e^2 (1 + 2^-96) 1.001 = %.0f < 2^11" % (144 * exp(2) * 1.001), 144 * exp(2) * 1.001 < 2 ** 11)
    r = ROWS[PICK[2]]; c = constants(r); got = plays(r, c)
    for text, (mean, err) in got.items():
        print("   model at row 2, %s: %+.4f (error %.4f)" % (text, mean, err))
    near = lambda x: abs(got[x][0]) < 4 * got[x][1]
    check("under all rules both steps have mean zero within four errors", near("all rules, step of the honest party") and near("all rules, step to challenges"))
    d, live = -got["its stand-in digits shown early, step of the honest party"][0], r["K"] * r["live"] * c["qt"] * (1 - c["ref"])
    v = r["K"] * c["qt"] ** 2 / 2
    print("   stand-in digits shown early: the honest party loses about %.4f in a session on digits, and by this drift its list passes kappa after about %.0f sessions if no later stage is read" % (d * live, (KAPPA * log(2) / np.maximum(LAM * d * live - PSI * v, 1e-12)).min()))
    check("control: with its stand-in digits shown early the honest party loses", d > 8 * got["its stand-in digits shown early, step of the honest party"][1])
    check("control: with the stand-in list shown early the cheaters gain and the step to challenges loses", got["stand-in list shown early, steps of the cheaters"][0] > 0 and got["stand-in list shown early, step to challenges"][0] < -.05)
    print("%d of %d checks hold" % (sum(ok), len(ok)))
