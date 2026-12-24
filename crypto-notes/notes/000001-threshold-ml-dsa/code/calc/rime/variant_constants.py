"""The constants of proofs/rime.md (Appendices B and C) and proofs/rime-variants.md, for both parameter sets and suites 3 to 8, 11 and 12.

Run: python3 variant_constants.py   (about two minutes)
Each check prints its value beside the bound that the text uses. Where a control is printed, it is the value under a
spoiled input, and it must exceed the bound. The exit status is 1 if a bound or a control does not hold. The best
order a is sought up to 2^18.
"""
import random
import sys
from itertools import combinations
from math import comb, exp, isqrt, lcm, log, log1p, log2, pi, sqrt

import numpy as np
from mpmath import binomial, mp, mpf
from scipy.special import erfcx

from _variant_rows import SETS, TABLES, bare, rows
from sampler import ladder

Q, QS, EPS, D0 = 8380417, 2.0**64, 2.0**-110, 2.0**-58
TILT, STEP = 64, 1.07  # Appendix B of proofs/rime.md: the largest tilt, and the error of one step in units of 2^-30
# Suite: the order that the text names, and the bound on Lambda that it prints.
ORDERS = {3: (4096, 1634), 4: (4096, 808), 5: (4096, 1642), 6: (256, 504), 7: (4096, 1635), 8: (24, 78), 11: (4096, 724), 12: (4096, 808)}
failed = []


def check(name, value, bound, control=None):
    """value must not exceed bound, and the control, a value under a spoiled input, must exceed it."""
    print(f"  {name}: {value:.6g}, bound {bound:.8g}" + ("" if control is None else f", control {control:.6g}"))
    if not value <= bound or (control is not None and not control > bound):
        failed.append(name)


# The chance of a matrix that is not good.

def theta(s):
    """The sum over the integers x of exp(-pi x^2 / s^2), less one, so that small values keep their digits."""
    if s >= 1:
        return s * (1 + 2 * sum(mp.exp(-mp.pi * s * s * j * j) for j in range(1, 30))) - 1
    return 2 * sum(mp.exp(-mp.pi * j * j / (s * s)) for j in range(1, 30))


def ideal_excess(s, j):
    """An upper bound on the Gaussian mass of width s of an ideal lattice of index q^j in Z^256, less one."""
    r = mpf(Q) ** (mpf(j) / 256)
    tail = lambda c: -mp.log1p(-(c * mp.sqrt(2 * mp.pi * mp.e) * mp.exp(-mp.pi * c * c)) ** 256)
    best = (256 - j) * mp.log1p(theta(s)) + j * mp.log1p(theta(s / Q))
    for c in [mpf(40 + i) / 100 for i in range(0, 261, 2)] + [r / (16 * s), s / (16 * r)]:
        if c >= mpf("0.4"):
            best = min(best, tail(c) + 256 * max(mp.log(16 * c * s / r), 0), tail(c) + 256 * mp.log(max(s / r, 16 * c)))
    return mp.expm1(best)


def dual_mean(s, width):
    s1, s2, total = Q / (mp.sqrt(64 * mp.pi) * width), Q / (mp.sqrt(2 * mp.pi) * width), mpf(0)
    for j in range(256):
        first = ((1 + ideal_excess(s1, j)) / mpf(Q) ** (256 - j)) ** s["l"]
        total += binomial(256, j) * first * mp.expm1(s["k"] * mp.log1p(ideal_excess(s2, j)))
    return total + mp.expm1(s["n1"] * mp.log1p(theta(s1 / Q)) + s["n2"] * mp.log1p(theta(s2 / Q)))


def rank(vectors):
    basis = {}
    for v in vectors:
        while v:
            top = v.bit_length()
            if top not in basis:
                basis[top] = v
                break
            v ^= basis[top]
    return len(basis)


def low_bits(lanes, count):
    """The rank over GF(2) of the low bits of these lanes, as linear forms in the three pools."""
    return rank(1 << b | 1 << 60 + p + b | 1 << 119 + count + 2 * p + b for p in lanes for b in range(60))


def table():
    mp.prec = 200
    for name, s in SETS.items():
        print(f"constants of ML-DSA-{name}")
        lg = lambda x: float(mp.log(x, 2))
        mean = dual_mean(s, s["width"])
        lead = s["n2"] * log2(Q) - (s["n1"] * log2(64 * pi * s["width"] ** 2) + s["n2"] * log2(2 * pi * s["width"] ** 2)) / 2
        print(f"  mean of the dual sum: 2^{lg(mean):.2f}; the term of a uniform syndrome alone: 2^{lead:.2f}")
        check("log2 chance of a matrix that is not good", lg(mean) + 110, {65: -219, 87: -290}[name], lg(dual_mean(s, s["width"] * mpf("0.95"))) + 110)
        choices = 12 + 3 * log2(2 * s["n2"] + 1)
        check("log2 chance of a given challenge input (Lemma 6)", choices + s["n2"] * log2(64 * 8185 / Q), {65: -6000, 87: -8000}[name],
              choices + s["n2"] * log2(128 * 8185 / Q))
        p0 = 1 - (254 * s["tau"] * (s["tau"] - 1) / (510 * s["filter"])) ** 8
        check("minus the chance of a pick (Lemma 9 b)", -p0, {65: -0.9885, 87: -0.9872}[name], -(1 - (1 - p0) ** 0.5))
        check("log2 chance that 2,330 trials fail (Lemma 11)", 2330 * log2(1 - (p0 - 2**-71) / 8 * (1 - 2**-100)), {65: -443, 87: -442}[name],
              2300 * log2(1 - p0 / 8))
        challenges = binomial(256, s["tau"]) * mpf(2) ** s["tau"]
        preimages, x = mpf(2) ** (8 * s["hash"]) / challenges, mpf(2) ** -74
        print(f"  challenges: 2^{lg(challenges):.3f}")
        check("log2 chance of a table that is not balanced", lg(2 * challenges) - float(x * x * preimages / (2 + x) / mp.log(2)), -540,
              lg(2 * challenges) - float(x * x * mpf(2) ** 383 / binomial(256, 49) / 2**49 / (2 + x) / mp.log(2)))
        print(f"  bounds: SelfTargetMSIS {(Q - 1) // 16 + 1 + 2**12 * s['tau']}, MSIS {2 * (2**19 - s['beta'] - 1)} and {2 * ((Q - 1) // 16 + 1)}")
        fail = 64 * comb(s["lanes"], 4) * 2.0**-144
        check("log2 chance that Sample fails", log2(fail), {65: -120.9, 87: -119.1}[name], log2(64 * comb(s["lanes"], 3)) - 108)
        check("log2 cost of the condition of no failure", log2(-log1p(-fail) * 2**14 / (2**14 - 1)), -118.1)
        rng, g = random.Random(1), s["lanes"]
        triples = list(combinations([0, 1, 2, 3, g - 3, g - 2, g - 1], 3)) + [rng.sample(range(g), 3) for _ in range(100)]
        check("180 less the least rank of the low bits of three lanes", 180 - min(low_bits(t, g) for t in triples), 0, 240 - low_bits(range(4), g))
        lengths = {202} | {144 + 32 * n for n in range(2, 11)}
        check("programmed lengths that meet those of FIPS 204", len(lengths & {s["hash"], 64 + s["n2"] // 2}), 0)
        gram = (s["n1"] + 2 * s["n2"]) * 4**12  # at nb = 12
        step = 1 + TILT * (1 + gram / 2**48) / 2**10
        check("error of the first stored coefficient at the tilt 64 and nb = 12, in units of 2^-30", step, STEP, 1 + TILT * (1 + gram * 4**6 / 2**48) / 2**10)
        moved = (STEP * (s["tau"] + 1) * s["tau"] * (s["tau"] - 1) / 3 + TILT * s["tau"] * 1.001 / 2**10) / 2**30
        check("rounding of the moment bound", moved, 1e-4)
        check("rounding of the worst case, in units of 2^-30", 1 + sqrt(254 * s["spread"]) * 1.001 / 2**10 + s["tau"] * 1.001 / 2**10, 2**10)


# The conditions of Lemmas 4 and 8 to 11 on each row, and the cost of rejection.

def mills(x): return sqrt(pi / 2) * erfcx(x / sqrt(2))


def tails(nu, ln_m, a, zeta):
    """The logarithms of the mean of the positive part of Theta and of M G(nu)."""
    chi, wide = (ln_m - nu * nu / 2) / nu * sqrt(1 - zeta), nu / sqrt(1 - zeta)
    ln_phi, psi = -chi * chi / 2 - log(2 * pi) / 2, 1 - chi * mills(chi)
    return ln_phi + np.log(wide * psi), ln_phi + np.log(mills(chi + a * wide) - mills(chi) + a * wide * psi)


def cost(s, r, a, spoil=1.0, cells=1 << 16):
    big_l = lcm(*range(1, min(r["T"], r["N"] - r["T"] + 1) + 1))
    z = 64 * big_l**2 * r["V"]
    ln_m, zeta, budget = r["lnMZ"] / z * spoil, s["width"] ** 2 / r["V"], -r["off"] / 2**30
    m, nu0, share = exp(ln_m), sqrt(2 * r["nom"] / z), sqrt(2 * s["filter"] / s["spread"])
    mean = budget / r["tilt"]
    x_max = mean + share * (s["cap"] - mean) + (1 - share) * 0.01 / r["tilt"] + 2**-20
    nu_max, x = nu0 * sqrt(x_max), x_max * np.arange(cells // 4, cells + 1) / cells
    # G is nondecreasing, so a cell is bounded by G at its right end and the weight at its left end. The first cell is [0, x_max / 4].
    ln_g = tails(nu0 * np.sqrt(x), ln_m, a, zeta)[1] - ln_m
    g_bar = 8 * exp(budget + 0.01 + max(ln_g[0], np.max(ln_g[1:] - r["tilt"] * x[:-1])))
    ln_plus, ln_mg = tails(nu_max, ln_m, a, zeta)
    clip = exp(ln_plus) + m * D0
    flag = 3 * EPS + clip
    c_flag = a * a * flag * flag / (2 * (m - 1)) * exp(a * flag * max(1, 1 / (m - 1)))
    c_rel = exp(2 * a * clip) * (exp(ln_mg) + a * a * D0 * D0 * m * m * exp(nu_max**2) / 2)
    psi = max(h * m ** (1 - h) for h in range(1, r["T"] + 1))
    lam = QS * r["K"] * (psi * exp(256 * r["T"] * c_rel + 2 * a * clip) * (g_bar + 3 * a * a * D0 * D0) + r["T"] * (c_flag + 2 * a * EPS))
    return dict(L=big_l, Z=z, M=m, nu0=nu0, nu_max=nu_max, x_max=x_max, clip=clip, flag=c_flag, rel=c_rel, mean=g_bar,
                lam=lam * (1 + 1e-9), zeta=zeta, budget=budget)


def reach(top, den=1):
    """A bound on the size of a value of Sample."""
    m = ladder(top, den)
    return 2 ** len(m) * min(255, isqrt(144 * top // (4 ** len(m) * den))) + (sum(k * 2**l for l, k in enumerate(m)) + 1) // 2


def conditions():
    orders = [round(2 ** (k / 4)) for k in range(12, 73)]
    for suite, (order, printed) in ORDERS.items():
        s, target = SETS[TABLES[suite][0]], 256 if suite in (3, 4, 12) else 192
        print(f"suite {suite}: T N | M | nu_0 nu_max | log2 of clip, flag, release, mean | Lambda at a = {order} | best a, Lambda, bits lost at 2^-{target}"
              " | Lambda_s | log2 |e|")
        worst = spoiled = 0.0
        for r in rows(suite):
            c = cost(s, r, order, cells=1 << 18)
            loss = lambda a: cost(s, r, a, cells=1 << 13)["lam"] / (a * log(2)) + target / (a * 255 / 256)
            best = min(orders, key=loss)
            more = len(bare(r, 0)) if r["more"] else 0
            qa = QS * r["K"]
            lam_s = (qa * r["T"] + 1 + more) * ((s["n1"] + s["n2"]) * 2**-92.43 + 2**-118.1) + qa * comb(r["T"], 2) * s["n1"] * 2**-105.1
            energy = r["nom"] * c["x_max"]
            size = 2 * c["L"] * sqrt(s["n1"] * reach(32 * r["V"]) ** 2 + 32 * s["n2"] * reach(r["V"]) ** 2) * sqrt(energy) + energy + r["lnMZ"]
            print(f"  {r['T']} {r['N']} | {c['M']:.4f} | {c['nu0']:.4f} {c['nu_max']:.4f} | {log2(c['clip']):.1f} {log2(c['flag']):.1f} {log2(c['rel']):.1f} "
                  f"{log2(c['mean']):.1f} | {c['lam']:.1f} | {best} {cost(s, r, best)['lam']:.1f} {loss(best):.2f} | {lam_s:.4f} | {log2(size):.1f}")
            holds = c["clip"] <= 0.5 and c["M"] * exp(c["nu_max"] ** 2) <= 5.99 and 2**30 <= c["Z"] <= 2**46 and c["budget"] < s["cap"] * r["tilt"] \
                and c["zeta"] <= 0.5 and r["K"] > r["T"] and r["tilt"] <= TILT and r["nb"] <= 12 and r["nom"] < 2**40 and size < 2**52 and more <= 10 \
                and lam_s < 0.03 and (r["T"] + 2) * qa * 2 * EPS < 2**-32
            if not holds:
                failed.append(f"conditions, suite {suite}, {r['T']} of {r['N']}")
            worst, spoiled = max(worst, c["lam"]), max(spoiled, cost(s, r, order, 0.95)["lam"])
        check(f"largest Lambda of suite {suite}", worst, printed, spoiled)
    pairs = [(cost(SETS[65], a, 4096), cost(SETS[87], b, 4096)) for a, b in zip(rows(1), rows(3))]
    span = lambda f: "{:.3f} to {:.3f}".format(min(f(b) / f(a) for a, b in pairs), max(f(b) / f(a) for a, b in pairs))
    print(f"ML-DSA-87 over ML-DSA-65, stock pieces: the unit nu_0 {span(lambda c: c['nu0'])}; "
          f"the bound nu_max on the length of the shift {span(lambda c: c['nu_max'])}; ln M {span(lambda c: log(c['M']))}")


if __name__ == "__main__":
    table()
    conditions()
    print("failed: " + ", ".join(failed) if failed else "all bounds and controls hold")
    sys.exit(bool(failed))
