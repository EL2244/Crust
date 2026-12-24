"""The constants of proofs/rime-wider-groups.md at the four rows of Rime with group estimates.

Run: python3 rime_wider_groups_terms.py   (about a minute)

Rows are read from code/rime-wider/src/params.rs, and the lists of groups are drawn as in section 10 of
specs/rime-wider.md. Counts and the condition on widths are exact. All other figures are formed at 400 bits, with the
costs of ../rime/constants.py at the filter's bound 1,250, and printed rounded toward the side of the bound. Controls: ln M lower by 2 percent must
pass the budget, a halved noise must fail the condition on widths, and on a toy with exact masses the map of the grid
step must stay under its factor at the gap of each set and pass it at the gap of the worst set.
"""
import importlib
import itertools
import re
import sys
from fractions import Fraction
from hashlib import shake_256
from math import ceil, comb, floor, lcm
from pathlib import Path

import numpy as np
from mpmath import exp, log, mp, mpf, pi, sqrt

CALC = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(CALC / "rime"))
rime = importlib.import_module("constants")
mp.prec = 400
rime.SETS[65] = (1183, 49, 50, 112896, 4, 1280, 1536)      # the filter at 1,250 gives the root 50
ES, QS, A, two = rime.ES, rime.QS, rime.A, mpf(2)
RHO2 = (Fraction(72, 10) ** 2, Fraction(1475, 1000) ** 2)
PARTS, GAP, TRIALS = (1280, 1536), Fraction(1, 1024), 4096
VECTOR, MASK = 2816 * two ** mpf("-92.43") + two ** mpf("-118.1"), two ** mpf("-105.1")
real = lambda x: mpf(x.numerator) / x.denominator
up = lambda x, d: ceil(x * 10**d) / 10**d
down = lambda x, d: floor(x * 10**d) / 10**d
lg = lambda x: log(x, 2)
bad = []


def check(text, holds):
    bad.extend([] if holds else [text])
    print(("  ok   " if holds else "  FAIL ") + text, flush=True)


def theta(w):
    """The error of Poisson summation at the variance w, with the terms from the 200th on bounded by a geometric sum."""
    r = exp(-2 * pi**2 * w)
    return 2 * (sum(r ** (k * k) for k in range(1, 200)) + r ** 40000 / (1 - r))


def groups(T, N, size, count):
    """The list of groups as sets of bits."""
    if count == 0:
        return [sum(1 << p for p in g) for g in itertools.combinations(range(N), size)]
    stream, out = iter(shake_256(b"rime-wider/groups" + bytes([T, N, size]) + count.to_bytes(4, "little")).digest(64 * count * size)), []
    for _ in range(count):
        g = 0
        while g.bit_count() < size:
            b = next(stream)
            if b < 256 - 256 % N:
                g |= 1 << (b % N)
        out.append(g)
    return out


def missing(T, N, listed):
    """The least and the largest number of draws that miss a set of T - 1 parties."""
    G = np.array(listed, np.uint64)
    counts = [int(np.count_nonzero((G & np.uint64(sum(1 << p for p in c))) == 0)) for c in itertools.combinations(range(N), T - 1)]
    return min(counts), max(counts)


def grid_terms(rho2, piece, noise, most):
    """For one coefficient, over all counts of draws up to most: the logarithm of the factor of the grid step, and of a lower
    bound on the total weight of the map."""
    base = rho2 - real(GAP)
    w = 1 / (1 / noise + max(rho2**2 / real(GAP), piece**2 / (piece - base)) / noise**2)
    last, t_w, t_rho = theta(piece - base), theta(w), theta(rho2)
    factor = log(1 + theta(4096 * base)) - log(1 - t_rho) - log(1 - theta(4 * base / rho2)) + log(1 + last) + most * log(1 + t_w) + log(1 + t_rho)
    low = log(1 - last) + most * log((1 - t_w) / (1 + t_w)) + log((1 - t_rho) / (1 + t_rho))
    return factor, low, w


def toy(count, widen):
    """The largest ratio of the true mass of (s, estimates) to the map's, by exact sums, for rho^2 at the width that 21 draws leave."""
    piece, noise = 1.6, 20.0
    rho2 = 1 / (1 / piece + 21 / noise)
    star = 1 / (1 / piece + count / noise)
    base = rho2 - 1 / 1024
    gap = star - base if widen else 1 / 1024
    gauss = lambda x, v: np.exp(-x * x / (2 * v)) / np.sqrt(2 * np.pi * v)
    s, e = np.arange(-14, 15), np.arange(-50, 51)
    total = np.arange(-64 * count, 64 * count + 1)      # the sum of the estimates, which fixes the centre
    noise_sum = np.array([1.0])
    for _ in range(count):
        noise_sum = np.convolve(noise_sum, gauss(e, noise) / gauss(e, noise).sum())
    joint = np.zeros((len(s), len(total)))
    for a, v in enumerate(s):
        at = (v + 14) * count
        joint[a, at:at + len(noise_sum)] = gauss(v, piece) / gauss(s, piece).sum() * noise_sum
    mass, centre = joint.sum(0), total * star / noise
    x = np.arange(-64 * 12, 64 * 12) / 64
    px, fr = gauss(x, base) / gauss(x, base).sum(), np.arange(64) / 64
    y = np.arange(-60, 61)
    weight = np.array([(mass[:, None] * gauss(y[None, :] - f - centre[:, None], gap)).sum() for f in fr])
    worst = 0.0
    for a in range(9, 20):                                                        # |s| up to 5
        for b in np.nonzero(joint[a] > 1e-12)[0]:
            step = s[a] - np.floor(x) - (x - np.floor(x)) - centre[b]
            mapped = mass[b] * (px * gauss(step, gap) / weight[np.round((x - np.floor(x)) * 64).astype(int)]).sum()
            worst = max(worst, joint[a, b] / mapped)
    factor, low, _ = grid_terms(mpf(rho2), mpf(piece), mpf(noise), 21)
    return worst, float(exp(factor)), weight.min() / float(1 + theta(mpf(gap))), float(exp(low) / (1 + theta(real(GAP))))


text = (CALC.parent / "rime-wider" / "src" / "params.rs").read_text().split("const OWN_GROUPS")[1].split("];\n\n")[0]
text = re.sub(r"//.*", "", text.split("= [", 1)[1])
rows = [[int(v.replace("_", "")) for v in r.replace("\n", " ").split(",")] for r in re.findall(r"\[([-\d_,\s]+)\]", text)]
assert len(rows) == 4 and all(len(r) == 18 for r in rows)
rate_top = 1 + theta(real(GAP))
for T, N, size, count, _, _, p1, p2, n1, n2, K, V, hid, lnMZ, nom, tilt, off, nb in rows:
    listed = groups(T, N, size, count)
    least, most = missing(T, N, listed)
    piece, noise = (Fraction(p1, 256), Fraction(p2, 256)), (Fraction(n1, 256), Fraction(n2, 256))
    L = lcm(*range(1, min(T, N - T + 1) + 1))
    Z, r = 64 * L * L * V, rime.row(T, N, K, V, lnMZ, nom, tilt, -off, nb, 1)
    print(f"{T} of {N}: {len(listed)} draws of groups of {size}, of which {least} to {most} miss a set of {T - 1}; K {K}, L {L}")
    slack = [1 / rho2 - 1 / p - most / v for rho2, p, v in zip(RHO2, piece, noise)]
    check(f"widths: 1/rho^2 less the largest precision is {float(slack[0]):.1e} and {float(slack[1]):.1e}, both at least 0", min(slack) >= 0)
    check("control: with the noise halved both are negative", all(1 / rho2 - 1 / p - 2 * most / v < 0 for rho2, p, v in zip(RHO2, piece, noise)))
    check("sizes: T < N and groups of at most N - T + 1 parties", 2 <= T < N and size <= N - T + 1)
    firsts, seconds = (piece[0], noise[0], Fraction(32 * V)), (piece[1], noise[1], Fraction(V))
    check("C4: V > V_0, 2K + 3 > T, and the variances of pieces, noises and nonces lie in the range of Sample",
          V > 2 * 1183**2 and 2 * K + 3 > T and all(Fraction(1, 4) <= v <= 496 * 4**12 for v in firsts) and all(Fraction(1, 4) <= v <= 496 * 4**10 for v in seconds))
    wide = 13 * sqrt(real(piece[0]))
    check("on outputs of Sample a scaled share lies under 2^28 and an estimate under 2^23",
          L * comb(N - 1, T - 1) * wide < 2**28 and comb(N - size, T - 1) * wide + 13 * sqrt(real(noise[0])) < 2**23)
    W = 49 * 2**nb
    e_max = 2 * L * 13 * W * (1280 * sqrt(32 * V) + 8 * 1536 * sqrt(V)) + (1280 + 2 * 1536) * W * W + lnMZ
    check(f"C1: Z is 2^{float(lg(Z)):.1f}, in 2^30 to 2^46, and M > 1; |e| is at most 2^{up(lg(e_max), 1)}, under 2^63", 2**30 <= Z < 2**46 and r["M"] > 1 and e_max < 2**63)
    budget = mpf(-off) / 2**30
    check(f"C2: tilt {tilt} is at most 64, the budget {float(budget):.2f} is under 4 times the tilt, and 2 nb = {2 * nb} is at most 29",
          tilt <= 64 and budget < 4 * tilt and 2 * nb <= 29)
    un = mpf(4352 * 4**nb) * 2**40 / nom + 1
    check(f"words of KeyCheck: gram 2^{up(lg(mpf(4352 * 4**nb)), 1)} and 64 un 2^{up(lg(64 * un), 1)} lie under 2^63, and line 6 at 2^{up(lg(2 * 112896 * 127 * un**2), 1)} under 2^127",
          4352 * 4**nb < 2**63 and 64 * un < 2**63 and 2 * 112896 * 127 * un**2 < 2**127 and (49 * un / 1024 + 2**32) ** 2 < 2**127 and tilt * 49 * un / 1024 < 2**62)
    check(f"C3: clipped mass 2^{up(lg(r['clip']), 1)} <= 1/2, e_s M exp(nu_max^2) {up(ES * r['M'] * exp(r['numax']**2), 3)} <= 6",
          r["clip"] <= 0.5 and ES * r["M"] * exp(r["numax"] ** 2) <= 6)
    check(f"M {float(r['M']):.4f}, nu_max {up(r['numax'], 4)}, log2 of flag {up(lg(r['flag']), 1)}, release {up(lg(r['rel']), 1)}, mean cost {up(lg(r['mean']), 1)}; "
          f"Lambda {up(r['Lam'], 0):.0f} <= 1640; factor of the flip {up(1 + ES**2 / (r['M'] - 1), 2)}", r["Lam"] <= 1640)
    spoiled = rime.row(T, N, K, V, lnMZ, nom, tilt, -off, nb, mpf("0.98"))["Lam"]
    check(f"control: with ln M lower by 2 percent Lambda is {float(spoiled):.0f}, above 1640", spoiled > 1640)
    terms = [grid_terms(real(a), real(b), real(c), most) for a, b, c in zip(RHO2, piece, noise)]
    lam_grid = sum(n * t[0] for n, t in zip(PARTS, terms))
    rate = exp(min(t[1] for t in terms)) / rate_top
    miss = 2816 * (1 - rate) ** TRIALS
    check("theta is under 1 at W and at the piece's variance less sigma_0^2", all(theta(t[2]) < 1 and theta(real(p - a + GAP)) < 1 for t, p, a in zip(terms, piece, RHO2)))
    check(f"grid step over all sets: least W {down(min(t[2] for t in terms), 2)}, Lambda_grid 2^{up(lg(lam_grid), 1)} <= 2^-49, "
          f"rate {down(rate, 4)}, all {TRIALS} trials fail with chance 2^{up(lg(miss), 1)} <= 2^-470", lam_grid <= two**-49 and miss <= two**-470)
    QA = QS * K
    keys = (1 + most) * VECTOR + comb(N, 2) * 1536 * MASK
    plain, bound = T * QA * VECTOR + keys + 4 * T * T * QS * 1280 * MASK, T * QA * VECTOR + keys + K * T * T * QS * 1280 * MASK
    check(f"Lambda_s {up(plain, 4)}, or {up(bound, 4)} with bound sessions, under 0.01; e_s^((T+2)Q_a) is 1 + 2^{up(lg(ES**((T + 2) * QA) - 1), 1)}",
          bound < mpf("0.01") and ES ** ((T + 2) * QA) < 1 + two**-34)
    for name, eps in (("2^-128", two**-128), ("2^-192", two**-192)):
        loss = lambda y: lg(exp(plain) * (exp(r["Lam"] / A) * (ES ** ((T + 2) * QA) * exp(lam_grid) * y * eps) ** (1 - mpf(1) / 4080)) ** (1 - two**-14) / eps)
        print(f"       bits lost at an advantage of {name}: {up(loss(1), 2)} on grid MLWE, {up(loss(1 + ES**2 / (r['M'] - 1)), 2)} on SelfTargetMSIS for the released win")
print("toy of the grid step, a piece of variance 1.6 and up to 21 noises of variance 20: draws | largest ratio of masses | factor | least chance of a trial | its bound")
for count in (0, 10, 20, 21):
    ratio, factor, chance, floor_ = toy(count, True)
    check(f"{count} | {ratio:.7f} | {factor:.7f} | {chance:.7f} | {floor_:.7f}", ratio <= factor and chance >= floor_)
ratio, factor, _, _ = toy(20, False)
check(f"control: 20 draws at the gap 2^-10 of the worst set give the ratio {ratio:.3g}, above the factor", ratio > factor)
print("failed: " + "; ".join(bad) if bad else "all bounds and controls hold")
sys.exit(bool(bad))
