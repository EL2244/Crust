#!/usr/bin/env python3
"""Figures of the proof of Nilas (proofs/nilas.md), for the rows of specs/nilas.md.

Run: python3 nilas_proof.py           prints each figure and whether its condition holds
     python3 nilas_proof.py --plant   changes one constant at a time; each change must fail a condition
It needs mpmath. Logarithms are base 2.
"""
import re
import sys
from pathlib import Path
from mpmath import mp, mpf, binomial, ceil, exp, floor, inf, log, nsum, pi, sqrt, cos

mp.prec = 400
q = 8380417
GAMMA2 = (q - 1) // 32
L2 = lambda x: log(mpf(x), 2)


def rows():
    """The rows of Table 1 of the specification."""
    out = []
    for line in (Path(__file__).parents[3] / "specs" / "nilas.md").read_text().splitlines():
        f = [x.strip() for x in line.strip("|").split("|")]
        if len(f) == 10 and re.fullmatch(r"\d+", f[0]):
            w = lambda s: [int(x) for x in s.split(", ")]
            n = lambda s: int(s.replace(",", ""))
            out.append(dict(t=n(f[0]), s=([1, 7], w(f[1])), y=(w(f[2]), w(f[3])), bw=n(f[4]), B=n(f[6]), L=n(f[7])))
    return out


def theta_tail(s):
    """2 (exp(-2 pi^2 s^2) + exp(-8 pi^2 s^2) + ...): the error of Poisson summation at width s."""
    return 2 * nsum(lambda p: exp(-2 * pi**2 * s * s * p * p), [1, inf])


def width(u):
    return mpf("12.8") * sqrt(sum(x * x for x in u))


def base_excess(cut):
    """log of the largest ratio of the table's masses to those of the Gaussian of width 12.8."""
    r = lambda k: exp(-mpf(25) * k * k / 8192)
    z = 1 + 2 * sum(r(k) for k in range(1, cut + 1))
    whole = 1 + 2 * nsum(r, [1, inf])
    zero = 1 - 2 * sum(floor(2**128 * r(k) / z) for k in range(1, cut + 1)) / mpf(2) ** 128
    return log(max(whole / z, zero * whole))


def coefficient_excess(u, base):
    """x1 + k x2 has mass at most (1 + tail(s1 s2/s)) (1 + tail(s)) times the Gaussian's of width s."""
    total, s = len(u) * base, mpf("12.8")
    for k in u[1:]:
        wide = sqrt(s * s + (k * mpf("12.8")) ** 2)
        total += theta_tail(s * mpf("12.8") / wide) + theta_tail(wide)
        s = wide
    return total


def figures(cut=143, rounding=2, slack=25, worst=2402, shift=(3280, 4), sigma0=(25.9, 7.2), budget=1, top=4092, wide=4089):
    R, ok = rows(), []

    def show(name, value, holds):
        ok.append(bool(holds))
        print(f"{'pass' if holds else 'FAIL'}  {name}: {mp.nstr(value, 7)}")

    show("rows read", len(R), 1 <= len(R) <= 8)
    eps0 = theta_tail(mpf(rounding))
    rnd = 2816 * log((1 + eps0) / (1 - eps0))
    show("log eps_0 < -112.9", L2(eps0), L2(eps0) < -112.9)
    show("log eps_rnd < -100.4", L2(rnd), L2(rnd) < -100.4)
    base = base_excess(cut)
    size = (1280, 1536)
    tab = max(sum(size[i] * coefficient_excess(r[v][i], base) for i in (0, 1)) for r in R for v in "sy")
    show("log eps_tab < -77", L2(exp(tab) - 1), L2(exp(tab) - 1) < -77)
    post = [[sqrt(1 / (1 / width(r["s"][i]) ** 2 + budget * r["B"] / (width(r["y"][i]) ** 2 - 4))) for i in (0, 1)] for r in R]
    least = [min(p[i] for p in post) for i in (0, 1)]
    show("least posterior width, first part >= 26", least[0], least[0] >= 26)
    show("least posterior width, second part >= 7.5", least[1], least[1] >= 7.5)
    show("cap is floor(B/49), below 2^13", max(r["L"] for r in R), all(r["L"] == r["B"] // 49 < 2**13 for r in R))
    d9 = [theta_tail(s / 9) for s in least]
    show("log delta_9, first part < -236", L2(d9[0]), L2(d9[0]) < -236)
    show("log delta_9, second part < -18.7", L2(d9[1]), L2(d9[1]) < -18.7)
    k9 = exp(sum(size[i] * log((1 + d9[i]) / (1 - eps0)) for i in (0, 1)))
    L, U, Q, T = mpf(2) ** 13, mpf(2) ** 40, mpf(2) ** 128, 128
    show("K_9 < 1.0035", k9, k9 < 1.0035)
    show("K < 1.004", k9 * exp((L + 1) * tab + 2 * L * rnd), k9 * exp((L + 1) * tab + 2 * L * rnd) < 1.004)
    lam = (L + 1) * U * (mpf(2) ** -77 + 2 * mpf(2) ** -100.4)
    show("log ln Lambda < -23", L2(lam), L2(exp(lam) - 1) < -23)
    join = [1 / mpf(sigma0[i]) ** 2 + 1 / (mpf((26, 7.5)[i]) ** 2 - mpf(sigma0[i]) ** 2) for i in (0, 1)]
    show("1/sigma_0^2 + 1/sigma'^2 <= 1/4", max(join), max(join) <= 0.25 and min(join) > 0)
    mass = max(1 / (width(r["y"][0]) * sqrt(2 * pi)) + mpf(1) / q for r in R)
    show("log of the largest mass of a coefficient of y < -12", L2(mass), L2(mass) < -12)
    near = lambda b: 2 * floor(2 * GAMMA2 + mpf(q) / 2**b + 1) + 1
    spread = sum(binomial(256, j) * mpf(2) ** (-42 * j) for j in range(257))
    entropy = 16 * sum(sqrt((near(r["bw"]) / q) ** 1536 * spread) for r in R)
    row = sqrt((near(min(r["bw"] for r in R)) / q) ** 1536 * spread)
    show("log of the root of p for one row < -2269.8", L2(row), L2(row) < -2269.8 and L2(128 * row) < -2262)
    show("log of the mass of a point, all rows < -2262", L2(entropy), L2(entropy) < -2262 and near(23) > q / 8)
    err = max(abs(mp.nint(2**16 * cos(pi * k / 256)) - 2**16 * cos(pi * k / 256)) for k in range(512))
    show("49 table errors <= slack", 49 * err, 49 * mpf("0.5") <= slack and err <= 0.5)
    most = (49 * 2**16 + sqrt(2) * (slack + mpf("24.5"))) ** 2 / 2**32
    show("largest charge <= worst case", most, most <= worst)
    deficit = 49 * (4096 - top)
    low = 6 * binomial(256, 49) * binomial(deficit - 1 + 49, 49) * (mpf(2046) / q) ** 49
    show("log of the chance of a large low part < -236", L2(low), L2(low) < -236)
    show("log of the mass of t1 < -15357", 1536 * L2(mpf(2**13) / q), 1536 * L2(mpf(2**13) / q) < -15357)
    first, second = 524091 + 49 * shift[0], 2 * GAMMA2 + 1 + 49 * top + 49 * shift[1]
    show("norms under a planted key <= 724481", 524091 + 49 * wide, 524091 + 49 * wide <= 724481)
    show("norms under a short shift <= 724481", max(first, second), max(first, second) <= 724481)
    show("norm in Theorem A = 724481", 2 * GAMMA2 + 1 + 49 * 2**12, 2 * GAMMA2 + 1 + 49 * 2**12 == 724481)
    collide, run = Q * Q * mpf(2) ** -513, Q * (L + 1) * (mpf(2) ** -384 + (T + 1) * mpf(2) ** -512)
    hashes = collide + U * run
    sets = L * (Q + L) * mpf(2) ** -2262
    show("log of the small terms of Theorem A < -202", L2(hashes + U * 1.004 * sets), L2(hashes + U * 1.004 * sets) < -202)
    small = collide + exp(lam) * (U * (run + U * sets + mpf(2) ** -190) + U * U * mpf(2) ** -15357)
    show("log of the small terms of Theorem B < -149", L2(small), L2(small) < -149)
    D, hidden = mpf(2) ** 40, (L + 1) * (mpf(2) ** -384 + mpf(2) ** -511)
    Qc = mpf(2) ** 80
    col, pad = (2 * sqrt(2 * D * Q) + Qc) ** 2 * (Q + Qc) * mpf(2) ** -512, 2 * pi * sqrt(3 * (Q + Qc)) * (sqrt(D * Q) + Qc) * mpf(2) ** -256
    show("log eps_col < -212", L2(col), L2(col) < -212)
    show("log x_pad < -104", L2(pad), L2(pad) < -104)
    show("log x_hide < -79", L2(2 * sqrt(2 * U * D * Q * hidden)), L2(2 * sqrt(2 * U * D * Q * hidden)) < -79)
    gap = [sqrt(49 * mpf(8192) ** 2 / 12 + r["t"] * (width(r["y"][1]) ** 2 + 49 * width(r["s"][1]) ** 2 + (mpf(q) / 2 ** r["bw"]) ** 2 / 12)) for r in R]
    show("deviation of c t0, near 16,600", sqrt(49 * mpf(8192) ** 2 / 12), abs(sqrt(49 * mpf(8192) ** 2 / 12) - 16600) < 100)
    show("largest deviation of the gap, near 20,000", max(gap), 19000 < min(gap) and max(gap) < 21000)
    return all(ok)


if __name__ == "__main__":
    if "--plant" in sys.argv:
        plants = [dict(cut=120), dict(rounding=1.8), dict(slack=24), dict(worst=2401), dict(shift=(4090, 4)),
                  dict(shift=(3280, 5)), dict(sigma0=(25.9, 7.3)), dict(budget=1.01), dict(top=4091), dict(wide=4090)]
        print("no plant")
        if not figures(): sys.exit("a check fails with no plant")
        caught = []
        for p in plants:
            print("plant", p)
            caught.append(not figures(**p))
        print("plants caught:", sum(caught), "of", len(plants))
        sys.exit(0 if all(caught) else 1)
    sys.exit(0 if figures() else 1)
