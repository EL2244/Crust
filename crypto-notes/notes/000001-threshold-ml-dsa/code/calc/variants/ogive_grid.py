"""Checks the draw on a grid of specs/ogive.md: constants, ranges, the error of Round and the sums of section 2 in proofs/ogive-integers.md.

Run: python3 ogive_grid.py   (about two minutes)
It reads the rows from the crate, holds a twin of Round against exact weights and against the crate's vectors, and computes the divergence of First again
with rime/sampler.py. Each group of checks has a control that fails.
"""
import importlib
import re
import sys
from hashlib import shake_256
from math import comb, factorial
from multiprocessing import Pool
from pathlib import Path
from random import Random

from mpmath import exp, log, mp, mpf, pi, sqrt

HERE = Path(__file__).absolute().parent
sys.path.insert(0, str(HERE.parent / "rime"))
sampler = importlib.import_module("sampler")

mp.prec = 400
Q, CELL, ONE, A, ok = 8380417, 523776, 2**127, 2**14, []
CRATE, U, two, lg = HERE.parents[1] / "ogive", mpf(2)**-127, lambda x: mpf(2)**x, lambda x: float(log(x, 2))
INV = [ONE // factorial(k) for k in range(16)]


def check(name, holds):
    ok.append(bool(holds))
    print("ok  " if holds else "FAIL", name, flush=True)


def mul(a, b):
    a1, a0, b1, b0 = a >> 64, a % 2**64, b >> 64, b % 2**64
    x = 2 * a1 * b1 + (a1 * b0 >> 63) + (a0 * b1 >> 63)
    assert x < 2**128
    return x


def Exp(x, s, n, up=True):
    x2, ev, od = mul(x, x), INV[2 * n], INV[2 * n + 1]
    for k in range(n - 1, -1, -1):
        ev, od = INV[2 * k] + mul(ev, x2), INV[2 * k + 1] + mul(od, x2)
    od = mul(od, x)
    p, m = ev + od, ev - od
    for _ in range(s):
        p, m = mul(p, p) if up else 0, mul(m, m)
    return p, m


class Grid:
    def __init__(g, V, L, c, h=None, bits=112):
        g.V, g.L, g.c, g.N, g.D, g.KAP, g.bits = V, L, c, 16 * L, CELL // L, 2**155 // (2 * V), bits
        g.h = h or next(h for h in range(1, 99) if (h * g.D)**2 >= 144 * V)
        g.gam, g.lam = Exp(g.scale(g.D**2) >> 4, 5, 7, False)[1], Exp(g.scale(2 * g.D), 0, 7)[1]
        g.c0 = mul(c << 63, Exp(g.scale(g.D**2) >> 6, 4, 7, False)[1])

    def scale(g, x): return x * g.KAP >> 28

    def side(g, w, a, cx, Tm, g1, g2):
        w, a, out = mul(w, Tm) if cx == 0 else w, mul(a, g.lam) if cx == 0 else mul(a, Tm) if cx == 1 else a, []
        for i in range(g.h):
            out.append(w >> 127 - g.bits)
            w, a = mul(w, a), mul(a, g1 if cx == i + 2 else g2 if cx == i + 1 else g.gam)
        return out

    def weights(g, centre):
        """The 2 h points of Round with their weights, in the order of the sums."""
        D, h, k0 = g.D, g.h, min(centre // g.D, g.N - 1)
        s = centre - k0 * D
        t = 2 * s - D
        p, m = Exp(g.scale(abs(D * t)) >> 5, 4, 5)[::1 if t >= 0 else -1]
        w = mul(g.c0, Exp(g.scale(t * t) >> 6, 4, 4, False)[1])
        cu, cd = min(g.N - 1 - k0, h), min(k0 + 1, h)
        Tp, Tm = Exp(g.scale(2 * (D - s + cu * D if cu < h else s + cd * D) + 1), 0, 3)
        g1, g2 = mul(g.gam, Tm), mul(mul(g.gam, g.lam), Tp)
        W = g.side(mul(w, m), mul(mul(g.gam, m), m), cd, Tm, g1, g2) + g.side(mul(w, p), mul(mul(g.gam, p), p), cu, Tm, g1, g2)
        return [k0 - i for i in range(h)] + [k0 + 1 + i for i in range(h)], W

    def exact(g, y): return g.c * two(-64) * exp(-mpf(y)**2 / (2 * g.V))
    def point(g, k): return k * g.D + k // g.N


def exp_error(x, s, n):
    """The relative error of both values of Exp on an argument of at most x that is low by at most 4 units."""
    first = (x**(2 * n + 2) / factorial(2 * n + 2) * exp(x) + (12 * n + 28) * U) * exp(x)
    return mpf("1.001") * 2**s * (first + 4 * U * exp(2**s * x))


def bounds(g):
    kap, D, h = mpf(1) / (2 * g.V), g.D, g.h
    kd, tau, ripple = kap * D * D, kap * (2 * (h + 1) * D + 1), 2 * sum(exp(-2 * pi**2 * k * k * g.V / D**2) for k in range(1, 9))
    mean = g.c * two(-64) * sqrt(2 * pi * g.V) / D
    delta = mpf("1.001") * (exp_error(kd / 64, 4, 7) + exp_error(kd / 64, 4, 4) + (2 * h + 1) * (exp_error(kd / 32, 4, 5) + exp_error(tau, 0, 3))
                            + h * h * exp_error(kd / 16, 5, 7) + h * exp_error(2 * kap * D, 0, 7))
    alpha, mu, phi = two(-g.bits) + 16 * (h + 2)**2 * U, 2 * sum(g.exact(k * D) for k in range(h, h + 40)), 1 - mean * (1 + ripple)
    beta = delta + 2 * h * alpha + mu
    place = A / mpf(A - 1) * (A * delta**2 / 2 * exp(A * delta) + 2 * h * alpha + mu + A * beta**2 / (2 * phi) * exp(A * beta / phi)) if phi > 0 else mp.inf
    gap = g.c * two(-64) * (kap + sqrt(2 * kap / mp.e) + (1 + sqrt(pi * kap) / 2) / D) + two(-999)
    return dict(kd=kd, tau=tau, delta=delta, alpha=alpha, mu=mu, phi=phi, place=place, kept=(mean * (Q - 1) / Q)**1536, least=(mean * (1 - ripple) - gap)**1536)


def rows(params, heights):
    ints = lambda s: [int(x.replace("_", "")) for x in re.findall(r"\d[\d_]*", s)]
    table = lambda text, name, w: (lambda x: [x[i:i + w] for i in range(0, len(x), w)])(ints(text[text.index(name):].split("= [", 1)[1].split("];")[0]))
    c = dict(table(heights, "const HEIGHT", 2))
    return [(x[0], x[4], x[6], c[x[4]]) for x in table(params, "const THREE", 12) if x[6]] + [(x[0], x[3], x[5], c[x[3]]) for x in table(params, "const PAIRS", 11) if x[5]]


if __name__ == "__main__":
    ROWS = rows(*((CRATE / "src" / f).read_text() for f in ("params.rs", "round.rs")))
    grids = {n: Grid(V, L, c) for n, V, L, c in ROWS if n in (7, 10, 15, 16)}
    every = lambda f, **k: all(f(Grid(**{**dict(V=g.V, L=g.L, c=g.c, h=g.h), **{n: x(g) for n, x in k.items()}})) for g in grids.values())
    none = lambda f, **k: every(lambda g: not f(g), **k)
    print("1. constants and ranges")
    check("rows 7 to 12, 15 and 16 of the crate lie on four grids", [r[0] for r in ROWS] == [7, 8, 9, 10, 11, 12, 15, 16] and {r[1:] for r in ROWS} == {(g.V, g.L, g.c) for g in grids.values()})
    for n, g in grids.items():
        b = bounds(g)
        print(f"row {n}: V {g.V}, L {g.L}, D {g.D}, h {g.h}, c {g.c} | kept {float(b['kept']):.3f}, on any matrix {float(b['least']):.3f} | log2 of delta, alpha, mu, phi, a place: "
              + ", ".join(f"{lg(b[x]):.1f}" for x in ("delta", "alpha", "mu", "phi", "place")))
    rule = lambda g: g.c == int((1 - two(-20)) * 2**64 / sum(exp(-mpf(k * g.D)**2 / (2 * g.V)) for k in range(-40, 41))) and bounds(g)["phi"] >= two(-20)
    check("c follows its rule, and a place fails with chance 2^-20 or more", every(rule))
    check("control seen to fail: c higher by one, or by 2^-19", none(rule, c=lambda g: g.c + 1) and none(lambda g: bounds(g)["phi"] > 0, c=lambda g: g.c + (g.c >> 19)))
    check("a draw is kept with chance 0.06 or more, also on any matrix", every(lambda g: min(bounds(g)["kept"], bounds(g)["least"]) >= mpf("0.06")))
    check("control seen to fail: c lower by 2^-8", none(lambda g: bounds(g)["kept"] >= mpf("0.06"), c=lambda g: g.c - (g.c >> 8)))
    widths = lambda g: CELL % g.L == 0 and g.N * g.D + 1 == Q and 2 * g.h < g.N and g.KAP < 2**128 and 2**14 <= g.D + 16 and g.D * Q < 2**70 and bounds(g)["kd"] < 2 * log(2) \
        and bounds(g)["tau"] <= two(-8) and g.h * g.D + 1 < 2**18 and g.D**2 < two(mpf("29.1")) and 32 * g.V <= 496 * 4**12
    check("the arguments of Exp and all integers lie in their widths", every(widths))
    check("control seen to fail: a variance lower by a third", none(widths, V=lambda g: 2 * g.V // 3 - 10**7))

    print("2. the error of Round")
    check("a place errs by under 2^-103", every(lambda g: bounds(g)["place"] < two(-103)))
    check("control seen to fail: coins of 12 bytes, or one point less on each side", none(lambda g: bounds(g)["place"] < two(-103), bits=lambda g: 96) and none(lambda g: bounds(g)["place"] < two(-103), h=lambda g: g.h - 1))
    rng = Random(1)

    def within(g, spoil=0):
        b, near = bounds(g), [x % Q for k in range(-g.h - 1, g.h + 2) for x in (g.point(k) - 1, g.point(k), g.point(k) + 1, g.point(k) + g.D // 2)]
        for centre in near + [rng.randrange(Q) for _ in range(150)]:
            ks, W = g.weights(centre)
            r = [g.exact(g.point(k) - centre) for k in ks]
            if not all(x * (1 - b["delta"]) - b["alpha"] <= (w + spoil) * two(-112) <= x * (1 + b["delta"]) for x, w in zip(r, W)) or max(abs(g.point(k) - centre) for k in ks) > g.h * g.D + 1:
                return False
        return True
    check("the twin's weights lie in their intervals around the long gap and at random centres", all(map(within, grids.values())))
    check("control seen to fail: one unit of 2^-112 more", not any(within(g, 1) for g in grids.values()))

    def vectors(spoil=0):
        out = []
        for n, g in grids.items():
            for centre in (0, 1, g.D - 1, 2 * g.D + g.D // 3, Q // 3 + 17, Q // 2, Q - 3 * g.D, Q - g.D - 1, Q - 2, Q - 1):
                W = g.weights(centre)[1]
                out.append(f"row {n} centre {centre} = " + shake_256(b"".join((sum(W[:i + 1]) + spoil).to_bytes(14, "little") for i in range(len(W)))).hexdigest(32))
        return out
    stored = [x for x in (CRATE / "vectors" / "round.txt").read_text().splitlines() if not x.startswith("#")]
    check("the twin meets the 40 vectors of the crate", vectors() == stored and len(stored) == 40)
    check("control seen to fail: sums higher by one", not set(vectors(1)) & set(stored))

    print("3. First, pads and the sums")
    with Pool(4) as pool:
        first = pool.map(sampler.line, [str(32 * g.V) for g in grids.values()])
    print("First at 32 V: log2 of the divergence of a value, and range in deviations:", "; ".join(f"{d:.2f}, {r:.1f}" for d, r in first))
    value, tie = two(mpf("-92.43")), 64 * comb(20, 4) * two(-144)
    check("a value of First errs by at most 2^-92.43, and four ties have chance under 2^-125.7", all(d <= -92.43 for d, _ in first) and tie < two(mpf("-125.7")))
    check("control seen to fail: 2^-34 of mass moved in a table", sampler.line("13998/256", 2**70)[0] > -92.43)
    short = lambda L, room: sum(comb(room, k) * (mpf(256 // L * L) / 256)**k * (mpf(256 % L) / 256)**(room - k) for k in range(768))
    check(f"the digits of a pad run out with chance 2^{lg(short(22, 1100)):.0f} and 2^{lg(short(24, 1100)):.0f}", max(short(22, 1100), short(24, 1100)) < two(-430))
    check("control seen to fail: 900 bytes", min(short(22, 900), short(24, 900)) > two(-430))

    def nonce(g, draws=None):
        d = 1280 * value + 1536 * bounds(g)["place"] + mpf("1.02") * tie
        eps = exp((A - 1) * d) - 1
        return draws * d if draws else log(1 + eps / (bounds(g)["least"] * (1 - tie) - A * sqrt(d / 2) - eps)) / (A - 1)
    three = lambda x: (3 * two(70) + 1) * (x + 8 * value + two(-137) + two(-92) + two(-90)) + 6 * two(70) * 640 * two(mpf("-105.1"))
    pairs = lambda x, K: 2 * two(64) * K * x + 2816 * value + two(mpf("-118.1")) + two(64) * K * 1280 * two(mpf("-105.1"))
    print("a kept nonce, in values of 2^-92.43:", "; ".join(f"row {n}: {float(nonce(g) / value):.0f}" for n, g in grids.items()))
    print("Lambda_s:", "; ".join(f"row {n}: {float(three(nonce(grids[n]))):.5f}" for n in (7, 10)) + "; " + "; ".join(f"row {n}: {float(pairs(nonce(grids[n]), K)):.5f}" for n, K in ((15, 12), (16, 9))),
          f"| on cells {float(three(2816 * value + two(mpf('-118.1')))):.5f}; {float(pairs(2816 * value + two(mpf('-118.1')), 12)):.5f}")
    check("three signers: a nonce costs less than on cells, and Lambda_s < 0.002", all(nonce(grids[n]) < 2816 * value and three(nonce(grids[n])) < mpf("0.002") for n in (7, 10)))
    check("two pairs: Lambda_s < 0.002", pairs(nonce(grids[15]), 12) < mpf("0.002") and pairs(nonce(grids[16]), 9) < mpf("0.002"))
    check("control seen to fail: all 1,024 draws counted", three(nonce(grids[7], 1024)) > mpf("0.002") and pairs(nonce(grids[16], 1024), 9) > mpf("0.002"))
    e = lambda nb: 2 * (1280 * 13 * sqrt(32 * 222800000) + 8 * 1536 * 2**18) * 49 * 2**nb + (1280 + 2 * 1536) * (49 * 2**nb)**2 + 6652 * 10**6
    check(f"the integer e of Accept stays under 2^{int(lg(e(6))) + 1}", e(6) < two(45) and max(r for _, r in first) <= 13)
    check("control seen to fail: shares one bit wider", e(7) > two(45))
    sys.exit(not all(ok))
