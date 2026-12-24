#!/usr/bin/env python3
"""Numbers for proofs/graupel-strong.md, proofs/graupel-quantum.md and Theorem 3(b) of proofs/graupel.md.

Run: python3 code/calc/graupel/strong_quantum.py
Part 1 plays one attempt of the simulator with one write on a small model, in exact arithmetic.
Part 2 checks the constants. Part 3 evaluates the quantum bounds with all advantages at zero.
Part 4 does the same for the coarser form of Theorem 2 in Lean (Graupel.Keygen.Quantum.Main.secure), beside its terms on keys,
and carries the loss of the step to the published SelfTargetMSIS through the bounds.
"""
from fractions import Fraction as Fr
from itertools import product
from math import erfc, exp, log, log2, pi, sqrt
from decimal import Decimal as Dc, getcontext
getcontext().prec = 60; getcontext().Emin = -10 ** 8; getcontext().Emax = 10 ** 8

# Part 1. Values 0..4 at three ranked points; values 0 and 1 pass the filter; the chance to accept reads the value.
VAL, PASS, M, TOP = range(5), {0, 1}, 3, Fr(3, 5)
accept = {0: Fr(1, 2), 1: Fr(3, 5)}
pick = lambda o: next((j for j, x in enumerate(o) if x in PASS), None)
lists = list(product(VAL, repeat=M)); u0 = Fr(1, len(lists))


def real():
    law = {}
    for f in lists:
        j = pick(f)
        for b, p in ((0, Fr(1)),) if j is None else ((1, accept[f[j]]), (0, 1 - accept[f[j]])):
            law[f, b] = law.get((f, b), 0) + u0 * p
    return law


def simulated(thin=True, fall_back=True, show_none=True):
    """The joint distribution of (values, accept bit, set of written places)."""
    law = {}
    def add(f, b, wr, p): law[f, b, wr] = law.get((f, b, wr), 0) + p
    for u in lists:
        add(u, 0, (), (1 - TOP) * u0)
        for o in lists:
            j0, j = pick(o), pick(u); p = TOP * u0 * u0
            if j0 is None:
                add(*((o, 0, tuple(range(M)), p) if show_none else (u, 0, (), p))); continue
            a = accept[o[j0]] / TOP if thin else Fr(11, 12)
            if j is not None: f, wr = u[:j] + (o[j0],) + u[j + 1:], (j,)
            elif fall_back: f, wr = o, tuple(range(M))
            else: f, wr = u, ()
            for b, x in ((1, a), (0, 1 - a)):
                add(f, b if pick(f) is not None else 0, wr, p * x)
    return law


def shown(law):
    out = {}
    for (f, b, _), p in law.items():
        if p: out[f, b] = out.get((f, b), 0) + p
    return out


def unwritten(law, view, place):  # chance that a place is unwritten, given what is seen
    rows = [(wr, p) for (f, b, wr), p in law.items() if view(f, b)]
    return sum(p for wr, p in rows if place not in wr) / sum(p for _, p in rows)


def part1():
    law = simulated()
    assert shown(law) == real()
    luck = 1 - Fr(len(VAL) - len(PASS), len(VAL)) ** M
    low = {"hidden": 1, "refused": 1, "released": 1}
    for g in lists:
        j = pick(g)
        for t in range(M):
            low["hidden"] = min(low["hidden"], unwritten(law, lambda f, b: f == g, t))
            low["refused"] = min(low["refused"], unwritten(law, lambda f, b: f == g and b == 0, t))
            if j is not None and t != j:
                low["released"] = min(low["released"], unwritten(law, lambda f, b: f == g and b == 1, t))
    assert low["hidden"] >= 1 - TOP and low["refused"] >= 1 - TOP and low["released"] == luck
    print("one write: the values and the accept bit have the real distribution")
    print("least chance of no write: verdict unseen %s, seen to fail %s, other place of a release %s (a pick among 3: %s)"
          % (low["hidden"], low["refused"], low["released"], luck))
    assert shown(simulated(thin=False)) != real(); print("control fails as it must: one chance to accept for all challenges")
    assert shown(simulated(fall_back=False)) != real(); print("control fails as it must: no fall-back to all values")
    assert shown(simulated(show_none=False)) != real(); print("control fails as it must: no write when the private values hold no pick")


def two(x): return Dc(2) ** Dc(x)
def lg(x): return float(x.ln() / Dc(2).ln())
def below(name, x, e):
    assert lg(x) < e, name
    print("%s: 2^%.3f < 2^%s" % (name, lg(x), e))


def part2():
    L = 2 ** 35.877
    room = 6.117467e-5 * L / sqrt(1251) - 11900 - 6
    print("room for the normal part of Gamma's error: norm %d, or %d deviations" % (room, room / 2.00172))
    z = (1000 / 2.00172) ** 2 / 128
    assert room > 1000
    below("normal vector above norm 1,000", (Dc(-64) * (Dc(z) - 1 - Dc(z).ln())).exp(), -300)
    below("bad A, bad table, tail", two(-649) + two(-375.3) + two(-1000), -300)
    below("F5", (1 + two(-178)) ** 2 / Dc("0.4325"), 1.21)
    below("two picks with one commitment hash", (16 * two(60)) ** 2 * two(-385), -256.99)
    # Theorem 3(b) of the signing proof, for any coset, cut and drift
    y = 0.6252 * exp(2 ** -14 + sqrt(1251) * 48 * sqrt(128) / L)
    g2, g3 = 2 ** 60 * y / (1 - y) ** 2 * (12 / L) ** 2, 2 ** 60 * y * (1 + y) / (1 - y) ** 3 * (12 / L) ** 3
    assert y < 0.6253 and g2 < 0.19 and g3 < 1.6e-10
    lo, hi = 1 / 2.00172 ** 2, 1 / 4 + 0.19
    assert lo > 0.249 and hi <= 0.44
    sm = lambda w: 2 * sum(exp(-2 * pi ** 2 * w * w * j * j) for j in range(1, 9))
    far = 2 * sum(exp(-0.249 * (15 + j) ** 2 / 2) for j in range(99)) / sqrt(2 * pi / 0.44)
    eta = (exp(1.6e-10 * 15 ** 3 / 6) * (1 + sm(0.44 ** -0.5)) + far) * exp(1.6e-10 * 12 ** 3 / 6) / (1 - erfc(12 * sqrt(0.249 / 2))) - 1
    lost = sm(2) + 2 * sum(exp(-lo * (26 + j) ** 2 / 2) for j in range(99)) / sqrt(8 * pi)
    assert eta < 1.5e-7 and lost < 2 ** -110 and 128 * (eta + 2 * lost) < 2e-5 < 0.0001 * log(2)
    print("rounding of Gamma: y %.5f, g'' %.4f, g''' %.3g, one coordinate 1 + %.3g, lost weight 2^%.1f" % (y, g2, g3, eta, log2(lost)))
    assert 2 ** 60 * y / (1 - y) ** 2 * (13 / L) ** 2 > 0.19; print("control fails as it must: the filter at 13")
    bits = {"toss 1": 176 * 16384 * 164 + 4 * 16384 * 118 + 128 * 45056 * 68 + 3 * 256 * 164, "toss 2": 2 ** 21 * 44 + 2 ** 17,
            "toss 3, early challenge": 4 * 16384 * 7 + 133, "second coin": 61440 * 930 + 512 * 930 + 64,
            "third coin": 55 * 512 * 30 + 15360 * 28 + 2 ** 12, "fourth coin": 5390 * 44}
    for k, v in bits.items():
        assert v < 2 ** 30
        print("an item of %s has under 2^%.1f bits" % (k, -(-10 * log2(v) // 1) / 10))
    assert 2 * 2 ** 512 // 2 ** 460 * 1.44 - 2 ** 30 - 520 > 2 ** 53
    print("a table with more than 2^-230 too many bad coins has chance under 2^(-2^53)")
    below("engine", two(-130.74) + two(-161.8) + 2 * two(-383) + 4 * two(-230), -130.7)
    below("checks", two(-130.71) + two(-132.32) + two(-133.62) + 4 * two(-230), -130.16)
    below("constants in Z'", two(-649) * 2 + two(-257) + 120 * Dc(769) ** -768 + two(92) * two(-370) + 16 * two(120) * two(-6128.8), -256.9)


def terms(Q, D, n, Qs=60, Qb=64):
    Q, D, n, Qs, Qb = map(two, (Q, D, n, Qs, Qb)); s = Q + n; r = (D * Q).sqrt()
    N = lambda e: (2 * r + n.sqrt()) ** 2 * e
    col = min((2 * (2 * D * Q).sqrt() + n) ** 2, 4 * (2 * (2 * D * Q).sqrt() + n.sqrt()) ** 2) * s * two(-512)
    sr = 2 * Dc(pi) * (3 * s * two(-512)).sqrt() * (r + n)
    W = [Qs * two(-6128.8), Qs * two(-380), Qb * two(-512), Qb * two(-512), Qb * two(-384)]
    return dict(N=N, col=col, sr=sr, s=s, n=n, r=r, Qb=Qb, W=W, x1=2 * r * two(-256) + sr, e1=n * two(-511) + col,
                x2=2 * r * (Qb * two(-384)).sqrt(), e2=n * Qb * two(-383) + N(Qb * two(-512)) + two(-376.9),
                x3=sr + sum((s * w).sqrt() for w in W), e3=(s + n) * sum(W) + N(two(-256)) + two(-256.9),
                x4=(s * W[0]).sqrt(), e4=s * W[0])


def signing(t, core, eE=two(-130.9)):
    Y = two(-199) + two(0.0001) / Dc("0.9924") * two(1.21) * ((core + t["e4"]).sqrt() + t["x4"]) ** 2
    Z1 = t["e3"] + (1 + two(-178)) * (two(0.115) * Y ** (Dc(449) / 450) + two(-136.7))
    Z = two(-566) + (Z1.sqrt() + t["x3"]) ** 2
    X = (two(-5.42).exp() * Z) ** (Dc(4095) / 4096) + t["e2"]
    return eE + t["col"] + two(-250.9) + (X.sqrt() + t["x2"]) ** 2


def no_dealer(t, core, Qct=two(0)):
    inner = two(-17.9).exp() * ((640 * two(-12.44) + two(-74)).exp() * (signing(t, core) + two(-183) + two(-135.4))) ** (Dc(639) / 640)
    one = two(-294) + two(-130.7) + t["N"](5 * two(-512)) + two(-75.78).exp() * (two(-300) + two(-130.16) + inner)
    return Qct * two(-174.8) + two(-146) + ((one + t["e1"]).sqrt() + t["x1"]) ** 2


def part3():
    print("log2 of terms and bounds, all advantages zero, one key generation, 2^38 encapsulations")
    print("   Q    D    n |  x1^2   x2^2   x3^2    col  unlock | dealer seeded no dealer")
    for Q, D, n in ((64, 40, 90), (64, 64, 90), (80, 40, 90), (80, 80, 90), (96, 64, 90), (96, 96, 90), (128, 40, 90), (128, 64, 90), (128, 96, 90), (0, 0, 128)):
        t = terms(Q, D, n); d = signing(t, Dc(0))
        print("%4d %4d %4d | %6.1f %6.1f %6.1f %6.1f %6.1f | %6.1f %6.1f %6.1f" % (Q, D, n, lg(t["x1"] ** 2), lg(t["x2"] ** 2), lg(t["x3"] ** 2),
              lg(t["col"]), lg(t["N"](two(-256))), lg(d), lg(d + t["N"](two(-256)) / Dc("0.9924")), lg(no_dealer(t, Dc(0), two(38)))))
    t = terms(40, 40, 64)
    for a in (-100, -120):
        print("a core advantage of 2^%d loses %.2f bits with a dealer and %.2f with none" % (a, lg(signing(t, two(a))) - a, lg(no_dealer(t, two(a))) - a))
    for Q, D in ((64, 64), (96, 64), (128, 64)):
        t = terms(Q, D, 90); W = two(64) * two(-512)
        print("false shares after a resharing, Q = 2^%d, D = 2^%d: 2^%.1f" % (Q, D, lg(((t["N"](two(-237.7)) + (t["s"] + t["n"]) * W).sqrt() + (t["s"] * W).sqrt()) ** 2)))
    bad = (Dc(133) / 8192) ** 44 + 127 * two(-8 * 44)
    below("one query for 44 vectors of weights", bad, -261.5)
    below("the shift of 44 values in 2^22 resharings", two(-46.87) * 44 / 40, -46.73)
    below("the shift of 64 values", two(-46.87) * 64 / 40, -46.19)
    below("all other shifts, with it", two(-39.369) + two(-46.19), -39)
    below("one query for 40 vectors by the sharper lemma", 128 * two(-320), -312.9)
    t = terms(96, 64, 90); W = two(64) * two(-512)
    print("with 44 vectors, Q = 2^96, D = 2^64: 2^%.1f; a sent point has %d bytes and a list %d" % (lg(((t["N"](two(-261.5)) + (t["s"] + t["n"]) * W).sqrt() + (t["s"] * W).sqrt()) ** 2), (15360 + 44) * 21, 44 * 21))


def in_lean(q, d, h=90, M=64, runs=1, sessions=1, core=Dc(0)):
    """The bound of Claim.Holds, with core for each advantage on SelfTargetMSIS and all others at zero. An exponent of None stands for no call."""
    q, d, h, M = (Dc(0) if x is None else two(x) for x in (q, d, h, M)); mu = two(-512); r = (d * q).sqrt()
    small = lambda k: 2 * Dc(pi) * (3 * (2 * q + k) * mu).sqrt() * (2 * r + k)
    collide = lambda k, n: (2 * (2 * (d + k) * (q + k)).sqrt() + n) ** 2 * (q + k + n) * mu
    hide = 2 * (d * q * mu).sqrt()
    m = 4 * M; e = h + 260 * m
    root1, extra1 = hide + small(e) + ((q + e) * m * mu).sqrt(), e * mu + (q + e) * m * mu + collide(e, 130 * m) + m * m * mu
    k = h + 8960 * M; l = k + 9216 * M + 4
    root2, extra2 = hide + small(l), 128 * M * two(-256) + l * mu + collide(l, 256 * M)
    D = d * q + 2 * (q + k + 6 * M) + two(21) * (M + 1) + two(66)
    rejection = two(0.1151) * (two(0.0001) / Dc("0.9924") * two(1.21) * core) ** (Dc(449) / 450) + two(-136.6)
    Z = (rejection.sqrt() + (D * two(-252)).sqrt()) ** 2
    sign = ((two(-130.9) + two(-193) + (Dc("1.048") * Z) ** (Dc(4095) / 4096)).sqrt() + (D * two(-316)).sqrt() + D * two(-250)) ** 2
    checks = 2 / Dc(16476570255361) ** 3 + two(-136.26) + two(-133.88) + two(-138.9) + 3 * two(-230)
    price = two(-13.4).exp() * ((640 * two(-11.87)).exp() * (sign + two(-133.3))) ** (Dc(639) / 640)
    late = sessions * ((checks + price + extra2).sqrt() + root2) ** 2
    engine = 128 * two(-294) + runs * two(-130.7) + (runs * two(-75.77)).exp() * (runs * two(-135) + late)
    return ((engine + extra1).sqrt() + root1) ** 2 + 1024 * M * two(-256) + M * M * mu, root1 ** 2, extra1


def part4():
    print("log2 of the bound in Lean, 2^90 classical calls, 2^64 moves, one session with no restart")
    print("   Q    D | 1 honest party, 128, 128 in each of 2^10 sessions | root^2 and added terms of the tosses")
    for Q, D in ((64, 40), (64, 64), (96, 64), (128, 40), (128, 64)):
        x = in_lean(Q, D)
        print("%4d %4d | %6.1f %6.1f %6.1f | %6.1f %6.1f" % (Q, D, lg(x[0]), lg(in_lean(Q, D, runs=128)[0]),
              lg(in_lean(Q, D, runs=2 ** 17, sessions=2 ** 10)[0]), lg(x[1]), lg(x[2])))
    print("with 2^128 classical calls alone: %.1f" % lg(in_lean(None, None, 128)[0]))
    assert in_lean(185, 64)[0] < 1 < in_lean(185.2, 64)[0] and in_lean(208.9, 20)[0] < 1 < in_lean(209.5, 20)[0]
    assert in_lean(None, None, 167.5)[0] < 1 < in_lean(None, None, 167.6)[0]
    print("void from DQ = 2^249.1, from Q near 2^209, and from 2^167.6 classical calls")
    step = lambda calls: (2 * two(64) + 2 * two(64) + two(calls + 64) + 2) * two(-156)  # 2^calls of the solver's own for each of 2^64 moves
    print("the step to one oracle at 2^64 queries, layers, classical calls and moves: log2 of the term on one advantage | of the bound")
    assert two(-46) < 2 ** 10 * in_lean(64, 64, 64, core=step(35))[0] < two(-45) and two(-58) < in_lean(64, 64, 64, core=step(33))[0] < two(-57)
    print("  a dealer (Theorem 1): %.1f | %.1f" % (lg(step(23)), lg(signing(terms(64, 64, 64), step(23)))))
    print("  one session: %.1f | %.1f" % (lg(step(33)), lg(in_lean(64, 64, 64, core=step(33))[0])))
    print("  2^10 sessions of one committee: %.1f | %.1f" % (lg(step(33)), lg(in_lean(64, 64, 64, runs=2 ** 10, sessions=2 ** 10, core=step(33))[0])))
    print("  2^10 committees of one session: %.1f | %.1f" % (lg(step(35)), lg(2 ** 10 * in_lean(64, 64, 64, core=step(35))[0])))


if __name__ == "__main__":
    part1(); part2(); part3(); part4()
