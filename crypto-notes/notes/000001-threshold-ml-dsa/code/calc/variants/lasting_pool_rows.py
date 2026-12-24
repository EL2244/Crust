#!/usr/bin/env python3
"""Conditions and byte counts of proofs/glaze-lasting-pool.md, sections 1 to 4.

Run: python3 lasting_pool_rows.py   (about three minutes)
It prints each figure beside its bound, then changes one constant at a time, and each change must fail a condition. It needs mpmath and numpy. Logarithms are base 2.
"""
from math import comb, gcd, prod

import mpmath as mp
import numpy as np

from _lasting_pool import P, ROWS, bt, check_call, columns, fields, leaves, session, wide

mp.mp.prec = 500
L2 = lambda x: mp.log(mp.mpf(x), 2)
two = lambda e: mp.mpf(2) ** e
sm = lambda s: 2 * mp.nsum(lambda j: mp.e ** (-2 * mp.pi**2 * s**2 * j**2), [1, 4])


def is_prime(x):
    """Miller-Rabin on 40 bases. For numbers of this size it is a test and no proof."""
    d, s = x - 1, 0
    while d % 2 == 0:
        d, s = d // 2, s + 1
    for a in range(2, 42):
        y = pow(a, d, x)
        if y in (1, x - 1):
            continue
        for _ in range(s - 1):
            y = y * y % x
            if y == x - 1:
                break
        else:
            return False
    return True


def irreducible(f, p):
    """f lists the lower coefficients of a monic polynomial of prime degree n. It is irreducible if X^(p^n) = X and X^p - X is prime to it, which for a prime degree means X^p != X and no root."""
    n = len(f)

    def mul(a, b):
        c = [0] * (2 * n - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i + j] += x * y
        for i in range(2 * n - 2, n - 1, -1):
            for j in range(n):
                c[i - n + j] -= c[i] * f[j]
        return [x % p for x in c[:n]]

    def power(a, e):
        out = [1] + [0] * (n - 1)
        for bit in bin(e)[2:]:
            out = mul(out, out)
            out = mul(out, a) if bit == "1" else out
        return out

    x = [0, 1] + [0] * (n - 2)
    y, a, b = power(x, p), f + [1], None
    b = [(u - v) % p for u, v in zip(y, x)]
    while any(b):  # the greatest common divisor of f and X^p - X
        while b[-1] == 0:
            b.pop()
        while len(a) >= len(b):
            t = a[-1] * pow(b[-1], -1, p) % p
            a = [(u - t * v) % p for u, v in zip(a, [0] * (len(a) - len(b)) + b)][:-1]
        a, b = b, a
    for _ in range(n - 1):
        y = power(y, p)
    return y == x and len(a) == 1


def weights(m):
    a = [1, 6]
    while len(a) < m:
        a.append(7 * a[-1] - a[-2])
    return a[:m]


def width(ch): return mp.mpf("13.2") * mp.sqrt(sum(mp.mpf(x) ** 2 for x in weights(ch[0])) + mp.mpf(ch[1]) ** 2)


def row_error(r):
    """Lemma 2: the two values of the lean statement's Lemma J1, with Q for P and X0 for the root of P."""
    Q, s, n, d, t = mp.mpf(r["Q"]), r["s"], r["slots"], r["dmax"], r["tpar"]
    beta, quot = mp.sqrt((r["parties"] - 1) * mp.mpf(r["b1"]) / r["m"]), 1 - d * t / (mp.pi * s)
    if quot <= 0:
        return mp.mpf(1), mp.mpf(1)
    parts = lambda w: (mp.e ** (beta**2 / (2 * w * w)), w * mp.sqrt(2 * mp.pi) / Q)
    tau = lambda c: (mp.e ** (-mp.mpf(t) ** 2 / 2) + 3 * n * mp.e ** (-mp.pi**2 * s**2 / 2)) * (1 + c)
    e, c = parts(beta * 2**10)
    first, second, X, top = e * (mp.mpf(1) / (d + 1) + c + tau(c)), 0, mp.mpf(r["X0"]), t * Q / (mp.pi * s)
    while X < top:  # on [X, 2X] take w / sX at the lower end and X / Q at the upper one
        best = 1
        for f in [mp.mpf(i) / 20 for i in range(16, 41)] + [4, 16]:
            e, c = parts(beta * f)
            best = min(best, e * (c + beta * f / (s * X) + (min(2 * X, top) / Q + 1 / (s * mp.sqrt(2 * mp.pi))) / quot + tau(c)))
        second, X = max(second, best), 2 * X
    return first, second


def long_noise(n, bits):
    """The least e, in hundredths, at which n subgaussian values pass (1 + e) n s^2 with chance under 2^-bits."""
    e = next(i for i in range(1, 400) if n * (mp.mpf(i) / 100 - mp.log(1 + mp.mpf(i) / 100)) / 2 >= bits * mp.log(2))
    return mp.mpf(e) / 100


def figures(name, r):
    out = []
    hold = lambda what, v, b, less=True: out.append((what, v, b, v < b if less else v > b))
    Q, n, S, L, k, d, kb, m, nC, final = r["Q"], r["slots"], r["parties"], r["L"], r["k"], r["d"], r["kb"], r["m"], columns(r), "digits" in r
    hold("Q not prime, not 1 mod 2048, or not below 2^w", (not is_prime(Q)) + (Q % 2048 != 1) + (Q >= 2 ** r["w"]), 1)
    hold("P not 1 mod 2 deg, L not prime to P Q, or a d that does not divide L", (P % (2 * r["deg"]) != 1) + (gcd(L, P * Q) != 1) + sum(L % x != 0 for x in range(1, r["dmax"] + 1)), 1)
    hold("dimension under the priced one, or k not above d", (r["deg"] * r["rank"] < {160: 10240, 132: 8192}.get(r["w"], 0)) + (k <= d), 1)
    zsum = sum(prod(a - x for x in range(k + 1, 3 * k - 1)) for a in range(1, k + 1))
    hold("the sum over message points depends on 2k - 2 columns", zsum % Q == 0, 1)
    # Lemma 1: known columns. T - 1 provers meet one verifier, m (T - 1) pairs have an honest verifier, R stores may be chosen from, and F failed tests left no mark.
    one = (1 + two(-kb)) ** nC
    phi = lambda f, K: min(1 + K * (one**f - 1), mp.mpf(K) ** (mp.mpf(1) / kb) * (1 + one**kb) ** (mp.mpf(f) / kb))  # K = m R verifiers' stores to choose from
    lost = lambda f, F: sum(comb(f * nC, g) * comb(F + g, g) * two(-kb * g) for g in range(60))
    cols = lambda pairs, R, F: pairs * R * comb(F + d + 1, d + 1) * two(-kb * (d + 1))
    hold("phi at 17 of 25, one set-up", phi(16, 9), mp.mpf("3.5"))
    hold("phi at 17 of 25, 2^10 set-ups", phi(16, 9 * 2**10), mp.mpf("7.2"))
    hold("phi at 2^10 set-ups, the worst T at N = 32", max(phi(T - 1, (33 - T) * 2**10) for T in range(2, 33)), 17)
    hold("phi at 17 of 25, one set-up, 8 lost marks", 1 + 9 * (lost(16, 8) - 1), 37)
    hold("log2 of d + 1 known columns, 144 pairs, 2^10 set-ups", L2(cols(144, 2**10, 0)), mp.mpf("-81.8"))
    hold("the same at one set-up and 8 lost marks", L2(cols(144, 1, 8)), -77)
    # Lemma 2.
    first, second = row_error(r)
    table = (1 - mp.mpf("6.3") * r["s"] * two(-32)) ** -(m * n)
    early = table * max(first, second) ** m
    hold("log2 error of a row, first value", L2(first), mp.mpf("-2.8"))
    hold("log2 error of the fraction test", L2(early), mp.mpf("-133.4" if final else "-132.6"))
    hold("log2 2 dmax X0 against Q", L2(2 * r["dmax"] * r["X0"]), L2(Q))
    # Lemma 3: hints on (nz - nz mod L) / L at the scale P.
    chains = [x for x in ("nz", "y", "pm", "lg", "Y") if x in r]
    hold("last weights above the next weight of the chain", sum(r[x][1] > weights(r[x][0] + 1)[-1] for x in chains), 1)
    c, sig = mp.mpf(P * L), width(r["nz"]) / (P * L)
    prec = lambda op2, ch: c * c * op2 / (width(ch) ** 2 - mp.mpf("6.25"))
    hints = [prec(mp.mpf(r["gram"][0]) / r["gram"][1] * n * r["s"] ** 2, r["y"]), prec(2 * r["deg"] * mp.mpf(r["X0"]) ** 2, r["pm"])]
    claims = r["lanes"] * (r["digits"] if final else r["groups"])
    if final:
        hints.append(prec(claims * (2 * r["bdi"] * r["X0"] + mp.sqrt(n) * P / 2) ** 2, r["lg"]))
    else:
        hints.append(prec(claims * n * mp.mpf(P) ** 2 / 4, r["Y"]))
    s0 = 1 / mp.sqrt(1 / sig**2 + sum(hints))
    flat = mp.sqrt(max(s0**2 - mp.mpf("10.24"), mp.mpf("1e-9")))
    cross = mp.mpf("3.2") * flat / s0
    iH = (m + n + claims) * sm(mp.mpf("2.5")) + n * (sm(mp.mpf("3.2")) + sm(flat) + 1.01 * sm(s0) + 1.01 * sm(cross) + 3 * two(-1000))
    draws = lambda x, count: count * ((r[x][0] + 1) * two(mp.mpf("-104.04")) + r[x][0] * two(mp.mpf("-104.62")))
    iS = mp.mpf("1.01") * (draws("nz", n) + draws("y", m) + draws("pm", n) + draws("lg" if final else "Y", claims))
    out.append(("width of nz over P L; precisions " + ", ".join(mp.nstr(x, 3) for x in hints), sig, 0, True))
    hold("sigma_0", s0, mp.mpf("3.87"), less=False)
    hold("log2 (iota_S + iota_H)", L2(iS + iH), -78)
    per = two(mp.mpf("-133.4" if final else "-132.6")) + 1 / mp.mpf(Q)  # the printed bound of Lemma 2
    if final:
        rho, tail = r["radix"], 136
        hold("radix even, or radix^digits under P", (rho % 2 == 0) + (rho ** r["digits"] < P), 1)
        bph = lambda u: mp.sqrt((1 + long_noise(u * r["deg"], tail)) * u * r["deg"]) * width(r["nz"]) + mp.sqrt(mp.mpf(r["res"][0]) / r["res"][1] * u * r["deg"] / 12) * 2 ** r["t"]
        top = n // r["deg"]
        hold("own square of a lane over its margin, at the worst count of samples", max(r["bdi"] * bph(u) ** 2 / (r["mu"] * (u + 1)) for u in range(1, top + 1)), 1)
        hold("log2 margin against the half-width", L2(r["mu"] * (top + 1)), L2(r["hL"]))
        full = r["dmax"] * bph(top) + r["X0"]
        hold("log2 of a lane times d^2, against Q / 2", L2(r["dmax"] ** 2 * wide(S) * r["hL"] + r["bdi"] * full**2 + r["dmax"] * mp.sqrt(n) * P / 2 * full), L2(Q) - 1)
        per += mp.mpf(P) ** -r["lanes"] + 1 / mp.mpf(Q) + two(-tail)
        hold("log2 of a run's losses over phi", L2(per), mp.mpf("-131.2"))
    else:
        bW = (S - 1) * mp.mpf(r["bW"])
        hold("log2 of a claim times d, against Q / 2", L2(r["dmax"] * bW + mp.sqrt(n) * P / 2 * (r["X0"] + 2 * r["dmax"] * mp.sqrt(n) * (155 * (sum(weights(r["nz"][0])) + r["nz"][1]) + 2 ** (r["t"] - 1)))), L2(Q) - 1)
        hold("log2 share of residues in one class and the bound, against 1 / P", L2((2 * bW / P + 1) / Q), -L2(P))
        hold("log2 of a run's losses over phi", L2(per), mp.mpf("-131.2"))
        hold("log2 error of Check over phi, a hash call", L2(mp.mpf(P) ** -r["lanes"] + mp.mpf(Q) ** -2), mp.mpf("-219.4"))
        hold("the same at 17 of 25 and the cap, over nine verifiers", L2(9 * mp.mpf("7.2")) - mp.mpf("219.4"), mp.mpf("-213.3"))
        hold("the polynomial of the field for pads has a factor", sum(not irreducible(f, Q) for f in r["field"].values()), 1)
    hold("log2 of a run's term at 17 of 25 and the cap", L2(mp.mpf("7.2")) - mp.mpf("131.2"), mp.mpf("-128.3"))
    hold("the same at the worst T and N = 32", L2(17) - mp.mpf("131.2"), mp.mpf("-127.1"))
    # Honest runs, for normal values. No step of the proof reads these.
    row = mp.sqrt(width(r["y"]) ** 2 + r["s"] ** 2 * n * (width(r["nz"]) ** 2 + mp.mpf(4) ** r["t"] / 12))
    hold("honest: chance that the rest's z is too long", mp.gammainc(mp.mpf(m) / 2, r["b1"] / row**2 / 2, mp.inf, regularized=True), mp.mpf("2e-4"))
    hold("honest: deviations of an entry of z inside its bits", two(r["zbits"] - 1) / row, 6, less=False)
    for s_ in (17, S):
        mixed = 2 * r["deg"] * s_ * (s_ - 1) * ((width(r["nz"]) ** 2 + mp.mpf(4) ** r["t"] / 12) / Q) ** 2  # products of phases of two parties
        dev = mp.sqrt(s_ * (width(r["pm"]) / Q) ** 2 + s_ * (P * two(-bt(s_))) ** 2 / 12 + mixed)
        hold("honest: chance of a false decoding, %d signers" % s_, n * mp.erfc(1 / (2 * dev * mp.sqrt(2))), mp.mpf("0.006"))
    if final:
        for s_, u, b in ((17, 3, "0.0101"), (17, 6, "0.0175"), (17, 14, "0.0375"), (S, top, "0.08")):
            hold("honest: chance that an interval fails, %d signers, %d samples" % (s_, u), claims * s_ * r["mu"] * (u + 1) / mp.mpf(r["hL"]), mp.mpf(b))
    else:
        hold("honest: deviations of a claim inside its bound", r["bW"] * mp.sqrt(S - 1) / mp.sqrt(width(r["Y"]) ** 2 + n * mp.mpf(P) ** 2 / 12 * (width(r["nz"]) ** 2 + mp.mpf(4) ** r["t"] / 12)), 8, less=False)
    return out


BOTH = [("X0", 60 * 2**62), ("pm", (44, 170 * 2**114)), ("Y", (37, 0)), ("bW", 2**124), ("bW", 2**110), ("lanes", 4), ("y", (23, 2**66)), ("w", 131), ("Q", 2**130 - 73727), ("t", 59),
        ("field", {3: [0, -1, 0]}), ("nz", (18, 2**40)), ("b1", 2**147), ("zbits", 71), ("k", 8)]
PLANTS = {"final": list(dict(Q=2**160 - 65535, L=30, m=46, s=16, X0=55 * 2**61, b1=50 * 2**136, d=7, kb=9, nz=(18, 120 * 2**41), y=(23, 150 * 2**56), pm=(44, 141 * 2**113), lg=(50, 0),
                             radix=2013, bdi=120000, mu=7 * 2**130, hL=6 * 2**147, t=55, lanes=2, gram=(7, 5), dmax=5, res=(2, 1), w=159, zbits=70, rank=9, k=8, deg=2048).items()),
          "late 256": BOTH + [("deg", 512), ("rank", 31)], "late 1024": BOTH + [("deg", 2048), ("rank", 7)]}


def public_tests():
    """Honest rates of the two public tests, on samples: the matrix of toss 1 and the digit polynomials."""
    rng, r = np.random.default_rng(1), ROWS["final"]
    worst = 0
    for _ in range(40):
        G = np.rint(rng.normal(0, r["s"], (r["m"], r["slots"])))
        worst = max(worst, np.linalg.eigvalsh(G @ G.T)[-1] / (r["slots"] * r["s"] ** 2))
    n, h, v = r["deg"], r["radix"] // 2, []
    w = np.exp(1j * np.pi * np.arange(n) / n)
    for _ in range(4000):
        f = np.fft.fft(rng.integers(-h, h + 1, n) * w)
        v.append(np.sqrt(abs((np.fft.ifft(abs(f) ** 2) / w).real).sum()))
    return worst, (r["bdi"] - np.mean(v)) / np.std(v)


def digit_tail(draws=4 * 10**6):
    """How many uniform digit polynomials miss the bound of K5, and how many miss a bound that is 2% lower. The tail is heavier than a normal one, so it is counted."""
    rng, r = np.random.default_rng(2), ROWS["final"]
    h, m, over = r["radix"] // 2, r["deg"] // 2, np.zeros(2, int)
    w = np.exp(1j * np.pi * np.arange(m) / r["deg"])
    for _ in range(draws // 4000):
        d = rng.integers(-h, h + 1, (4000, 2 * m), dtype=np.int16).astype(float)
        f = np.fft.ifft((d[:, :m] + 1j * d[:, m:]) * w, axis=1) * m
        a = np.fft.fft(f.real**2 + f.imag**2, axis=1) / m / w
        over += [((abs(a.real) + abs(a.imag)).sum(1) > (c * r["bdi"]) ** 2).sum() for c in (1, 0.98)]
    return over / draws


def main():
    bad = 0
    for name, r in ROWS.items():
        print("row", name, "w", r["w"], "degree", r["deg"], "columns", columns(r))
        for what, v, b, ok in figures(name, r):
            print("  %-4s %s: %s (bound %s)" % ("ok" if ok else "FAIL", what, mp.nstr(mp.mpf(v), 6), mp.nstr(mp.mpf(b), 6)))
            bad += not ok
    for name, plants in PLANTS.items():
        for key, v in plants:
            failed = [x[0] for x in figures(name, dict(ROWS[name], **{key: v})) if not x[3]]
            print("%-4s control, row %s, %s changed: %s" % ("ok" if failed else "FAIL", name, key, failed[0] if failed else "no condition failed"))
            bad += not failed
    g, dv = public_tests()
    print("%-4s largest eigenvalue of G G^T over n s^2 in 40 draws: %.3f (bound 1.2)" % ("ok" if g < 1.2 else "FAIL", g))
    print("%-4s room of the test on digit polynomials: %.1f deviations" % ("ok" if dv > 4 else "FAIL", dv))
    p, lower = 12 * digit_tail()
    print("%-4s K5 tests 12 polynomials for each sample and fails with %.3f%% for each, so %.2f%% at three samples and %.2f%% at 16 (bound 0.0625%% for each)" % ("ok" if p < 6.25e-4 else "FAIL", 100 * p, 300 * p, 1600 * p))
    print("%-4s control: with a bound that is 2%% lower it fails with %.2f%% for each sample" % ("ok" if lower > 6.25e-4 else "FAIL", 100 * lower))
    bad += (g >= 1.2) + (dv <= 4) + (p >= 6.25e-4) + (lower <= 6.25e-4)
    print("bytes of one party at 17 signers, 3,072 slots, 1,000 opened squares and 1,700 openings (sent; received)")
    for form, masks in (("final", 0), ("late 1024", 10)):
        print("  %s: %s" % (form, ", ".join("%s %d; %d" % f for f in fields(17, 3072, 1000, 1700, form, masks))))
        for hashed in (False, True):
            print("  %s%s: sent %d, received %d, rounds %d and %d" % ((form, ", form H" if hashed else "") + session(17, 3072, 1000, 1700, form, masks, hashed)))
    print("  a call of Check on five lanes: %d; %d in %d round" % check_call(17, 5))
    print("  seeds expanded in a session: %d" % leaves(17))
    print("FAILED" if bad else "all conditions hold, and all controls fail a condition")
    raise SystemExit(int(bad > 0))


if __name__ == "__main__":
    main()
