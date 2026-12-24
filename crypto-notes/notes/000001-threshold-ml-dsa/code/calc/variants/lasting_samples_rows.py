#!/usr/bin/env python3
"""Conditions and prices of proofs/glaze-lasting-samples.md, sections 1 to 4.
Run: python3 lasting_samples_rows.py   (from code/calc/variants; needs mpmath and numpy; under a minute)

It prints each figure beside its bound, then changes one constant at a time, and each change must fail a condition. Logarithms are base 2.
Controls on prices: the count returns the printed set-up and store of proofs/glaze-lasting-pool-setup.md.
"""
from dataclasses import replace
from fractions import Fraction
from math import gcd, log2

import mpmath as mp
import numpy as np

from _lasting_samples import *
from lasting_pool_rows import L2, sm, two, weights, width

PRICED = {(176, 39, 3.2, 185000)}
draws = lambda ch: (ch[0] + (ch[1] > 0)) * two(mp.mpf("-104.04")) + sum(sm(x) for x in joints(ch))


def joints(ch):
    """The widths sigma_3 of the engine's Lemma 8 (b) at each addition of a chain."""
    w = weights(ch[0]) + [ch[1]] * (ch[1] > 0)
    norm = lambda j: mp.sqrt(sum(mp.mpf(x) ** 2 for x in w[:j]))
    return [mp.mpf("13.2") * norm(j) / norm(j + 1) for j in range(1, len(w))]


def hinted(wide, prec, hard):
    """sigma_0, and the factor of the engine's Lemma 9 for one coordinate, less one."""
    s0 = 1 / mp.sqrt(1 / wide ** 2 + prec)
    if s0 <= hard:
        return s0, mp.mpf(1)
    flat = mp.sqrt(s0 ** 2 - mp.mpf(hard) ** 2)
    return s0, sm(hard) + sm(flat) + 2 * sm(s0) + 2 * sm(hard * flat / s0)


def lost(bar, failed, b=11):
    """Lemma X7 (b): the least value of (F + 2) (1 - a)^-F 2^(-a (bar - b F))."""
    left = bar - b * failed
    a = 1 - failed / (left * mp.log(2)) if left > 0 else 0
    return min(0, L2(failed + 2) - a * left - failed * L2(1 - a)) if a > 0 else mp.mpf(0)


def figures(c):
    out = []
    hold = lambda what, v, b, less=True: out.append((what, v, b, v < b if less else v > b))
    b, n, o, dim = sum(c["trees"]), c["columns"], c["parties"] - 1, c["rank"] * c["deg"]
    top, mod = 2 ** (b - 1), dict(P=P, Q=Q)
    hold("Q2 is not P Q, not 1 mod 2 deg, or passes its bits; the instance is not priced", (c["Q2"] != P * Q) + (c["Q2"] % (2 * c["deg"]) != 1) + (c["Q2"] >= 2 ** c["w2"]) + ((c["w2"], c["rank"], *c["hard"]) not in PRICED), 1)
    # X1: one vector holds over 2^(b n - bar) digits; collisions of four lanes among the vectors of all honest verifiers, for each corrupt prover.
    hold("two vectors can each leave under bar bits to guess", 2 * c["bar"], b * n + 1)
    tie = max((T - 1) * comb(len(c["trees"]) * n * (33 - T), 2) for T in range(2, 33)) * mp.mpf(P) ** -c["lanes"]
    hold("log2 of two vectors that meet in the test of s, a run", L2(tie), -150)
    s0, f = hinted(width(c["s"]), len(c["trees"]) * n * o / (width(c["leaf"]) ** 2 - mp.mpf("6.25")), c["hard"][0])
    hold("sigma_0 of the secret", s0, mp.mpf("3.6"), less=False)
    iota = dim * (f + draws(c["s"]) + len(c["trees"]) * n * o * (draws(c["leaf"]) + sm(mp.mpf("2.5"))))
    hold("log2 iota_K, a party's run", L2(iota), mp.mpf("-24.3"))
    hold("nats of the factor at 17 of 25 and 2^10 runs", 9 * 2 ** 10 * two(mp.mpf("-24.3")), mp.mpf("0.0005"))
    deep = max(c["trees"])
    dev = width(c["leaf"]) * mp.sqrt(2 ** deep)
    hold("honest: a difference passes its bits, in a party's run", o * n * len(c["trees"]) * dim * mp.erfc(two(c["diff"] - 1) / mp.sqrt(2 * (dev ** 2 + width(c["s"]) ** 2))), mp.mpf("1e-6"))
    tag = width(c["leaf"]) * mp.sqrt(sum(4 ** sum(c["trees"][i + 1:]) * sum((x - (2 ** (d - 1) if i == 0 else 0)) ** 2 for x in range(2 ** d)) for i, d in enumerate(c["trees"])))
    hold("honest: a key or tag passes its bits", 2 * o * n * dim * mp.erfc((two(c["key"] - 1) - top * 155) / mp.sqrt(2) / tag), mp.mpf("1e-20"))
    hold("log2 of a long tag that passes its bits, by the subgaussian bound", L2(2.001 * o * n * dim) - (two(c["key"] - 1) / tag) ** 2 / 2 / mp.log(2), -105)
    hold("widths of a long tag in its bits", two(c["key"] - 1) / tag, mp.mpf("13.3"), less=False)
    # X2 and X3.
    hold("last weights above the next weight of the chain", sum(c[x][1] > weights(c[x][0] + 1)[-1] for x in ("e", "y")), 1)
    s0, f = hinted(width(c["e"]), o * n * mp.mpf(top) ** 2 / (width(c["y"]) ** 2 - mp.mpf("6.25")), c["hard"][1])
    hold("sigma_0 of the noise, squared, less the hard part", s0 ** 2 - mp.mpf(c["hard"][1]) ** 2, 9, less=False)
    hold("log2 of a value's factor, over 20 v + 1", L2(max(f + draws(c["e"]), draws(c["y"]) + sm(mp.mpf("2.5")))), mp.mpf("-99.7"))
    miss = 2.001 * mp.e ** (-mp.mpf(c["W"]) ** 2 / 2 / (width(c["y"]) ** 2 + top ** 2 * width(c["e"]) ** 2))
    hold("log2 of a false key, a value and column", L2(miss), -64)
    hold("the same over 800 values and all pairs of 17 signers", L2(miss * 800 * n * 17 * 16), -41)
    hold("the same for a session at the caps, 691 values and 992 pairs", L2(miss * 691 * n * 992), -41)
    hold("the same for a call at 32 signers, 577 values", L2(miss * 577 * n * 992), -41)
    hold("widths in W", c["W"] / mp.sqrt(width(c["y"]) ** 2 + top ** 2 * width(c["e"]) ** 2), mp.mpf("9.5"), less=False)
    cost = lambda v: (n * v + 1) * two(mp.mpf("-99.7"))
    hold("log2 iota of the tests of a run at the caps", L2(48 * cost(o) + o * 643 * cost(1)), mp.mpf("-80.9"))
    hold("log2 iota of a proof on 800 values toward 16 verifiers", L2(800 * cost(16)), mp.mpf("-81.6"))
    hold("draws of a sample or an entry of the secret under Lemma 10", max(1 + o * (2 * n + 1), 1 + 2 * len(c["trees"]) * n * o), 2 ** 12)
    hold("stride not prime to the shifts", gcd(c["stride"], c["shifts"]), 2)
    for p in "PQ":
        step = c["Q2"] // mod[p] // c["shifts"]
        hold("shifts that a chunk can block, p = " + p, c["chunk"] * (2 * (c["W"] + top * 2 ** (c["cut"][p] - 1)) // step + 1), c["shifts"])
    # X4 to X7.
    line = next(s for s in range(1, 2 ** b) if s * s >= 2 * (2 ** b - 1))
    hold("digits on a line off the heavy slope", line, 65)
    hold("slopes meet modulo P", 2 * (top + 1) * (2 ** b - 1), P)
    hold("bits at the abort", n * (b - L2(line)), c["bar"] - mp.mpf("1e-9"), less=False)
    pairs = mp.mpf(comb(n * (2 ** b - 1), 2)) / (n * (line - 1))      # all pairs of points, over the least count of pairs that meet in a bad pass
    hold("log2 of the factor of the column test", L2(pairs), mp.mpf("19.4"))
    hold("log2 of the hashed column test, five lanes modulo P", L2(pairs * mp.mpf(P) ** -c["hashed_lanes"]), mp.mpf("-200.1"))
    hold("log2 of the tossed column test modulo Q", L2(pairs * mp.mpf(Q) ** -c["setup_lanes"]), -244)
    hold("the tie: its terms against the bound 4/Q", 2 / mp.mpf(Q) + o * pairs * mp.mpf(Q) ** -c["setup_lanes"] + tie, 4 / mp.mpf(Q))
    hold("bits over ML-DSA-65 in gates after R_s m hops, 17 of 25 at the cap", mp.mpf("222.9") - mp.mpf("203.8") - L2(9 * 2 ** 10), mp.mpf("5.9"), less=False)
    room = b * n - c["bar"]
    hold("log2 of the digits under one value of the joined digit modulo Q", L2(2 ** (b * n) // Q + 1), room)
    for e in (4, 5):
        hold("the same over the field of degree %d, at degree 32" % e, L2(32 * (2 ** (b * -(-n // e)) // P + 1) ** e), room)
    hold("log2 eps_col at 17 of 25 and 2^10 set-ups", L2(144 * 2 ** 10) - c["bar"], mp.mpf("-82.8"))
    hold("the same at the worst T and N = 32", L2(max((33 - T) * (T - 1) for T in range(2, 33)) * 2 ** 10) - c["bar"], mp.mpf("-81.9"))
    hold("one set-up, 144 pairs, one lost mark", L2(144) + lost(c["bar"], 1, b), mp.mpf("-72.8"))
    hold("the same with two", L2(144) + lost(c["bar"], 2, b), mp.mpf("-56.4"))
    return out


PLANTS = dict(Q2=P * Q + 2, w2=175, rank=38, trees=(6, 6), columns=19, hard=(3.2, 190000), s=(0, 0.5), leaf=(1, 9), e=(6, 60000), y=(11, 290 * 10**6), W=45 * 10**9,
              cut=dict(P=118, Q=28), chunk=29, shifts=128, stride=96, diff=13, key=23, lanes=3, bar=111, setup_lanes=1, hashed_lanes=4, deg=512, parties=40)
MORE = [("leaf", (1, 11)), ("cut", dict(P=117, Q=29)), ("bar", 99), ("W", 2 ** 38), ("y", (11, 2 * 10**9))]


def slopes(b, grid):
    """Brute force for Lemma X4: over f on a grid, the two slopes with the most digits on one line, for any offset. It returns the largest second count and product."""
    second, product = 0, 0
    for f in (Fraction(i, grid) - Fraction(1, 2) for i in range(grid + 1)):
        best = []
        for a in {Fraction(f * q // 1 + j, q) for q in range(1, 2 ** b) for j in (0, 1)}:
            if abs(f - a) * a.denominator >= 1:
                continue
            q, gap = a.denominator, abs(f - a)
            most = -(-2 ** b // q) if gap == 0 else min(-(-2 ** b // q), -(-1 // (gap * q)))      # points q apart on which floor(D f + t) - D a is constant
            best.append(int(most))
        best = sorted(best + [1, 1], reverse=True)
        second, product = max(second, best[1]), max(product, (best[0] - 1) * (best[1] - 1))
    return second, product


def direct(b, p, grid, offsets):
    """The same by listing all lines modulo a prime p, with no use of fractions."""
    d, second = list(range(-2 ** (b - 1), 2 ** (b - 1))), 0
    for i in range(grid + 1):
        most = {}
        for t in range(offsets):
            e = [(x * (2 * i - grid) * offsets + 2 * grid * t) // (2 * grid * offsets) for x in d]
            for j in range(len(d)):
                seen = {}
                for k in range(j + 1, len(d)):
                    a = (e[k] - e[j]) * pow(d[k] - d[j], -1, p) % p
                    seen[a] = seen.get(a, 1) + 1
                for a, v in seen.items():
                    most[a] = max(most.get(a, 0), v)
        second = max(second, sorted([1, *most.values()])[-2])
    return second


def mean_counter(p, c=C, runs=40000):
    """Mean bits of the unary counters for a value over all columns, and the largest counter."""
    rng, d = np.random.default_rng(3), c["Q2"] // dict(P=P, Q=Q)[p]
    zone = (c["W"] + 2.0 ** (sum(c["trees"]) - 1) * 2.0 ** (c["cut"][p] - 1) * rng.random((runs, c["chunk"]))) / d
    pos, first = rng.random((runs, c["chunk"])), np.full(runs, -1)
    for i in range(c["shifts"]):
        x = (pos + (c["stride"] * i % c["shifts"]) / c["shifts"]) % 1
        first[(first < 0) & ((x >= zone) & (x < 1 - zone)).all(1)] = i
        if (first >= 0).all():
            break
    return (first + 1).mean() * c["columns"] / c["chunk"], first.max()


def search(n, b, failed, runs=400000):
    """A cheater lowers a threshold on one digit after another by single steps, and bears some failures: its rate of reading all n digits."""
    return ((np.random.default_rng(5).integers(0, 2 ** b, (runs, n)) > 0).sum(1) <= failed).mean()


if __name__ == "__main__":
    bad = 0
    for what, v, b, ok in figures(C):
        print("%-4s %s: %s (bound %s)" % ("ok" if ok else "FAIL", what, mp.nstr(mp.mpf(v), 6), mp.nstr(mp.mpf(b), 6)))
        bad += not ok
    for key, v in list(PLANTS.items()) + MORE:
        failed = [x[0] for x in figures(dict(C, **{key: v})) if not x[3]]
        print("%-4s control, %s changed: %s" % ("ok" if failed else "FAIL", key, failed[0] if failed else "no condition failed"))
        bad += not failed
    print("widths, log2: s %.2f, leaf %.2f, e %.2f, y' %.2f, W %.2f" % (*[float(L2(width(C[x]))) for x in ("s", "leaf", "e", "y")], log2(C["W"])))
    for b, grid in ((3, 840), (5, 2520), (7, 1531)):
        second, product = slopes(b, grid)
        ok = second <= 2 ** ((b + 1) // 2) and product < 2 * (2 ** b - 1)
        print("%-4s slopes at %d bits: the second line holds %d digits at most (bound %d), product %d (under %d)" % ("ok" if ok else "FAIL", b, second, 2 ** ((b + 1) // 2), product, 2 * (2 ** b - 1)))
        bad += not ok
    big = direct(5, 10007, 90, 5)
    print("%-4s all lines listed at 5 bits: second line %d modulo 10007 (bound 8); control, a bound of 4 fails" % ("ok" if big <= 8 and big > 4 else "FAIL", big))
    bad += not 4 < big <= 8
    for p in "PQ":
        m, most = mean_counter(p)
        print("%-4s counters, p = %s: %.3f bits a value (module %.2f), largest counter %d; bits of a value %d" % ("ok" if m <= COUNTER[p] < m + 0.03 else "FAIL", p, m, COUNTER[p], most, bits(p)))
        bad += not m <= COUNTER[p] < m + 0.03
    rate = search(6, 3, 1)
    ok = 2 ** -15 < rate < 2 ** lost(18, 1, 3)
    print("%-4s lost marks: a scan reads six digits of 3 bits with one failure at 2^%.2f, bound 2^%.2f; control, a bound with no digit for the failure: 2^-15" % ("ok" if ok else "FAIL", log2(rate), lost(18, 1, 3)))
    bad += not ok
    print("lost marks F | log2 of the bound at 20 columns | columns that keep 2^-100: " + "; ".join("%d | %.1f | %d" % (F, lost(100, F), next(n for n in range(20, 99) if lost(5 * n, F) <= -100)) for F in (1, 2, 4, 8)))
    print("lost marks F | log2 by the count of strings of verdicts: a pair; all 144 pairs over 2^10 set-ups: " + "; ".join("%d | %.2f; %.2f" % (F, x, x + log2(144 * 2 ** 10)) for F in (1, 2) for x in [log2(comb(20 * 2 ** 11 + 1 + F, F)) - 100]))
    fit = lambda n: max(N for N in range(2, 33) if all(x[3] for x in figures(dict(C, columns=n, bar=5 * n, parties=N)) if x[0].startswith(("sigma_0", "log2 iota_K"))))
    print("more columns | the largest N at which the hints fit | log2 of the points of a false linear claim, of a false check over degree 5, and of the abort: " + "; ".join(
        "%d | %d | %d, %d, %d" % (n, fit(n), 11 * n - 132, L2(32 * (2 ** (11 * -(-n // 5)) // P + 1) ** 5), 6 * n) for n in (25, 28, 35, 47)))
    print("the points of a false linear claim on two joined digits, one on each half of the columns: " + "; ".join("%d | %d" % (n, 11 * n - 2 * 132) for n in (28, 35, 47)))
    print("at 25 columns and N = 25: " + "; ".join("%s %s" % (x[0], mp.nstr(x[1], 5)) for x in figures(dict(C, columns=25, bar=125, parties=25)) if "column test" in x[0] or "iota of a proof" in x[0]))
    column = lambda **k: next(x[1] for x in figures(dict(C, columns=25, bar=125, parties=25, **k)) if "hashed column test" in x[0])
    whole = lambda **k: L2(two(mp.mpf("-195.9")) + two(column(**k)) + mp.mpf(P) ** -5 + two(-254))
    ok = whole() < mp.mpf("-195.8") < whole(hashed_lanes=4)
    print("%-4s there the sum of Lemma X13, with 2^-195.9 for the test of shortness (Lemma X11) and 2^-254 for a guess of a salt or seed: %s (bound -195.8); control, four lanes: %s" % ("ok" if ok else "FAIL", mp.nstr(whole(), 6), mp.nstr(whole(hashed_lanes=4), 5)))
    bad += not ok
    late, small_ = pool_setup.Form(degree=256, rank=32, bits=132, **pool_setup.LATE), pool_setup.Form(parties=19, signers=13, degree=256, rank=32, bits=132, **pool_setup.LATE)
    ok = round(pool_setup.total(late)[0] / 1e6) == 37 and round(pool_setup.store(late) / 1e6) == 19
    print("%-4s control: rows on columns send %.1f MB and store %.1f (printed 37 and 19)" % ("ok" if ok else "FAIL", pool_setup.total(late)[0] / 1e6, pool_setup.store(late) / 1e6))
    bad += not ok
    print("rows on columns with seeded tags: %.1f; %.1f MB, store %.1f" % (*[x / 1e6 for x in pool_setup.total(late, True)], pool_setup.store(late, True) / 1e6))
    print("set-up: form | MB sent; received | store | GB of streams; only the first three lines have fitted constants")
    for name, f, k in (("17 of 25", late, Keys()), ("13 of 19", small_, Keys()), ("degree 1,024", pool_setup.Form(bits=132, **pool_setup.LATE), Keys()),
                       ("seeded tags", late, Keys(diff=15, key=25, seeded=21, draws=3)), ("three trees, 4 + 4 + 3", late, Keys(trees=(4, 4, 3), diff=13, key=24, draws=3)),
                       ("13 bits, 17 columns", late, Keys(trees=(7, 6), columns=17, rank=40, diff=15, key=26)), ("15 bits, 15 columns", late, Keys(trees=(8, 7), columns=15, rank=40, diff=15, key=29)),
                       ("24 columns", late, Keys(columns=24, diff=15, key=25, draws=3))):
        print("%s | %.1f; %.1f | %.1f | %.0f" % (name, *[x / 1e6 for x in total(f, k)], store(f, k) / 1e6, streams(f, k) / 1e9))
    print("parts at 17 of 25, MB sent: " + ", ".join("%s %.2f" % (a, v[0] / 1e6) for a, v in parts(late).items()))
    print("a session at 17 signers, two groups of five lanes, kB sent; received: Upload %.1f; %.1f, early test %.1f; %.1f, Check %.1f; %.1f" % tuple(x / 1e3 for y in (upload(17, 2, 5), early(17), check(17, 5)) for x in y))
    print("work at 17 signers, six elements and 700 values: %d products of ring elements, %d transforms, %.1f million draws" % (*work(17, 6, 700)[:2], work(17, 6, 700)[2] / 1e6))
    print("FAILED" if bad else "all conditions hold, and all controls fail a condition")
    raise SystemExit(int(bad > 0))
