#!/usr/bin/env python3
"""Roads not taken in proofs/glaze-lasting-samples.md: other degrees of the check, a test on kappa c, limbs for kappa (section 6, Bytes), tossed weights and the main form (Table 8).
Run: python3 lasting_samples_roads.py   (from code/calc/variants; needs numpy, scipy and mpmath; about two minutes)

These are counts, with no protocol and no proof. Ranges are those of Table 5, the test is that of lasting_samples_relation.py, and bytes are those of lasting_samples_prices.py.
In parts 1 to 3 the counts lean toward the road: a range ends where honest values need it, and each term of degree 2 takes a free last digit. No constant is fitted again.
Part 4 takes the factor 2^19.4 of Lemma X5, and the 2^72 attempts and 2^64 runs of two groups of the paragraph Lanes in proofs/glaze-lasting-pool.md. It prices a toss as that of the engine, with its echo,
and as a call secret of 32 bytes with a half of 48 from each member (proofs/glaze-tossed-proof.md, step 8a). Part 5 takes the 160 bits of the main form from Table 8.
Controls: at degree 4 the count returns Table 5, the search returns the 59 rows of the test as specified, and five lanes return Table 7."""
from bisect import bisect_left
from multiprocessing import Pool

import lasting_samples_relation as relation
from lasting_samples_prices import *
from _lasting_samples_relation import LO, HI, NA, NORM, RX, ranges

ok = True


def check(good, text):
    global ok
    ok = ok and bool(good)
    print(("ok    " if good else "FAIL  ") + text)


def second(r, degree, loose=True):
    """Values of the second stage. A range of n values on a term of degree d takes the least count of limbs 0 to degree - 1 that reaches it beside a free digit of degree // d values.
    Only a term of degree 2 that one equation fixes takes such a digit, as the slack does in Table 5. With loose, the rests end at the 50, 28 and 146 that roots leave, and the lower distance at the widest shell."""
    width = max(h - l for l, h in zip(LO, HI))
    spans = dict(gap=(51 if loose else 64, 2), kgap=(29 if loose else 32, 2), low=(width + 1 if loose else 4**7, None), high=(147 if loose else 4**4, None), x=(45201 if loose else 4**8, None), xx=(45201 if loose else 4**8, None),
                 na=(2 * NA + 1, None), ea=(2**16, 2), nb=(2**16, None), n0=(2**20, 2), slack=(2 * r.slack + 1, 2))
    free = lambda d: degree // d if d else 1
    limbs = {k: next(n for n in range(40) if free(d) * degree**n >= span) for k, (span, d) in spans.items()}
    return 3 + {4: 3, 5: 1}.get(degree, 0) + sum(limbs.values()), limbs      # top, r and beta; the products of bits that bring the tables under the degree


def bytes_of(values, degree, rows=59, bits=25, field=5, lanes=5):
    listed, handed = smp.proof(values, degree, field, lanes)
    return listed + ceil(rows * bits / 8) + SALT, handed


base = bytes_of(557, 4)
more = lambda x, s=17: [(x[0] - base[0] + (s - 1) * (x[1] - base[1])) / 1e3, (s - 1) * (x[0] - base[0] + x[1] - base[1]) / 1e3]


def search(length, entries, floor, big, reach, s):
    """The least rows m at which the test errs with at most 2^-195.5, at d_max = 9 and the least ratio g, in tenths, that keeps the clip under 2^-88."""
    ratio = lambda m: next(g / 10 for g in range(40, 400) if (lambda x: x > m and (x - m - m * log(x / m)) / 2 / LN2 >= 88.1)(2 * (g / 10) ** 2 * log(big)))
    at = lambda m: relation.test(m, s, ratio(m), big, 9, reach, length, floor * sqrt(P), entries)
    m = 40 + bisect_left(range(40, 300), True, key=lambda m: at(m)["error"] <= -195.5)
    t = at(m)
    return m, big / t["kept"], big, reach, s, ratio(m), t["error"], t["clip"], int(4 * t["sigma"]).bit_length() + 1


if __name__ == "__main__":
    print("1. Degree of the check, row 142: values of the second stage; fewer than at degree 4; masks | B listed; handed | change in kB of a call at 17 signers, sent; received; both")
    r = by[142]
    check(all(second(x, 4, False)[0] == counts(x)[2] and {k: len(w) for k, (w, _, _) in ranges(x).items()} == second(x, 4, False)[1] for x in by.values()), "control: at degree 4 the count gives the limbs of Table 5 on all %d rows; ranges cut to the honest need save %d" % (len(by), second(r, 4, False)[0] - second(r, 4)[0]))
    for d in (5, 6, 8):
        n = second(r, d)[0]
        x = bytes_of(466 + n, d)
        print("  %d: %d; %d; %d | %.0f; %.0f | %.2f; %.2f; %.2f | on all rows %d to %d values fewer" % (d, n, 91 - n, 5 * d, *x, *more(x), sum(more(x)), min(counts(y)[2] - second(y, d)[0] for y in by.values()), max(counts(y)[2] - second(y, d)[0] for y in by.values())))
    both = lambda d, y, s: sum(more(bytes_of(466 + second(y, d)[0] + 91 - counts(y)[2], d), s))
    check(all(both(d, y, y.t) > 0 for d in (5, 6, 8) for y in by.values()), "each higher degree costs more both ways together, on each row at its T; control, five masks more would be repaid by 17 values fewer: %.2f kB" % sum(more(bytes_of(557 - 17, 5))))

    length = sqrt(NORM**2 + 45200**2 + max(h - l for l, h in zip(LO, HI)))
    print("2. A test on a, kappa c and three roots: 516 entries of length %.0f, in place of 391 of length %d. The norm of kappa falls, with three roots and two limbs, so short may end at 0.95 sqrt(P)." % (length, RX))
    check(0.95**2 + 81 * ((2 * 4**8) ** 2 + 2 * 4**8) / P < 1 < 0.96**2 + 81 * (2 * 4**8) ** 2 / P, "the equation on the pad does not wrap at this end; control, it may at 0.96 sqrt(P)")
    grid = [(big, reach, s) for big in (2, 3, 4, 6, 8, 12, 16, 32, 64) for reach in (0.95, 1.0, 1.05, 1.1, 1.15) for s in (64, 256)]
    with Pool(4) as pool:
        found = pool.starmap(search, [(RX, 391, 0.7, 2, 1.1, 32)] + [(length, 516, 0.95, *x) for x in grid], 1)
    check(found[0][0] == 59 and all(x[6] <= -195.5 and x[7] <= -88 for x in found), "control: on the entries as specified the search gives %d rows and %.1f trials; each line meets both bounds" % found[0][:2])
    print("   cap on trials in the mean | rows, trials, M, reach, s, g, log2 of error and clip, bits of an entry | B listed; handed | change in kB of a call, sent; received")
    for cap in (2.5, 5, 10, 30, 100):
        x = min(y for y in found[1:] if y[1] <= cap)
        y = bytes_of(557 - 5 + x[0] - 59, 4, x[0], x[8])
        print("   %g | %d, %.1f, %d, %.2f, %d, %.1f, %.1f, %.1f, %d | %.0f; %.0f | %.2f; %.2f" % (cap, *x, *y, *more(y)))

    limbs = lambda bound: next(n for n in range(40) if 4**n > 2 * bound)
    added = limbs(29524) + 127 * limbs(364) - 128 - 5
    print("3. Limbs for kappa, on the ranges of the key block in proofs/glaze-joined.md: %d for the first coefficient and %d for each other, so %d more values, with the norm of kappa gone; change in kB of a call %.2f; %.2f" % (
        limbs(29524), limbs(364), added, *more(bytes_of(557 + added, 4))))

    def first(no, lanes=5, checks=5, column=5, field=5, pool=0, call=0, secret=False):
        """Sent and received for a first signature. lanes: of a group; checks: of Check; column, field: of the proof; pool, call: further tosses for a pool and for a call."""
        r, (own, p, f, blocks, calls) = by[no], sign(no, True)
        s, out = r.signers, []
        toss = [80, 80 * s] if secret else [engine.COMMIT + engine.OPENING + (s - 1) * engine.TAG, (engine.COMMIT + engine.OPENING) * s + (s - 1) * engine.TAG]
        less = (r.t - 1) * (smp.proof(sum(counts(r)[:3]), 4)[1] - smp.proof(sum(counts(r)[:3]), 4, field, column)[1])
        for g in range(1, 4):
            b = next(b for b in range(1, 17) if signs(b, g, p, f, 1) >= 0.99 or b == 16)
            slots, opened, openings = late.shape("late", r.chain, r.comb, r.k, b, g, True, lanes)
            if b < 16 and slots <= engine.COMMON["slots"]:
                x = {a: (u, v) for a, u, v in engine.fields(s, slots, opened, openings, "late 256")}
                x.update({"corrections": smp.upload(s, g, checks), "early test": smp.early(s), "lists": costs.listed(s, 48 * b + 96)})
                each = 5.5 * late.call_openings(r.chain, r.comb, True, lanes) + smp.check(s, checks)[0] - less
                out.append([a + calls * (each + call * t) + w + pool * t for a, w, t in zip(own, costs.add(*x.values()), toss)])
        return min(out)

    rows = (141, 142, 143, 145, 147, 221, 203, 211, 214)
    check(all(abs(a - b) < 1e-6 for no in rows for a, b in zip(first(no), least(no)[0])), "control: five lanes give the column samples of Table 7 on its nine rows")
    lp, lane = log2(P), log2(2 / (P - 1))
    in_call = lambda checks, column, field: log2(2.0 ** (65 - checks * lp) + 72 * 2.0 ** (65 + 19.4 - column * lp) + 72 * 2.0 ** (65 - field * lp))      # 72 pairs of a corrupt prover and an honest verifier at 17 signers
    forms = (("a toss for the pool: four lanes in a group", dict(lanes=4), "pool", 72 + 4 * lane), ("a toss in the call, before Prove: three lanes in a group", dict(lanes=3), "call", 65 + 3 * lane),
             ("a toss in the call, after Prove: four lanes in Check, column test and field", dict(checks=4, column=4, field=4), "call", in_call(4, 4, 4)),
             ("the same with three in Check", dict(checks=3, column=4, field=4), "call", in_call(3, 4, 4)), ("the same with three in Check and field", dict(checks=3, column=4, field=3), "call", in_call(3, 4, 3)))
    print("4. Tossed weights, for one more round: log2 of the error over all runs | kB saved on row 142, sent; received: before the toss | less a call secret | less a toss of the engine | most on the nine rows of Table 7, before the toss")
    for name, k, where, error in forms:
        saved = lambda no, **toss: [(a - b) / 1e3 for a, b in zip(first(no), first(no, **k, **toss))]
        print("   %s: %.1f | %.1f; %.1f | %.1f; %.1f | %.1f; %.1f | %.1f; %.1f" % (name, error, *saved(142), *saved(142, secret=True, **{where: 1}), *saved(142, **{where: 1}), *(max(saved(no)[i] for no in rows) for i in (0, 1))))
    print("   fewer lanes err more: three for the pool %.1f, three in the column test %.1f; row 142 takes %.0f; %.0f kB" % (72 + 3 * lane, in_call(4, 3, 4), *[x / 1e3 for x in first(142)]))
    grown = (log2(P) + 160) / log2(smp.C["Q2"]) - 1
    print("5. The main form: Q2 of %.0f bits in place of %.0f, %.0f%% more" % (log2(P) + 160, log2(smp.C["Q2"]), 100 * grown))
    sys.exit(0 if ok else 1)
