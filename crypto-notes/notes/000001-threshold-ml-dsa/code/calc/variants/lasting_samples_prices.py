#!/usr/bin/env python3
"""The prices of proofs/glaze-lasting-samples.md: Glaze on the lasting engine with commitments by one sample.
Run: python3 lasting_samples_prices.py   (from code/calc/variants; needs numpy, scipy and mpmath; about a minute)

kB sent; received by one party. Engine, signing, pools and rounds are counted as in lasting_late_prices.py, and samples by _lasting_samples.py.
Control: with the proof and tests of the lasting pool the same count returns the printed price of proofs/glaze-lasting-pool.md.
"""
import os
import re

import _lasting_samples as smp
from _lasting_samples_relation import counts
from lasting_late_prices import *

VALUES, DEGREE, ZED, SALT = 557, 4, ceil(59 * 25 / 8), 32
show = lambda x: "none" if x is None else "%.0f; %.0f (%.2f)" % (x[0][0] / 1e3, x[0][1] / 1e3, x[4])
LISTED, HANDED = smp.proof(VALUES, DEGREE)[0] + ZED + SALT, smp.proof(VALUES, DEGREE)[1]


@functools.cache
def sign(no, new):
    r = by[no]
    if not new:
        return signing(no, False, True)
    listed, handed = smp.proof(sum(counts(r)[:3]), DEGREE)
    x = price(r, k=r.k, proof=listed + ZED + SALT + handed, up_call=(r.t - 2) * handed)
    blocks, key = x["attempts"] / r.k, (KEY_PROOF + 70) / x["size"]
    own = 1e3 * x["sent"] - x["attempts"] * (x["coins"][0] + key) - 48 * blocks, 1e3 * x["got"] - x["attempts"] * (x["coins"][1] + key * r.signers) - 48 * r.signers * blocks
    return own, 1 - (1 - 1 / mean_block(r.level)) ** r.k, x["passes"], blocks, 1 / x["passes"]


def parts(no, b, g, tree, new):
    """Fields of a pool and of a call, or None past the caps."""
    r = by[no]
    s, (slots, opened, openings) = r.signers, late.shape("late", r.chain, r.comb, r.k, b, g, tree)
    if slots > engine.COMMON["slots"] or g > 64:
        return None
    f = {a: (x, y) for a, x, y in engine.fields(s, slots, opened, openings, "late 256", 10 * g)}
    if new:
        f["corrections"], f["early test"] = smp.upload(s, g, 5), smp.early(s)
    f["lists"] = costs.listed(s, 48 * b + 96)
    eps = 5.5 * late.call_openings(r.chain, r.comb, tree)
    chk = smp.check(s, 5) if new else [x - 16.5 * y for x, y in zip(engine.check_call(s, 5, "late 256"), (1, r.t - 1))]
    return f, (eps + chk[0], eps + chk[1]), slots


def least(no, m=1, rule=0.99, trees=(True,), new=True):
    r, (own, p, f, blocks, calls), out = by[no], sign(no, new), []
    for tree in trees:
        for g in range(m, m + 3 + m // 8):
            for b in range(m, 12 if rule is None else 4 * m + 13):
                chance, x = signs(b, g, p, f, m), parts(no, b, g, tree, new)
                if x is None:
                    break
                if rule is None or chance >= rule:
                    cost = [a + calls * e + w / m / (chance if rule is None else 1) for a, e, w in zip(own, x[1], costs.add(*x[0].values()))]
                    start, more, call = late.first_rounds("late", r.chain, 6, 0, tree, False)
                    out.append((cost, b, g, x[2], repeated(b, g, p, f, start - call, more, call) if rule is None else start + more * (blocks - 1) + call * (calls - 1), tree))
                    if rule:
                        break
    return min(out, default=None)


if __name__ == "__main__":
    old = least(142, new=False)
    ok = show(old).startswith("236; 687 (16.") and round(old[4]) == 17
    print("control: the proof and tests of the lasting pool on row 142 give %s (printed 236; 687 in 17 rounds): %s" % (show(old), "holds" if ok else "MISSED"))
    print("1. A proof of a score: %.0f B listed and %.0f B handed to each verifier; with path and link %.0f B from each prover at a block of ten, against %.0f and %.0f" % (
        ceil(LISTED), ceil(HANDED), ceil(LISTED) + ceil(HANDED) + 48 * 4 + 24, MERGED[0] + 48 * 4 + 24, MERGED_TOSSED[0] + 48 * 4 + 24))
    print("2. A first signature: row | lasting pool, plain | tossed | tossed, repeated | samples, tree | no tree | repeated | pools")
    for no in (141, 142, 143, 145, 147, 221, 203, 211, 214, 212):
        was = [best(no, "late", merged=True, toss=t, rows=("late 256",), rule=u) for t, u in ((False, 0.99), (True, 0.99), (True, None))]
        now = [least(no), least(no, trees=(False,)), least(no, rule=None) or least(no, rule=None, trees=(False,))]
        print("%d %s | %s | %s" % (no, by[no].name, " | ".join(map(show, was + now)), "; ".join("%d blocks, %d groups%s" % (x[1], x[2], "" if x[5] else ", no tree") for x in now if x)))
    x = least(142)
    f, call, _ = parts(142, x[1], x[2], True, True)
    own, calls = sign(142, True)[0], sign(142, True)[4]
    proofs = calls * (LISTED + 16 * HANDED), calls * 16 * (LISTED + HANDED)
    tests = costs.add(f["corrections"], f["early test"], [calls * y for y in smp.check(17, 5)])
    print("3. Row 142 by part, kB: proofs %.2f; %.2f, tests %.2f; %.2f, other signing %.2f; %.2f, engine and lists %.2f; %.2f" % (
        *[y / 1e3 for y in (*proofs, *tests, own[0] - proofs[0], own[1] - proofs[1], x[0][0] - own[0] - tests[0], x[0][1] - own[1] - tests[1])],))
    print("   fields: %s; a call adds %.1f" % (", ".join("%s %.1f; %.1f" % (a, u / 1e3, v / 1e3) for a, (u, v) in f.items()), call[0] / 1e3))
    tos = best(142, "late", merged=True, toss=True, rows=("late 256",))
    was = {a: u for a, u, _ in engine.fields(17, tos[3], 0, 0, "late 256", 6 * tos[2])}
    print("   the tossed form of the lasting pool: proofs %.2f; %.2f, tests %.2f each way; with no tree %s; row 212 repeated with no tree, %s against %s" % (
        calls * MERGED_TOSSED[0] / 1e3, calls * 16 * MERGED_TOSSED[0] / 1e3, (was["corrections"] + was["early test"] + calls * engine.check_call(17, 3, "late 256")[0]) / 1e3,
        show(best(142, "late", merged=True, toss=True, rows=("late 256",), trees=(False,))), show(least(212, rule=None, trees=(False,))), show(best(212, "late", merged=True, toss=True, rows=("late 256",), trees=(False,), rule=None))))
    print("4. m messages on one pool, row 142: m | samples, no tree | tree | the lasting pool at its least: price, form, proof, layout")
    for m in (2, 3, 5, 9, 10):
        was, *kind = min((y, g, "tossed" if t else "plain", "merged blocks" if mg else "key blocks") for t in (False, True) for g in ("main", "early", "late") for mg in (False, True) for y in [best(142, g, m, toss=t, merged=mg, trees=(False, True), rows=("late 256",))] if y)
        print("%d | %s | %s | %s, %s, %s, %s, %s" % (m, show(least(142, m, trees=(False,))).split(" (")[0], show(least(142, m)).split(" (")[0], show(was).split(" (")[0], *kind, "tree" if was[-1] else "no tree"))
    form = setup.Form(degree=256, rank=32, bits=132, **setup.LATE)
    rival, before = on_squares(142)[0][0], best(142, "late", merged=True, toss=True, rows=("late 256",))[0][0]
    for name, g in (("17 of 25", form), ("13 of 19", replace(form, parties=19, signers=13))):
        print("5. Set-up at %s: %.0f; %.0f MB, store %.0f MB (the lasting pool: %.0f; %.0f and %.0f)" % (name, *[y / 1e6 for y in (*smp.total(g), smp.store(g), *setup.total(g), setup.store(g))]))
    up_ = smp.total(form)[0]
    print("   repaid against the pool of squares after %d new sets of a party, %d of the group; against the set-up of the lasting pool, %.1f MB less, after %d" % (
        ceil(up_ / (rival - x[0][0])), ceil(up_ * 25 / 17 / (rival - x[0][0])), (up_ - setup.total(form)[0]) / 1e6, ceil((up_ - setup.total(form)[0]) / (before - x[0][0]))))
    span = lambda *runs: len({y // 256 for at, n in runs for y in range(at, at + n)})  # ring elements that hold these places
    slice_ = 3 + 10 * x[2]
    elements = sum(span((0, 48), (48 + slice_ * i, slice_)) + span((0, VALUES), (VALUES + 20 * i, 20)) for i in range(16)) / 16
    vectors = 16 * elements + span((0, 48 + 16 * slice_)) + span((0, VALUES + 16 * 20)) + (x[1] - 1) * span((0, 400))  # of the partners, own, and own leaves of the other blocks
    mults, transforms, draws = smp.work(17, elements, 48 + slice_ + VALUES + 20)
    print("6. Work on samples at 17 signers, beside the engine, noises and the matrices of tests: %.2f ring elements toward a partner, %d vectors from streams, %d products of ring elements, %d transforms of keys at Upload and again at a call, %.1f million draws for dithers, %.0f MB of streams for dithers and vectors; the set-up draws %.1f billion values" % (
        elements, vectors, mults, transforms, draws / 1e6, (16 * draws + vectors * 39 * 256 * 22) / 1e6, 2 * 24 * 20 * 96 * 39 * 256 * 2 / 1e9))
    print("   the coordinator moves %.1f MB, against %.1f" % (17 * sum(x[0]) / 1e6, 17 * sum(best(142, "late", merged=True, toss=True, rows=("late 256",))[0]) / 1e6))
    draws_ = lambda v, count: count * (20 * v + 1) * 2.0 ** -99.7
    worst_ = max(QA * max(r.honest) / r.k * (draws_(r.t - 1, VALUES) + draws_(1, 20 * (r.t - 1))) for r in by.values())
    print("   the factor of the samplers in nats: proofs %.4f at most on all rows, tests of 2^64 runs %.5f, set-ups at the cap %.4f" % (worst_, 2.0 ** 64 * (draws_(31, 48) + draws_(1, 31 * 643)), 2 ** 10 * 32 * (2 ** -24.3 + draws_(31, 8207))))
    poly = min((VALUES + 130 + 16 * (s + 5) + 5 * (up(VALUES + 130, s) + 5 * up(d * (s + 4) + s, s + 5)) + 5 * (d * (s + 4) + s - 1), s, d) for s in range(4, 60) for d in (DEGREE,))
    print("7. Roads not taken. Polynomials on fresh rows from leaves, distance 17, five points and five sums: %d residues, %.1f kB for each verifier, %.0f kB each way" % (poly[0], 5.5 * poly[0] / 1e3, 16 * 5.5 * poly[0] * calls / 1e3))
    d = lambda n: sum(sum(1 for j in range(e) if math.gcd(j, e) == 1) / e for e in range(1, n + 1) if n % e == 0) / n
    worst = max(d(n) for n in range(2, 400) if 120 % n)
    print("   tags under noise on shares of the key: a column passes with %.3f at L = 120, so %d columns, %.0f MB of keys for pairs" % (worst, ceil(132 / -log2(worst)), ceil(132 / -log2(worst)) * 8192 * 16.5 * 24 / 1e6))
    seen = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "any_set_rivals.out")).read()
    pair = lambda head, i: [float(v) for v in re.search(head + r"[^\n]*", seen).group(0).split(" | ")[i].split(",")[0].split(";")[:2]]
    print("8. Proofs by vector OLE on LPN, moved from the main to the late form on the printed lines of any_set_rivals.out: %.0f; %.0f" % tuple(
        a - b + c for a, b, c in zip(pair("the last, with proofs by vector OLE", 2), pair("masks from an LPN function, main form", 1), pair("masks from an LPN function, late form", 1))))
    print("   a proof hands %.0f B to a verifier, of which counters take %.0f" % (ceil(HANDED), smp.counters("P", VALUES + 20)))
    sys.exit(0 if ok else 1)
