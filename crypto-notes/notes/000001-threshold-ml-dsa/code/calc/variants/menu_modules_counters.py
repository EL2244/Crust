#!/usr/bin/env python3
"""Counters as they are sent, for the attacks on further sets of counters in section 4 of proofs/glaze-menu-modules.md.
Run: python3 menu_modules_counters.py   (from code/calc/variants; needs numpy and scipy; about a minute)

An honest prover forms counters again on the 128 places of one list, by section 3 of specs/glaze-lasting-samples.md. The leaf of the key has p = P, and the places of Upload have p = Q.
Real: moduli, cuts, margin, shifts, chunks, 20 digits of 11 bits, and the widths of noise and dither, which are rounded normal values. Ideal: an inner product with an own secret or a long tag is a uniform residue.
The corrupt verifier holds samples, digits and long keys. Its test is also handed the cut bits of each sample and two lists of noise, the true one and a decoy, and it has to tell them apart.
menu_modules_toy.py hands the verifier the hints of Lemma X3 of proofs/glaze-lasting-samples.md in place of counters, and the last lines count these hints at the real widths.
"""
import sys
from math import ceil, log2, sqrt

import numpy as np
from scipy.special import ndtr

from _lasting_samples import C, P, Q

Q2, COLS, CHUNK, SHIFTS, PLACES, FAR = C["Q2"], C["columns"], C["chunk"], C["shifts"], 128, 2 ** 62
CUT, NAME = {P: C["cut"]["P"], Q: C["cut"]["Q"]}, {P: "P", Q: "Q"}
rng = np.random.default_rng(1)


def width(chain):
    w = [1, 6]
    while len(w) < chain[0]:
        w.append(7 * w[-1] - w[-2])
    return 13.2 * sqrt(chain[1] ** 2 + sum(x * x for x in w[:chain[0]]))


ER, DT = width(C["e"]), width(C["y"])
residues = lambda n: [int.from_bytes(rng.bytes(32), "little") % Q2 for _ in range(n)]
normal = lambda w, *shape: np.rint(rng.normal(0, w, shape)).astype(np.int64)
shift = lambda p, t: Q2 // p // SHIFTS * (C["stride"] * t % SHIFTS)


class List:
    """The samples of one list. cm is the number before the cut."""

    def __init__(x, p):
        x.p, x.ce, x.os, x.w, x.er = p, Q2 // p, residues(PLACES), [v % p for v in residues(PLACES)], normal(ER, PLACES)
        x.cm = [(a + x.ce * b + int(e)) % Q2 for a, b, e in zip(x.os, x.w, x.er)]
        x.centre = [(c >> CUT[p] << CUT[p]) + (1 << CUT[p] - 1) for c in x.cm]
        x.margin = [C["W"] + 1024 * abs(c - m) for c, m in zip(x.cm, x.centre)]

    def link(x):
        """Digits and long keys at the places, which the verifier holds."""
        digits = [int(d) for d in rng.integers(-1024, 1024, COLS)]
        return digits, [[(d * a - t) % Q2 for a, t in zip(x.os, residues(PLACES))] for d in digits]

    def tags(x, link, er):
        """The long tags at the places, if the noise under these samples is er."""
        return [[(d * (c - x.ce * b - int(e)) - k) % Q2 for c, b, e, k in zip(x.cm, x.w, er, keys)] for d, keys in zip(*link)]

    def counters(x, lt, dt):
        fits = lambda row, d, a, t: all(m <= (v + int(y) + shift(x.p, t)) % Q2 % x.ce < x.ce - m for v, y, m in zip(row[a:a + CHUNK], d[a:a + CHUNK], x.margin[a:a + CHUNK]))
        return tuple(next(t for t in range(SHIFTS) if fits(row, d, a, t)) for row, d in zip(lt, dt) for a in range(0, PLACES, CHUNK))

    def keys_fit(x, link, lt, dt, ctr):
        """key = tag + digit times value, at each place and column."""
        sh = lambda c, u: shift(x.p, ctr[c * -(-PLACES // CHUNK) + u // CHUNK])
        return all(((d * x.centre[u] - keys[u] + sh(c, u)) % Q2 // x.ce - (lt[c][u] + int(dt[c][u]) + sh(c, u)) % Q2 // x.ce - d * x.w[u]) % x.p == 0
                   for c, (d, keys) in enumerate(zip(*link)) for u in range(PLACES))

    def barred(x, lt):
        """The dithers that bar the shift 0 lie in [low, high), for the edge of the nearest cell."""
        near = [[(v + x.ce // 2) % x.ce - x.ce // 2 for v in row] for row in lt]
        cut = lambda v: max(-FAR, min(FAR, v))
        return (np.array([[cut(-m - v) for v, m in zip(row, x.margin)] for row in near]), np.array([[cut(m - v) for v, m in zip(row, x.margin)] for row in near]))

    def nearest(x, lt):
        """The least distance of a long tag from an edge, over all shifts."""
        return min(abs(abs((v + shift(x.p, t) + x.ce // 2) % x.ce - x.ce // 2) - m) for row in lt for v, m in zip(row, x.margin) for t in range(SHIFTS))


chunks = lambda a, f: np.stack([f(a[..., i:i + CHUNK], -1) for i in range(0, PLACES, CHUNK)], -1)


def zeros(x, lt, dt):
    """For each set, column and chunk, whether the counter is 0."""
    low, high = x.barred(lt)
    return chunks((dt < low) | (dt >= high), np.all)


def told(p, sets):
    """The log of the ratio of the chances of the zeros under the true noise and under the decoy, on sets under fresh dithers."""
    x = List(p)
    link = x.link()
    seen = sum(zeros(x, x.tags(link, x.er), normal(DT, min(250, sets - at), COLS, PLACES)).sum(0) for at in range(0, sets, 250))

    def chance(er):
        low, high = x.barred(x.tags(link, er))
        zero = np.clip(chunks(ndtr(low / DT) + ndtr(-high / DT), np.prod), 1e-300, 1)
        return (seen * np.log(zero) + (sets - seen) * np.log(np.clip(1 - zero, 1e-300, 1))).sum()
    return chance(x.er) - chance(normal(ER, PLACES))


if __name__ == "__main__":
    held = []
    def check(text, ok): held.append(bool(ok)); print("ok  " if ok else "FAIL", text, flush=True)
    print("widths of noise and dither: 2^%.1f and 2^%.1f; cells of 2^%.0f at P and 2^%.1f at Q" % (log2(ER), log2(DT), log2(Q), log2(P)))
    for p, hidden in ((P, True), (Q, False)):
        x = List(p)
        link = x.link()
        lt = x.tags(link, x.er)
        draws = [normal(DT, COLS, PLACES) for _ in range(1000)]
        sets = [x.counters(lt, d) for d in draws]
        check("p = %s: keys fit tags on 20 sets, and the short count of zeros agrees with the counters" % NAME[p],
              all(x.keys_fit(link, lt, d, s) for d, s in zip(draws[:20], sets)) and (zeros(x, lt, np.array(draws)).reshape(len(draws), -1) == (np.array(sets) == 0)).all())
        check("p = %s: unlike sets among 1,000 on one link under fresh dithers: %d; the nearest edge lies 2^%.0f from a long tag" % (NAME[p], len(set(sets)), log2(x.nearest(lt))), (len(set(sets)) == 1) == hidden)
        moved = 0
        for _ in range(100):
            d, decoy = normal(DT, COLS, PLACES), normal(ER, PLACES)
            moved += any(x.counters(x.tags(k, x.er), d) != x.counters(x.tags(k, decoy), d) for k in (x.link(), x.link()))
        check("p = %s: pairs of links under equal dithers on which a decoy for the noise moves a counter: %d of 100" % (NAME[p], moved), (moved == 0) == hidden)
        many, one = [told(p, 2000) for _ in range(20)], [told(p, 1) for _ in range(200)]
        check("p = %s: the true noise is told from the decoy on 2,000 sets in %d of 20 trials, and on one set in %d of 200 (%d and %d leave the two alike)" % (
            NAME[p], sum(v > 0 for v in many), sum(v > 0 for v in one), many.count(0), one.count(0)),
            not any(many + one) if hidden else sum(v > 0 for v in many) >= 19 and sum(v > 0 for v in one) <= 130)
    reach = log2(PLACES * COLS * SHIFTS * 2 * (2 * C["W"] + 1) / Q)
    check("p = P: an edge lies within the bound on digit times noise less dither, for some place, column and shift of one link and list, with chance under 2^%.1f" % reach, reach < -75)
    each = lambda square: COLS * square / DT ** 2      # the precision of one set of hints on the noise
    borne = int((1 / C["hard"][1] ** 2 - 1 / ER ** 2) / each(1024 ** 2))
    check("hints: sets on one sample that leave the noise wider than the %d of the instance, at digits of 1,024: %d" % (C["hard"][1], borne), borne == C["parties"] - 1)
    print("hints: sets under fresh dithers that halve the width of the noise: %d at digits of 1,024 and %d at uniform digits; that cut it to 1/2: 2^%.0f and 2^%.0f" % (
        ceil(3 / ER ** 2 / each(1024 ** 2)), ceil(3 / ER ** 2 / each(1024 ** 2 / 3)), log2(4 / each(1024 ** 2)), log2(4 / each(1024 ** 2 / 3))))
    sys.exit(0 if all(held) else 1)
