"""Figures of proofs/seed-engine-large-forms.md, seed-engine-packed.md, seed-engine-quantum.md and seed-engine-quantum-specified.md.

Run: python3 seed_engine_d.py
Terms are base-2 logarithms. The formulas and caps of the lift come from variants/engine_quantum_terms.py, and two inputs from stored outputs.
"""
import re
import sys
from math import comb, log2
from pathlib import Path

EXPLORE, bad = Path(__file__).resolve().parent.parent / "variants", []
L = {}
exec((EXPLORE / "engine_quantum_terms.py").read_text().split("\ncontrols()\n")[0], L)      # definitions only
add, root, hc, luck, col, theta, c_d, up, yedoma = (L[k] for k in "add root hc luck col theta c_d up yedoma".split())
q, LQ, DEL, CALL, TREE, LINK, THETA = (L[k] for k in "q LQ DEL CALL TREE LINK THETA".split())
n, NB, NS, QT, W, NU = (L[k] for k in "N_ NB NS QT W NU".split())
Q, NONE = 128, -1e9
ROWS = ((3, 1), (5, 2), (10, 3), (17, 8), (25, 8), (25, 12))
# the search among challenges at 2^128 queries: last column of the table on luck in variants/engine_quantum_terms.out
SEARCH = {int(d): int(s) for d, s in re.findall(r"^  128 (40|64) \|.*\| (-\d+)$", (EXPLORE / "engine_quantum_terms.out").read_text(), re.M)}
# pads set late, 8 of 25, all set-ups dealt, depth 2^64: variants/engine_quantum_specified.out
DEALT = float(re.search(r"all set-ups dealt.*?(-[\d.]+) at 2\^64", (EXPLORE / "engine_quantum_specified.out").read_text()).group(1))


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    bad.extend([] if holds else [name])


def table4(N, f, D, priced, y=NONE, prf=None):
    """The six entries of a row of Table 4 of the lift, by Theorems 2 and 3 there, with y for the stock term.
    prf: the number of priced PRF terms among h honest holders, in place of 3 Theta 2^-256 in the first two entries."""
    s, th = add(Q, n), theta(Q, D, n)
    u, v = (D + Q) / 2 - 128, s / 2 - 128
    adv = 2 + 2 * u if priced else NONE
    nct, sets, core = log2(N * (N - 1)), log2(comb(N, f)), THETA + y
    lk = luck([CALL["Yedoma"], TREE], W, NU, Q, D, n, NS)
    rest = add(col(Q, D, n), QT + add(-256, -256, -11 * LQ), log2(1.02) + NB + LINK, -256)
    x0 = add(1 + (D + Q + n + DEL) / 2, (s + n + DEL) / 2)
    e0 = add(1 + 2 * n + DEL, s + n + DEL, nct - 174.8, 2 * nct - 256)
    wrap = lambda e1, x, e: root(x0, add(e0, e1, root(x, e)))

    def static(h):
        ef = log2(prf(h)) + adv if prf else log2(3) + th - 256
        return wrap(log2(h * (h - 1)) + adv, add(2 + u, 1.5 + nct + v), add(rest, ef, add(log2(5) + n, 2 * nct) - 256, core))

    guess = add(lk, log2(comb(N, 2)) + static(N - f), *[log2(comb(N, j)) + static(N - j) for j in range(f + 1)])
    kem, a = nct + adv, 2 + Q - 256 + 0.01
    xk, ek = add(log2(c_d(D)) + kem / 2, 2 + u + (1 + nct) / 2), add(1 + kem, nct + th - 255, 2 * nct - 256)
    xn, en = add(log2(c_d(D)) + kem / 2, 2 + (D + a) / 2), add(1 + kem, root(1 + (D + a) / 2, 2 + n - 256 + 0.01))      # named
    x1 = add(1.5 + u, v + nct / 2, 1 + u, v + sets / 2, x0)
    e1 = add(2 + n - 256, s + add(nct, sets) - 256, 2 * add(nct, sets) - 256, e0)
    pads, named = (add(lk, wrap(e, add(x, x1), add(e1, rest, core))) for x, e in ((xk, ek), (xn, en)))
    P = log2(N / (N - f)) + THETA
    shift = add(lk, wrap(ek, add(xk, x1), add(e1, rest, P + root(add(x1, xk, x0), add(e1, ek, rest, e0, y)))))
    cell = sets + log2(1 + 2**THETA) + add(rest, log2((N - f) * (N - f - 1) + 1) + adv)
    plain = add(lk, wrap(ek, xk, add(cell, nct + adv, P + root(add(xk, x0), add(ek, e0, y)))))
    return add(lk, static(N)), guess, pads, named, shift, plain


def printed(N, f, D, priced):
    r = yedoma(N, f, Q, D, priced)
    return r[1], r[2], r[3], yedoma(N, f, Q, D, priced, True)[3], r[4], r[6]


CASES = [(N, f, D, pr) for N, f in ROWS for D in (40, 64) for pr in (False, True)]
gap = lambda y: max(abs(a - b) for c in CASES for a, b in zip(table4(*c, y), printed(*c)))
check("with no stock term the six entries are those of engine_quantum_terms.py, in %d rows" % len(CASES), gap(NONE) < 1e-9)
check("control: with a stock term of 2^-60 they are not", gap(-60) > 1)

print("\nseed-engine-large-forms.md, Work: M = 100, points of w = 8 bits, or one residue")
got = [log2(x) for x in (800**3, 800**2, 100**3, 100**2)]
check("(wM)^3 and (wM)^2: 2^%.2f, 2^%.2f on bits, 2^%.2f, 2^%.2f over a prime field; printed under 2^29, 2^20, 2^20, 2^14" % tuple(got), all(b - 1 < a < b for a, b in zip(got, (29, 20, 20, 14))))
print("seed-engine-large-forms.md, Costs: 20 sums, notes of 10 bits, quotients of 31 bits (specs/seed-engine.md, ties modulo p)")
notes, public = 99 * 32, 20 * (10 + 31) / 8
check("notes under (b) from 99 owners: %d bytes; printed 3.2 kB" % notes, round(notes / 1e3, 1) == 3.2)
check("form (f): %.1f bytes from a dealer, %.1f kB from 99 others, %d leaves; printed 103, 10 and 820" % (public, 99 * public / 1e3, 20 * (10 + 31)), (-(-public // 1), round(99 * public / 1e3), 20 * 41) == (103, 10, 820))
check("a list of d(d + 1) whole elements (variants/_large.py) grows by 2(d + 1) with one more level", all((d + 1) * (d + 2) - d * (d + 1) == 2 * (d + 1) for d in range(1, 40)))

print("\nseed-engine-packed.md, Both directions: n = 25, degree d = 12, five gates to a wire, three bits to an element")
el = [24 + k * (24 - 12) for k in (1, 2)]      # n - 1 + k(n - 1 - d): Theorems 4.4 and 4.5 of Benhamouda et al., 2021
bits = [el[0] * 5 / 15, el[0] * 6 / 15, el[1] * 6 / 15]
check("elements %d and %d, field over %d; bits for an AND %.1f in GF(32), %.1f and %.1f in GF(64); printed 12, 14.4 and 19.2" % (*el, 25 + 12 + 5 + 1, *bits), el == [36, 48] and [round(x, 1) for x in bits] == [12, 14.4, 19.2] and 32 < 43 < 64)
print("seed-engine-packed.md, Hand-off: 8 of 25 on five slots, so panels of f + 5")
hand = log2(8 + 5) + 64 + 128 - 256
check("2^64 batches, 2^128 calls, keys of 32 bytes: %.2f; printed -60.3" % hand, round(hand, 1) == -60.3)

print("\nseed-engine-quantum.md, section 1: q^-9 for q^-10 and q^-11 in the term of the link")
link = lambda sums, ell: add(-sums * LQ, log2(q + 1) + 43 - log2(2**ell - 1))
rise = max(link(9, ell) - link(k, ell) for k in (10, 11) for ell in range(256, 261))
check("largest rise at 256 to 260 bits: %.5f bit; printed under 0.001" % rise, rise < 0.001)
check("control: at 320 bits the rise is %.0f bits" % (link(9, 320) - link(11, 320)), link(9, 320) - link(11, 320) > 1)
print("seed-engine-quantum.md, section 2: the link in one list, eleven sums and 320 bits")
one = [hc(link(11, 320), W, NU, Q, D, n) for D in (40, 64)]
check("term %.1f, HC %.2f at depth 2^40 and %.2f at 2^64; printed -82.4 and -58.4" % (link(11, 320), *one), [up(x) for x in one] == ["-82.4", "-58.4"])
print("seed-engine-quantum.md, section 7: the guess among 25, advantages priced as in the brackets of Table 4")
for name, count in (("two PRF terms for each honest pair", lambda h: h * (h - 1)), ("with one more term, as engine_quantum_terms.py counts", lambda h: h * (h - 1) + 1)):
    g = [table4(25, f, 64, True, prf=count)[1] for f in (8, 12)]
    check("%s, depth 2^64: %.2f at 8, %.2f at 12; printed -31.8 and -29.1" % (name, *g), [up(x) for x in g] == ["-31.8", "-29.1"])
for D, want in ((64, [-12, -9]), (40, [-36, -33])):
    g = [table4(25, f, D, False, SEARCH[D])[1] for f in (8, 12)]
    check("with the search, %d, as the stock term and no advantage, depth 2^%d: %.2f at 8, %.2f at 12; printed %d and %d" % (SEARCH[D], D, *g, *want), [round(x) for x in g] == want)

print("\nseed-engine-quantum-specified.md, section 5: the four terms put for y in Table 4, Q_c up to 2^70")
four = lambda D: theta(Q, D, n) + add(-255, 70 - 512)
ups = [max(table4(*c, four(c[2]))[i] - table4(*c)[i] for c in CASES) for i in range(6)]
print("  largest rise in bits: static %.3f, guess %.3f, pads set late %.3f, named %.3f, shift %.3f and %.3f" % tuple(ups))
check("printed under 0.05, under 0.4, and under 0.2 for all others", ups[0] < 0.05 and ups[1] < 0.4 and max(ups[2:]) < 0.2)
a, b = table4(25, 8, 64, False)[1], table4(25, 8, 64, False, four(64))[1]
check("the guess at 8 of 25, depth 2^64: from %.2f to %.2f; printed -37.0" % (a, b), up(b) == "-37.0")
print("seed-engine-quantum-specified.md, section 7: pads set late, 8 of 25, depth 2^64")
own, named = table4(25, 8, 64, False)[2:4]
check("own runs %.2f, dealt %.2f, named %.2f: gaps %.2f and %.2f; printed 5.6 and 5.2" % (own, DEALT, named, own - DEALT, own - named), (round(own - DEALT, 1), round(own - named, 1)) == (5.6, 5.2))
deals = {D: SEARCH[D] - (2 + 2 * ((D + Q) / 2 - 128)) for D in (40, 64)}
check("limit 1: terms of 4u^2 that reach the search: 2^%d at depth 2^40, 2^%d at 2^64; printed 2^29" % (deals[40], deals[64]), set(deals.values()) == {29})
sys.exit(1 if bad else 0)
