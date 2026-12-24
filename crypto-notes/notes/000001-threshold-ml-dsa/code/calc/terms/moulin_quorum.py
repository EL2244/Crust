#!/usr/bin/env python3
"""Searches among challenges and further terms beside the bounds on Moulin: proofs/moulin-quorum.md (sections 8 and 10),
proofs/moulin-quorum-adaptive.md (sections 3 and 6), proofs/sponge.md (section 4) and proofs/moulin-signing.md (section 2 and the
end of the proof).

Run: python3 moulin_quorum.py

The terms are those of the pages, as in ../moulin/quorum-terms.py, quorum-adaptive-terms.py and sponge-terms.py, and are first compared
with the outputs of these scripts. A search among N challenges is priced at qhat / N, or at 4 q^2 / N for q queries in superposition with no bound on
depth (security/margins.md, five cost models). Prices of MLWE are read from ../margins/tables.out. Logarithms are binary.
The pages that say where the bounds end are searched for these values.
Each line gives the value, the printed figure and how it is rounded. The script exits with 1 if a figure is not met."""
import re
import sys
from fractions import Fraction as F
from math import ceil, comb, log2, pi
from pathlib import Path

CALC = Path(__file__).resolve().parent.parent
two = lambda e: F(2) ** e if e == int(e) else F(2.0 ** e)
lg = lambda x: log2(F(x).numerator) - log2(F(x).denominator)
K = F(21, 20)
bad = []

def met(v, page, how): return {"up": ceil(v), "nearest": round(v), "tenth": round(v, 1)}[how] == page
def show(label, values, page, how):
    ok = len(values) == len(page) and all(met(v, p, how) for v, p in zip(values, page))
    bad.extend([] if ok else [label])
    print(f"  {label}:", *[f"{v:.2f}" for v in values], "| printed", *page, f"({how})", "ok" if ok else "WRONG")
def holds(label, ok):
    bad.extend([] if ok else [label])
    print(f"  {label}:", "ok" if ok else "WRONG")
def reach(bound, lo=0.0, hi=300.0):
    """log q_H at which an increasing bound reaches 1"""
    for _ in range(40):
        mid = (lo + hi)/2
        lo, hi = (lo, mid) if bound(two(mid)) >= 1 else (mid, hi)
    return hi
def line(name, start): return next(l for l in (CALC/name).read_text().splitlines() if l.startswith(start))

TAU = {44: 39, 65: 49, 87: 60}   # FIPS 204, Table 1
N = {s: comb(256, t)*2**t for s, t in TAU.items()}
QUORUM = {65: (F(153, 100), F(159, 100), 195), 87: (F(34, 25), F(141, 100), 259)}   # L, L_Q, exponent of beta (Table 2)
def sigma(q, n): return q*(n + 1)*two(-321) + (n + 1)**2*two(-300) + q*q*two(-512)
def delta(y, q, n, c): return two(-278) + 65*q*two(-262) + 6*q*q*two(-512) + (c*(c + two(8)*n) + n*q*two(-239))*y
def sigma_q(s, q, n): return q**3*two(-509) + n*two(-196) + n*q*two(-259) + (n + 1)*((s + 1)**2*two(-312) + q*two(-319)) + (n + 1)**2*two(-299)
def delta_q(y, s, q, n, c): return two(-278) + 9*s*q*two(-250) + q*q*two(-269) + q**3*two(-500) + (c*(c + two(9)*n) + n*q*two(-236))*y
def delta_a(y, q, n, c): return two(-278) + 17*q*two(-259) + 85*q*q*two(-512) + (c*(c + two(10)*n) + q*q*two(-253))*y
y = two(-255); G = two(10); C = G*G; QH, M = two(64), two(40)
def t1(s, qh, n, g=G, c=C, d=1): q = qh + two(33)*(n + 1); return K*(g*(two(-QUORUM[s][2]) + sigma(q, n)) + d*delta(y, q, n, c))
def t2(s, qh, n, g=G): w = qh + two(32)*(n + 1); return K*(K*g*2*two(-QUORUM[s][2]) + g*sigma_q(qh, w, n) + delta_q(y, qh, w, n, C))
def s1(s, qh, n, g=G, e=33): return K*g*QUORUM[s][0]*(qh + two(e)*(n + 1))/N[s]
def s2(s, qh, g=G): return K*K*g*QUORUM[s][1]*4*qh*qh/N[s]
def check(u, v): return u*(v + two(110))*two(-384)
def a1(s, qh, n): q = qh + two(34)*(n + 1); return K*(G*(two(-QUORUM[s][2]) + sigma(q, n)) + check(n, two(127)) + delta_a(y, q, n, C))
# over one permutation (sponge.md, Theorem 5 at l = 0, u = n, nu = 2^127); cca adds the terms of Proposition 4 but the failures
TABLES = {65: two(-290), 87: two(-364)}
def meet(k, q): return k*q*two(-256) + q*q*two(-512) + two(-279)
def sp(q): return (q + 1)*two(-254) + (q + 1)**2*two(-509)
def p1(s, qp, n, g=G, k=G):
    q = qp + two(33)*(n + 1)
    return K*(g*(two(-QUORUM[s][2]) + sigma(q, n)) + delta(y, q + 3*qp, n, k*k) + meet(k, q) + 2*TABLES[s]) + sp(q)
def pa(s, qp, n, g=G, k=G, cca=0):
    q = qp + two(34)*(n + 1)
    more = cca*(k*k*(two(10)*n*y + (q + 3*qp)*two(-256)) + (k*k + 1)*TABLES[s])
    return K*(g*(two(-QUORUM[s][2]) + sigma(q, n)) + check(n, two(127)) + delta_a(y, q + 3*qp, n, k*k) + meet(k, q) + TABLES[s] + more) + sp(q)
# chained Moulin (Table 4): L, L_Q, exponents of beta and delta_0
CHAINED = {65: (F(152, 100), F(154, 100), 195, 200), 44: (F(135, 100), F(137, 100), 131, 278)}
def c2(s, qh, n, g=G):
    e, d = CHAINED[s][2:]; w = qh + two(32)*(n + 1)
    dq = two(-d) + w*w*two(-245) + w**3*two(-372) + (C*(C + two(9)*n) + n*w*two(-236))*y
    sq = w**3*two(-509) + n*two(-196) + n*w*two(-259) + (n + 1)*w*w*two(-309) + (n + 1)**2*two(-299)
    return K*(K*g*2*two(-e) + g*sq + dq)
def cs1(s, qh, n): return K*G*CHAINED[s][0]*(qh + two(33)*(n + 1))/N[s]
def cs2(s, qh, g=G): return K*K*g*CHAINED[s][1]*4*qh*qh/N[s]
sets = lambda n, f: sum(comb(n, j) for j in range(f + 1))
def guess(s, qh, n): return t2(s, qh + two(31)*n, n)   # small quantum terms of one choice in Theorem 5

print("The terms against the stored outputs")
for s in QUORUM:
    for a, b in [(64, 40), (64, 59)]:
        w = line("moulin/quorum-terms.out", f"{s} {a} {b} |").split()[4:6]
        show(f"Theorems 1 and 2, ML-DSA-{s}, q_H = 2^{a}, n = 2^{b}", [lg(t1(s, two(a), two(b))), lg(t2(s, two(a), two(b)))], [int(x) for x in w], "up")
show("Theorem 2, chained at ML-DSA-44, first row", [lg(c2(44, QH, M))], [int(line("moulin/quorum-terms.out", "44 64 40").split()[5])], "up")
show("adaptive Theorem 1 and one choice of the guess, ML-DSA-65, first row", [lg(a1(65, QH, M)), lg(guess(65, QH, M))],
     [int(line("moulin/quorum-adaptive-terms.out", "65 64 40").split()[6]), int(line("moulin/quorum-adaptive-terms.out", "65 one choice").split()[-1])], "up")
SPONGE = [(64, 40), (64, 59), (128, 40)]   # rows of Table 1 of sponge.md
stored = (CALC/"moulin/sponge-terms.out").read_text().splitlines()
for s in QUORUM:
    for a, b in SPONGE:
        w, cca = (l.split() for l in stored if l.startswith(f"{s} {a} {b} |"))
        show(f"over a permutation, static, adaptive, adaptive to IND-CCA, ML-DSA-{s}, q = 2^{a}, n = 2^{b}",
             [lg(p1(s, two(a), two(b))), lg(pa(s, two(a), two(b))), lg(pa(s, two(a), two(b), cca=1))], [int(w[5]), int(w[8]), int(cca[5])], "up")
show("challenges at ML-DSA-44, 65, 87", [lg(N[s]) for s in N], [192.8, 225.3, 257.0], "tenth")

print("moulin-quorum.md, section 8, k = r = g = 2^10 and gamma = 2^-255 unless said")
for s, add, end in [(65, [-141, -84], [215, 107]), (87, [-173, -116], [247, 123])]:
    show(f"ML-DSA-{s}, the search adds to Theorems 1 and 2 in the first row", [lg(s1(s, QH, M)), lg(s2(s, QH))], add, "up")
    show(f"ML-DSA-{s}, log q_H from which they are trivial", [reach(lambda q: t1(s, q, M) + s1(s, q, M)), reach(lambda q: t2(s, q, M) + s2(s, q))], end, "up")
show("ML-DSA-65, the same at g = 1", [reach(lambda q: t1(65, q, M, 1) + s1(65, q, M, 1)), reach(lambda q: t2(65, q, M, 1) + s2(65, q, 1))], [225, 112], "up")
price = lambda row: [float(x) for x in line("margins/tables.out", f"| {row}, MLWE").split("|")[4:8:3]]
mlwe, kem = price("ML-DSA-65"), price("ML-KEM-768")
show("prices by core-SVP and in gates, MLWE of ML-DSA-65 and ML-KEM-768", mlwe + kem, [181.0, 203.8, 180.2, 196.4], "tenth")
holds("2^192 calls and 2^(192 + 18) gates lie past them", max(mlwe[0], kem[0]) < 192 and max(mlwe[1], kem[1]) < 210)
show("one try by run, k = r = 25, q_H = 2^60, n = 2^26", [lg(t1(65, two(60), two(26), 1, 625))], [-194], "up")
holds("one bit more of moves passes 2^-194", t1(65, two(60), two(27), 1, 625) > two(-194))
show("the same at 2^64 and 2^59, with and without delta", [lg(t1(65, QH, two(59), 1, 625, d)) for d in (1, 0)], [-163, -169], "up")

print("moulin-quorum.md, section 10, Table 4, first row: ML-DSA-65 and 44")
show("the search adds to Theorem 1", [lg(cs1(f, QH, M)) for f in CHAINED], [-141, -109], "up")
show("to Theorem 2", [lg(cs2(f, QH)) for f in CHAINED], [-84, -52], "up")
show("log q_H from which Theorem 2 is trivial", [reach(lambda q: c2(f, q, M) + cs2(f, q)) for f in CHAINED], [107, 91], "up")
show("the same at g = 1", [reach(lambda q: c2(f, q, M, 1) + cs2(f, q, 1)) for f in CHAINED], [112, 96], "up")
L, LQ, beta = CHAINED[44][:3]
passes = [reach(lambda q: L*q/N[44]*two(beta)), reach(lambda q: LQ*4*q*q/N[44]*two(beta - 1))]
show("ML-DSA-44, log qhat and log q_H from which the search passes the term of the layer", passes, [62, 31], "up")
# Grover over z, c fixed, h = 0: pi/4 sqrt(N) rounds, each with one block of H and two (one) of SampleInBall, computed and uncomputed
grover = [log2(pi/4*2*(1 + b)) + lg(N[f])/2 for f, b in [(65, 2), (44, 1)]]
show("log of the calls of a search that forges", grover, [115, 98], "nearest")
holds("both lie under the cap of 2^120", max(grover) < 120)

print("sponge.md, section 4, rows of Table 1")
TABLE1 = [(two(a), two(b)) for a, b in SPONGE]
for s, page in [(65, [-141.7, -122.7, -86.7]), (87, [-173.5, -154.5, -118.5])]:
    show(f"ML-DSA-{s}, the search with the factor 1.05 g L, static", [lg(s1(s, *r)) for r in TABLE1], page, "tenth")
    show(f"ML-DSA-{s}, bits more if adaptive", [lg(s1(s, *r, e=34)/s1(s, *r)) for r in TABLE1], [1, 1, 0], "tenth")
holds("ML-DSA-65, it passes the static and the adaptive sums by 30 bits or more",
      all(s1(65, *r) > two(30)*p1(65, *r) and s1(65, *r, e=34) > two(30)*pa(65, *r) for r in TABLE1))
holds("ML-DSA-65, it passes the adaptive sums to IND-CCA by 18 bits or more", all(s1(65, *r, e=34) > two(18)*pa(65, *r, cca=1) for r in TABLE1))
show("ML-DSA-65, bits by which it passes the term for failures in the first row", [lg(s1(65, QH, M, e=e)/(K*C*two(-164.8))) for e in (33, 34)], [3, 4], "nearest")
holds("ML-DSA-87, it adds under one bit to each sum", all(s1(87, *r) < p1(87, *r) and s1(87, *r, e=34) < pa(87, *r) for r in TABLE1))
ends = lambda s, g, k: [reach(lambda q: p1(s, q, n, g, k) + s1(s, q, n, g)) for n in (M, two(59))] + \
    [reach(lambda q: pa(s, q, n, g, k) + s1(s, q, n, g, 34)) for n in (M, two(59))]
show("ML-DSA-65, log q from which (a) and (b) are trivial, n = 2^40 and 2^59", ends(65, G, G), [215]*4, "up")
show("the same at g = 1", ends(65, 1, G), [225]*4, "up")
show("ML-DSA-87, the same at g = 2^10", ends(87, G, G), [246]*4, "up")
joined = reach(lambda q: pa(87, q, M, cca=1) + s1(87, q, M, e=34))
show("ML-DSA-87, the same for (b) with Proposition 4", [joined], [234], "up")
holds("ML-DSA-65, the quadratic loss with one oracle passes 1 before the search, g = 1 and 2^10",
      all(reach(lambda q: K*g*QUORUM[65][0]*9*q*q*two(-385)) < reach(lambda q: s1(65, q, M, g)) for g in (1, G)))
# a forger with c, z and h = 0 fixed tries messages: one call for mu, those that absorb mu and w1Encode(w_1), one for SampleInBall
tries = {s: 1 + (64 + 128*rows)//136 + 1 + 1 for s, rows in [(65, 6), (87, 8)]}
show("calls for one try, ML-DSA-65 and 87", list(tries.values()), [9, 11], "nearest")
forger = lambda s, q: q/tries[s]/N[s]
show("ML-DSA-65, chance of this forger at 2^64 and 2^128 calls", [lg(forger(65, two(a))) for a in (64, 128)], [-164.5, -100.5], "tenth")
holds("it lies above the static and the adaptive sums of the first and the last row",
      all(forger(65, r[0]) > max(p1(65, *r), pa(65, *r)) for r in TABLE1[::2]))

print("The pages that say where the bounds end, against these values")
end = lambda small, search: ceil(reach(lambda q: small(q) + search(q)))
TRIES = (1, 25, 1024)
V = {f"c{s}g{g}": end(lambda q: c2(s, q, M, g), lambda q: cs2(s, q, g)) for s in CHAINED for g in TRIES}
V.update({f"q{s}g{g}": end(lambda q: t2(s, q, M, g), lambda q: s2(s, q, g)) for s in QUORUM for g in TRIES})
V.update(cap87=end(lambda q: t2(87, q, two(59)), lambda q: s2(87, q)), layer=ceil(passes[0]), layerQ=ceil(passes[1]),
         moves=ceil(passes[0]) - 33, search65=round(grover[0]), search44=round(grover[1]))
V.update({f"t{s}g{g}": end(lambda q: t1(s, q, M, g), lambda q: s1(s, q, M, g)) for s in QUORUM for g in (1, 1024)})
V.update({f"row{s}{i}": round(lg(s1(s, *r)), 1) for s in QUORUM for i, r in enumerate(TABLE1)})
V.update(p65g1=ceil(ends(65, 1, G)[0]), p65g1024=ceil(ends(65, G, G)[0]), p87=ceil(ends(87, G, G)[0]), p87cca=ceil(joined),
         per=round(lg(N[65]/K/QUORUM[65][0]), 1), per87=round(lg(N[87]/K/QUORUM[87][0]/128), 1), first=ceil(lg(s1(65, QH, M))),
         try64=round(lg(forger(65, QH)), 1), try128=round(lg(forger(65, two(128))), 1))
holds("ML-DSA-65, one value for both designs", all(V[f"c65g{g}"] == V[f"q65g{g}"] for g in TRIES))
holds("ML-DSA-44 and 65, the same values at n = 2^59",
      all(V[f"c{s}g1024"] == end(lambda q: c2(s, q, two(59)), lambda q: cs2(s, q)) for s in CHAINED)
      and V["q65g1024"] == end(lambda q: t2(65, q, two(59)), lambda q: s2(65, q)))
PAGES = {"machine/chained-65/README.md": ["trivial from <c65g25> queries at $`g = 25`$"],
         "machine/chained-65/THEOREMS.md": ["<c65g1> and <c44g1> queries at $`g = 1`$", "<c65g25> and <c44g25> at $`g = 25`$",
                                            "<c65g1024> and <c44g1024> at $`g = 2^{10}`$", "<search65> and <search44> calls",
                                            "\\hat{q} = <layer>", "<moves> moves", "q_H = <layerQ>"],
         "machine/chained-44/README.md": ["<c44g25> queries at $`g = 25`$", "end by <c44g25> queries",
                                          "<layer> classical queries", "<layerQ> quantum queries"],
         "machine/quorum-65/THEOREMS.md": ["trivial from <q65g1> queries at $`g = 1`$", "<q65g1024> at $`g = 2^{10}`$",
                                           "\\hat{q} = <per>/g"],
         "machine/quorum-65/README.md": ["trivial from <t65g1024> queries at $`g = 2^{10}`$"],
         "machine/quorum-87/README.md": ["trivial from <t87g1024> queries at $`g = 2^{10}`$", "earlier, at <per87>"],
         "machine/quorum-65/sponge/README.md": ["<p65g1> calls at $`\\bar{g} = 1`$", "<p65g1024> at $`\\bar{g} = 2^{10}`$"],
         "proofs/sponge.md": ["<row650>, <row651> and <row652>", "<row870>, <row871> and <row872>", "trivial from <p65g1024> calls",
                              "<p65g1> at $`\\bar{g} = 1`$", "trivial from <p87> calls", "Proposition 4 from <p87cca>",
                              "chance <try64> at", "calls and <try128> at"],
         "benchmarks/designs/moulin-quorum.md": ["trivial from <t65g1024> classical and <q65g1024> quantum queries"],
         "proofs/moulin-quorum.md": ["at ML-DSA-44 (<c65g1> and <c44g1> at $`g = 1`$)"],
         "ideas/methods/machine-code.md": ["<c44g1024> at ML-DSA-44", "<q65g1024> at ML-DSA-65 and <cap87> to <q87g1024> at ML-DSA-87"],
         "ideas/test-hidden/moulin-quorum.md": ["by <q65g1024> queries", "<c65g1024> queries (<c44g1024> at ML-DSA-44)",
                                                 "<first> for these counts", "trivial from <t65g1024> queries"],
         "ideas/across/other-sets.md": ["trivial from <c44g25> queries", "<t65g1024> queries at ML-DSA-65 and <t87g1024> at ML-DSA-87"],
         "designs.md": ["trivial from <c44g1024>, <q65g1024> and <cap87> queries"],
         "security/coverage.md": ["trivial from <c44g1024>, <q65g1024> and <cap87> queries"]}
PAGES = [(page, words) for page in PAGES for words in PAGES[page]]
plain = lambda s: s.replace("$`", "").replace("`$", "")
def says(page, words, shift=0):
    return plain(re.sub(r"<(\w+)>", lambda k: "2^{%g}" % (V[k[1]] + shift), words)) in plain((CALC.parent.parent/page).read_text())
for page, words in PAGES: holds(f"{page}, {words}", says(page, words))
holds("control, no page passes with the values moved by one bit", not any(says(*p, shift=d) for p in PAGES for d in (-1, 1)))

print("moulin-quorum-adaptive.md, section 3, rows of Table 2")
ROWS = [(two(a), two(b)) for a, b in [(64, 40), (64, 59), (128, 40), (128, 59)]]
fine = [K*(C*two(9)*n*y + (qh + two(34)*(n + 1))*two(-256)) for qh, n in ROWS]
show("term for IND-CCA by the finer count, 1.05 (k r x gamma + qhat 2^-256) at x = 2^9 n", [lg(x) for x in fine], [-181, -162, -127, -127], "up")
for s in QUORUM:
    loss = [lg(1 + x/a1(s, *r)) for x, r in zip(fine, ROWS)]
    holds(f"ML-DSA-{s}, bits that it loses, " + " ".join(f"{v:.1f}" for v in loss) + ", each under one", max(loss) < 1)
show("qhat in the first two rows", [lg(qh + two(34)*(n + 1)) for qh, n in ROWS[:2]], [74, 93], "nearest")
for s, page in [(65, [-140.7, -121.7, -86.7, -86.7]), (87, [-172.5, -153.5, -118.5, -118.5])]:
    show(f"ML-DSA-{s}, the search with the factor 1.05 g L", [lg(s1(s, *r, e=34)) for r in ROWS], page, "tenth")
    holds(f"ML-DSA-{s}, above the terms of Theorem 1 in each row", all(s1(s, *r, e=34) > a1(s, *r) for r in ROWS))
show("log qhat from which B passes 1, ML-DSA-65 and 87", [reach(lambda q: a1(s, q, M) + s1(s, q, M, e=34)) for s in QUORUM], [215, 247], "up")
show("the same for 4(c) at ML-DSA-65", [reach(lambda q: K*(G*(q*q*two(-384) + sigma(q, M)) + check(M, two(127)) + delta_a(y, q, M, C)))], [187], "up")
print("moulin-quorum-adaptive.md, after Table 3: log q_H at which the quantum guess reaches 1 on 1, 2, 4 committees of 25 and on one of 100")
LIST = [sets(25, 8), sets(25, 8)**2, sets(25, 8)**4, sets(100, 33)]
for s in QUORUM:
    show(f"ML-DSA-{s}, n = 2^40", [reach(lambda q: v*guess(s, q, M)) for v in LIST], [113, 103, 82, 79], "nearest")
    show(f"ML-DSA-{s}, n = 2^59, the first two", [reach(lambda q: v*guess(s, q, two(59))) for v in LIST[:2]], [111, 101], "nearest")
    holds(f"ML-DSA-{s}, n = 2^59, the last two pass 1 with no query", all(v*guess(s, 0, two(59)) >= 1 for v in LIST[2:]))
show("ML-DSA-65, n = 2^40, with the search", [reach(lambda q: v*(guess(65, q, M) + s2(65, q))) for v in LIST], [96, 86, 65, 62], "up")
print("moulin-quorum-adaptive.md, section 6: under 2^76 draws (machine/quorum-65/REDUCTIONS.md), with the factor 1.05^2 L_Q")
for s, d, page in [(65, 274, 195), (87, 340, 261)]:
    holds(f"ML-DSA-{s}, distance 2^-{d} a draw adds under g 2^-{page}", K*K*QUORUM[s][1]*two(76 - d) < two(-page))

print("moulin-signing.md")
per = lg(3*N[65])
show("three calls a try: the core is Q_h times", [-per], [-227], "nearest")
show("log Q_h at a core of 2^-128, and the core at Q_h = 2^180", [per - 128, 180 - per], [99, -47], "nearest")
show("Lemma 10 of the ladder's lemmas at 2^180, (Q_h + 2)^2 2^-384 + (Q_h + 3) 2^-400", [lg((two(180) + 2)**2*two(-384) + (two(180) + 3)*two(-400))], [-24], "nearest")
pick = lg(2**13*1536)
show("entries that Pick scores, for one attempt and for 2^60", [pick, pick + 60], [23.6, 83.6], "tenth")
show("plateau, 1.008 x^0.99798 at x = entries over the gates for MLWE", [log2(1.008) + 0.99798*(pick + 60 - mlwe[1])], [-120], "nearest")

print("control, a figure moved by one bit is refused:", "ok" if not met(lg(s1(65, QH, M)), -142, "up") else "WRONG")
print("figures not met:", len(bad))
sys.exit(1 if bad else 0)
