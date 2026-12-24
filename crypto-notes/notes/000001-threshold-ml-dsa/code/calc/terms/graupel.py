#!/usr/bin/env python3
"""Terms of four proofs on Graupel that follow from printed constants: resets-graupel.md, graupel-dealer.md, graupel-erasure.md
and graupel-keygen.md in proofs/.

Run: python3 graupel.py   (needs mpmath; under a second)
Constants are those of the theorems named at each part, or are read from stored outputs and benchmarks/rows/graupel.jsonl.
A figure "given as" a value must round to it, and a figure "under" or "over" a value must keep that side. Each control changes one thing and must miss.
"""
import json
import re
import sys
from fractions import Fraction
from math import comb
from pathlib import Path

from mpmath import exp, log, mp, mpf, sqrt

mp.prec = 400
CALC = Path(__file__).resolve().parent.parent
p = lambda e: mpf(2) ** mpf(str(e))
lg = lambda x: float(log(x, 2))
read = lambda name, form: [mpf(x) for x in re.search(form, (CALC / name).read_text()).groups()]
failed = []


def check(name, x, how, want, digits=1, control=False):
    good = {"given as": abs(x - want) <= 0.5 * 10 ** -digits, "under": x < want, "over": x > want}[how]
    failed.extend([name] if good == control else [])
    verdict = ("control misses" if not good else "CONTROL FAILED") if control else ("ok" if good else "FAILED")
    print("%s: %.*f, %s %s: %s" % (name, digits + 2, x, how, want, verdict))


# Theorem 1 of graupel.md and Theorem 1 of graupel-keygen.md
PM, q, Q_CT, EPS_E = 16476570255361, 8380417, p(38), p(-130.9)
F1, F3 = exp(p(-5.42)), p(0.115)
F_ENG, F_SP, F_SH = exp(p(-75.78)), exp(p(-17.9)), exp(640 * p(-12.44) + p(-74))
sign = lambda z, y: (F1 * (z + F3 * y ** (mpf(449) / 450))) ** (mpf(4095) / 4096)
there = lambda w: F_SP * (F_SH * w) ** (mpf(639) / 640)
chan = lambda qh: Q_CT * p(-174.8) + qh * qh * p(-513) + qh * p(-512) + p(-146)
chk = lambda qh: p(-130.16) + qh * p(-525)

print("== resets-graupel.md, Theorem 2: log2 of the bound in form A at 17 of 25, all advantages zero, few queries")
win = EPS_E + p(-250.9) + p(-183) + sign(p(-256.9) + p(-136.7), p(-199))
resets = lambda n_g, kg: lg(chan(1) + n_g * kg * (p(-293) + p(-130.7) + F_ENG * (p(-300) + chk(1) + there(win + p(-135.4)))))
check("Q_kg = 1", resets(17, 1), "given as", -124.7)
check("Q_kg = Q_ct = 2^38", resets(17, Q_CT), "given as", -86.7)
check("control, the factor 25 of form B, Q_kg = 1", resets(25, 1), "given as", -124.7, control=True)

print("== resets-graupel.md, Theorem 3: log2 of ln F_1 at Q_rs values of rid")
shift = read("graupel/keygen.out", r"resharings cost 2\^(-[\d.]+) at order 8192")[0] - 22
blind = read("graupel/dealer_samplers.out", r"factor of one blind: 2\^-[\d.]+ < 2\^(-[\d.]+)")[0]
check("the shift of the blinds for one rid, at order 8,192", float(shift), "given as", -68.87, 2)
check("the chains of 40 blinds for one rid", lg(40 * 2 ** blind), "under", -92.8, 2)
# Two legs at order 8,192 join at order 4,096 with the weight (4096 - 1/2)/4095, and the chains stand in front of the power 4095/4096.
ln_f1 = lambda rs: p(-5.429) + p(-122) + mpf(8191) / 8190 * p(rs) * 2 ** shift + mpf(4096) / 4095 * p(rs - 92.8)
check("Q_rs = 2^56", lg(ln_f1(56)), "under", -5.42, 2)
check("control, Q_rs = 2^57", lg(ln_f1(57)), "under", -5.42, 2, True)
check("Q_rs = 2^64", lg(ln_f1(64)), "under", -4.12, 2)
check("bits that ln F_1 = 2^-4.12 costs over 2^-5.42", float((p(-4.12) - p(-5.42)) / log(2)), "given as", 0.05, 2)

print("== graupel-dealer.md, the centre of Gamma: gamma_0 of specs/graupel.md")
gamma0 = Fraction(17365 * 223 * 31483 * 123 * 769 ** 8, 20480 * (17365 * 223 + 31483 * 123) * (197256 * q) ** 2)
check("the part that the floor drops from 2^64 gamma_0", float(gamma0 * 2 ** 64 % 1), "under", 0.33, 2)
check("log2 of the sum of the errors of the centres, with 0.33", lg(mpf("0.33") * p(-64) * 5280 ** 2 + 128 * p(-56)), "under", -40.8)
check("control, with 1 for 0.33", lg(p(-64) * 5280 ** 2 + 128 * p(-56)), "under", -40.8, control=True)

print("== graupel-erasure.md, section 2: log2 of the terms; N of graupel-quantum.md at n = 2^90 classical calls")
N = lambda DQ, e: (2 * sqrt(DQ) + p(45)) ** 2 * e
sets = max(comb(n, min(n - t, t - 1)) for n in range(2, 129) for t in range(2, n + 1))
print("the largest number of sets over all shapes up to 128 parties: 2^%.2f, that of 65 of 128: %s" % (lg(sets), sets == comb(128, 63)))
added = lambda T, qh: T * (sets * p(-277.8) + qh * (sets * p(-320) + p(-505)) + p(-22000))
check("the terms of Theorem F at T = 128 and the largest sets, 2^128 classical queries", lg(added(128, p(128))), "under", -60.8)
check("control, against the figure for 65 of 128", lg(added(128, p(128))), "under", -61.8, control=True)
check("log2 DQ from which 128 N(sets 2^-320) passes 1", lg(((1 / (128 * sets * p(-320))) ** 0.5 - p(45)) ** 2 / 4), "given as", 186.9)
check("a checksum of 32 bytes, N_f = 2^40, 2^128 classical queries", lg(p(40) * p(128) * p(-256)), "given as", -88)
check("the same, 2^128 quantum queries in 2^64 layers", lg(N(p(192), p(40 - 256))), "given as", -22)

print("== graupel-keygen.md, after Theorem 1: log2 of the work of the reductions")
rows, masks = 54 * 61440, int(read("graupel/keygen.out", r"projection masks (\d+)")[0])
check("operations of the sampler of Lemma 5", lg(mpf(rows) * masks ** 2), "under", 52)
check("products of bits, on numbers of 1,024 bits", lg(mpf(rows) * masks ** 2 * 1024 ** 2), "under", 72)
check("bytes of a matrix of %d rows" % masks, lg(mpf(masks) ** 2 * 128), "under", 37)
measured = map(json.loads, (CALC.parents[1] / "benchmarks/rows/graupel.jsonl").read_text().splitlines())
seconds = max(r["high"] for r in measured if r["what"] == "cpu-party-keygen") / 1000
check("core-seconds of the busiest party in a measured key generation (not a logarithm)", seconds, "under", 88)
check("cycles of one run, 88 s at 3.9 GHz", lg(88 * mpf("3.9e9")), "under", 39)
check("cycles of 2^64 runs", lg(p(64) * 88 * mpf("3.9e9")), "under", 103)

print("== graupel-keygen.md, Lemma 5: finite draws of the reduction B of Lemma 7")
own = 2 * sum(map(int, re.findall(r": (\d+) values, deviation", (CALC / "graupel/keygen.out").read_text())))
print("its own draws, a hard part and a rest for each value: 2^%.2f; moulin-unaided-engine.md gives 2^25 for a target run and 2^25.9 for trapdoors" % lg(mpf(own)))
check("log2 of all draws", lg(own + p(25) + p(25.9)), "under", 27)
check("log2 of the move of Game 8, 2^27 draws at 2^-400", lg(p(27 - 400)), "under", -370)
check("log2 of the room of eps_Gamma = 2^-135.4 above 2^-135.43", lg(p(-135.4) - 2 ** read("graupel/keygen.out", r"eps_Gamma <= 2\^(-[\d.]+)")[0]), "over", -370)

print("== graupel-keygen.md, Theorem 2: log2 of the bound, all advantages zero, one key generation")
eps_rs = lambda qh, one=p(-237.7), halves=p(-482000): qh * one + qh * p(-512) + halves
rest = lambda qh: chan(qh) + p(-294) + p(-130.7) + F_ENG * (p(-300) + chk(qh))
check("few queries", lg(rest(1) + F_ENG * eps_rs(1)), "under", -129.3)
check("eps_rs over all other terms at Q_h = 2^109", lg(eps_rs(p(109)) / rest(p(109))), "over", 0)
check("control, at Q_h = 2^108", lg(eps_rs(p(108)) / rest(p(108))), "over", 0, control=True)
for e, want in ((128, -109.7), (180, -57.7), (237.7, 0)):
    check("eps_rs at Q_h = 2^%s" % e, lg(eps_rs(p(e))), "given as", want)
sharp = p(-8) ** 40 + 127 * p(-320)
check("one query with 2^-8 for each of 40 vectors, and 127 further shares", lg(sharp), "given as", -313)
check("eps_rs in this form at Q_h = 2^180", lg(eps_rs(p(180), sharp, p(-22000))), "given as", -133)

print("== graupel-keygen.md, liveness")
r = mpf(PM) / p(44)
check("log2 of the chance that fewer than two of six candidates lie in range", lg((1 - r) ** 6 + 6 * r * (1 - r) ** 5), "given as", -17.4)
check("the same, against the chance that the page gives for K1 to K4", lg((1 - r) ** 6 + 6 * r * (1 - r) ** 5), "over", -19.6)

print("all figures hold" if not failed else "a check failed")
sys.exit(1 if failed else 0)
