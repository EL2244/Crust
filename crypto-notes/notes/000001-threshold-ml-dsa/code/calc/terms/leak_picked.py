"""Figures for proofs/lower-bounds/leak-picked.md, proofs/ladder-lemmas.md, proofs/levels.md and proofs/resets-lift-glaze.md.

Run: python3 leak_picked.py
Each line names a page and a result, prints the computed figures and checks them against the figures on the page.
Levels are read from margins/tables.out and the count of attempts from rime/bytes.out. All other inputs are stated with their source.
"""
import re
import sys
from pathlib import Path

from mpmath import binomial, ceil, exp, findroot, log, mp, mpf, nint, pi, sqrt

mp.prec = 200
CALC = Path(__file__).resolve().parent.parent
lg = lambda x: log(x, 2)
two = lambda e: mpf(2)**e
show = lambda x, n=2: f"{float(nint(x * 10**n)) / 10**n:.{n}f}"
near = lambda x, printed: nint(10 * x) == nint(10 * mpf(printed))  # the page rounds to the nearest tenth
up = lambda x, printed: ceil(10 * x) == nint(10 * mpf(printed))  # the page rounds up to a tenth
missed = []


def check(label, figures, holds):
    print(f"   {label}: {figures}: {'ok' if holds else 'MISSED'}")
    if not holds:
        missed.append(label)


print("1. leak-picked.md, limits: counts of Theorem 2 at L = 5 and chance 1/2")
Q, TAU, G1, B = 8380417, 49, two(19), mpf("1.0113")  # FIPS 204; b of Lemma 1 (a)
delta = lambda k, p: sqrt(TAU * p / (B * k)) / 3 - mpf("0.0075")


def count(k, var, p=mpf(1)):
    """Attempts at which the first term is 1/2 - 2^-31. The second term must lie under 2^-31 there."""
    n = 1024 * 5 * var / (mpf("0.99")**2 * p**2 * delta(k, p)**2 * (mpf(1) / 2 - two(-31)))
    assert 128 * exp(-n * p**2 * delta(k, p)**2 / (2 * 10**4 * TAU**2)) < two(-31)
    return n


def last(var, p=mpf(1)):
    k = 1
    while count(k + 1, var, p) < two(60):
        k += 1
    return k


half, widest = mpf(1) / 2, (mpf(Q) / 2)**2
check("control, Table 1 prints 2^53.0 at k = 16", f"2^{show(lg(count(16, G1**2)))}", up(lg(count(16, G1**2)), "53.0"))
check("last k under 2^60 at sigma = gamma_1, p = 1 (up to 1,600)", last(G1**2), 1600 <= last(G1**2) < 1700)
check("bits from sigma = gamma_1 to q/2 (at most six)", show(lg(widest / G1**2), 3), lg(widest / G1**2) <= 6)
check("last k under 2^60 at sigma = q/2, p = 1 (32)", f"{last(widest)}, 2^{show(lg(count(32, widest)))} at 32, 2^{show(lg(count(33, widest)))} at 33", last(widest) == 32)
power = [lg(count(k, G1**2, half) / count(k, G1**2)) for k in (2, 16, 256)]
check("bits that p = 1/2 adds at k = 2, 16, 256 (about 3)", ", ".join(show(x) for x in power), all(3 <= x < 3.1 for x in power))
check("last k under 2^60 at sigma = gamma_1, p = 1/2 (near 230)", last(G1**2, half), abs(last(G1**2, half) - 230) <= 5)
check("last k under 2^60 at sigma^2 = gamma_1^2/2, p = 1/2 (near 440)", last(G1**2 / 2, half), abs(last(G1**2 / 2, half) - 440) <= 5)
check("credit, 3.5 million signatures (2^21.7)", f"2^{show(lg(3500000))}", near(lg(3500000), "21.7"))

print("2. ladder-lemmas.md, Lemma 9: 1,024 hints, B = 80,000, deviations 20 and 2,048")
hints, bound = 1024, 80000
left = 1 / sqrt(mpf(1) / 20**2 + mpf(bound) / 2048**2)
x = (1 - mpf(49 * hints) / bound) / 49  # the least point of the tail
tail = 128 * exp(-x * bound) / (1 - 49 * x)**hints + hints * two(-256)
slack = lambda a: 2 * exp(-2 * pi**2 * a**2 / 81) + 4 * exp(-2 * pi**2 * a**2 / 81)**4  # e of Lemma 8
distance = lambda a: tail + two(-239) + (640 + 768) * slack(a)  # the terms of HintDirect
factor = lambda a: exp(two(-240) + (1280 + 1536) * slack(a))
width = findroot(lambda a: lg(distance(a)) + 128, 20)
check("deviation left (6.8)", show(left, 3), near(left, "6.8") and left > mpf("6.8"))
check("chance that the challenges exceed B (under 2^-181)", f"2^{show(lg(tail))}", tail < two(-181))
check("factor at width 6.8 (under 1.08)", show(factor(mpf("6.8")), 3), factor(mpf("6.8")) < mpf("1.08"))
check("term on the advantage at width 6.8 (0.036)", show(distance(mpf("6.8")), 4), show(distance(mpf("6.8")), 3) == "0.036")
check("width at which this term is 2^-128 (near 20)", show(width), 19.5 < width <= 20)

print("3. ladder-lemmas.md, Lemma 10: the finer classical step, Q sqrt(N/2) / M with Q = Q_h + 2")
challenges = lambda tau: binomial(256, tau) * two(tau)
step = lambda tau, bits: lg(sqrt(challenges(tau) / 2) / two(bits))
n65, first = lg(challenges(49)), step(49, 384)
check("challenges of ML-DSA-65 (2^225.35)", f"2^{show(n65, 5)}", show(n65) == "225.35")
check("first term for each call, ML-DSA-65 (2^-271.8)", f"2^{show(first)}", up(first, "-271.8"))
at = [lg(two(e) + 2) + first for e in (128, 180, 192)]
check("at 2^128, 2^180, 2^192 queries (2^-143.8, 2^-91.8, 2^-79.8)", ", ".join(f"2^{show(v)}" for v in at), all(up(v, p) for v, p in zip(at, ("-143.8", "-91.8", "-79.8"))))
check("bits under the search among challenges, Q / N (46)", show(-n65 - first), 46 <= -n65 - first < 47)
check("first term for each call, ML-DSA-87, weight 60 and 64 bytes (2^-383.9)", f"2^{show(step(60, 512))}", up(step(60, 512), "-383.9"))
check("the second term there, 2^-331 for each call, leads", f"by {show(-331 - step(60, 512))} bits", step(60, 512) < -331)

print("4. levels.md")
margins = (CALC / "margins/tables.out").read_text()
level, strong = map(mpf, re.search(r"^\| q64 \| (\S+) \| (\S+) \|", margins, re.M).groups())
reserve = mpf(re.search(r"^\| collisions on 384 bits \|.* (\S+) \|$", margins, re.M)[1].replace("\u2212", "-"))
check("collision on 48 bytes at depth 2^64, level plus reserve (184.5, under 189.1)", f"{show(level + reserve, 1)}, {show(strong, 1)}", near(level + reserve, "184.5") and near(strong, "189.1") and level + reserve < strong)
attempts = max(int(k) for k in re.findall(r"^\d of \d \| (\d+) \|", (CALC / "rime/bytes.out").read_text().split("flags")[0], re.M))
meet = lg((8 * attempts * two(64))**2 * two(-385))
check("(8 Q_a)^2 2^-385 at 2^64 sessions of Rime's largest count of attempts (244; under 2^-235)", f"{attempts}, 2^{show(meet)}", attempts == 244 and meet < -235)
for label, k, printed in (("a set of three", 3, ("17.3", "27.3")), ("N = 7, f = 2", 5, ("26.2", "42.9")), ("N = 13, f = 4", 9, ("40.8", "71.2"))):
    bits = [lg(binomial(n, k)) for n in (100, 1000)]
    check(f"adaptive corruption, {label}, among 100 and 1,000 machines ({printed[0]}, {printed[1]})", ", ".join(show(v) for v in bits), all(near(v, p) for v, p in zip(bits, printed)))

print("5. resets-lift-glaze.md: the search among challenges, D Q 2^-225 (quantum-lift.md, section 7), at D = 2^64")
base = 225 - 64
sets = lambda n, f: sum(binomial(n, c) for c in range(f + 1))
check("void point at R = 1 and R = 25 (2^161, 2^156.4)", f"2^{base}, 2^{show(base - lg(25))}", base == 161 and near(base - lg(25), "156.4"))
hits = [base - lg(25 * sets(e, 8)) for e in (8, 16, 24)]
check("Theorem 5, 17 of 25, f = 8, R = 25, e_K = 8, 16, 24 (2^148.4, 2^141.1, 2^136.1)", ", ".join(f"2^{show(v)}" for v in hits), all(near(v, p) for v, p in zip(hits, ("148.4", "141.1", "136.1"))))
guess = [lg(sum(binomial(25, c) * min(r, 25 - c) for c in range(9))) for r in (1, 25)]  # as in security/resets-lift-glaze-pingo-falls.py
check("Theorem 3 at Q = 2^128, R = 1 and 25 (2^-12.2, 2^-8.1)", ", ".join(f"2^{show(128 - base + g)}" for g in guess), near(128 - base + guess[0], "-12.2") and near(128 - base + guess[1], "-8.1"))
check("Theorem 3, void points (2^140.2, 2^136.1)", ", ".join(f"2^{show(base - g)}" for g in guess), near(base - guess[0], "140.2") and near(base - guess[1], "136.1"))
check("bits sooner at 4 D Q / N (1.7)", show(225 - n65 + 2, 3), near(225 - n65 + 2, "1.7"))
falls = [base - lg(binomial(n, t - 1)) for t, n in ((7, 10), (14, 20))]
check("Theorem 10 at f = T - 1, 7 of 10 and 14 of 20 (2^153.3, 2^144.8)", ", ".join(f"2^{show(v)}" for v in falls), near(falls[0], "153.3") and near(falls[1], "144.8"))

print("all figures are met" if not missed else f"{len(missed)} figures are MISSED")
sys.exit(1 if missed else 0)
