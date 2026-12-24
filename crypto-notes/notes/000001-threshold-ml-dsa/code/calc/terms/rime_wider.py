"""Small figures of the proofs on Rime on a ramp: dealt keys, group estimates, the own test, quantum queries and stores.

Run: python3 rime_wider.py   (a few seconds)

Each input is named with its source, and the first part tests that the source prints it. Variances count squared steps of 2^-10.
A line starts with ok if the figure of the page is met. No attack on a standard assumption is priced.
"""
import random
import sys
from fractions import Fraction as Fr
from math import ceil, comb, log2
from pathlib import Path

from mpmath import binomial, erfc, exp, fsum, mp, mpf, pi, sqrt

mp.dps = 40
NOTE = Path(__file__).resolve().parents[3]
Q, N1, N2, TAU, GAMMA2, OMEGA = 8380417, 1280, 1536, 49, (8380417 - 1) // 32, 55  # ML-DSA-65, FIPS 204, Table 1
bad = 0


def check(text, holds):
    global bad
    bad += not holds
    print(("ok   " if holds else "FAIL ") + text)


def printed(path, *strings):
    text = (NOTE / path).read_text()
    check(f"{path} prints " + " | ".join(strings), all(s in text for s in strings))


print("1. Inputs")
printed("specs/rime-wider.md", "359,523; 14,279", "29,849; 1,186", "| 17 of 25 | all | 2,520 | 33,200,000 | 427/10000 | 11 | 24,253 | 50 |", "$`7.04^2`$ and $`1.403^2`$")
printed("specs/pingo.md", "376,105; 15,785", "31,224; 1,311")
printed("proofs/rime-wider-own-test.md", "12,992,277; 516,007", "6,610,000; 262,526", "218,786,090; 8,689,399", "8,738,330; 347,056", "28,620,558; 1,136,706")
printed("proofs/rime-wider.md", "2,701 trials for each attempt")
printed("proofs/rime-wider-adaptive.md", "2.7 \\cdot 10^{11}", "146 s", "2^{41}")
printed("code/calc/security/rime-wider-quantum.out", "ramp 8098", "D = 2^64: L = 13")
printed("code/calc/security/rime-wider-quantum.py", "kap, b = 80, 384", "S = 2 + ld + 128 - 225.35")

print("2. rime-wider-dealt.md")
held = comb(24, 8)  # the most pieces that a party holds on a row of the specification
sums = 2 * 2816 * sum(j * comb(24, j) for j in range(9))
load = log2(4 * (sums + 2.7e11) + 146 * 4e9)
check(f"Theorem 1, a Load on all signer sets: {sums:.1e} additions, 2.7e+11 products and 146 s, at 4 cycles a step and 4 GHz 2^{load:.1f} cycles; page: about 2^41", 40.5 <= load <= 41)
trials = log2(2701 * 50) + 64
steps = 2816 + 12 * 1024 + 36 * 256  # draws; 6 forward and 6 inverse NTTs of 1,024 products; 30 products of A z and 6 of c t
check(f"Theorem 1, trials of 2^64 sessions at K = 50: 2^{trials:.1f}; page: 2^81", round(trials) == 81)
check(f"Theorem 1, 2^53 Loads are 2^{53 + 41 - trials:.1f} cycles a trial, and a trial has {steps:,} = 2^{log2(steps):.1f} draws and products; page: the Loads take less", 53 + 41 < trials + log2(steps))
check(f"Theorem 2, 9 Q_a / (n_fld + 10) = 2^{log2(9 * 50 / (held + 10)) + 64:.1f}; page: 2^53.3", round(log2(9 * 50 / (held + 10)) + 64, 1) == 53.3)
check(f"Theorem 2, 2 (n_fld + 10) 2^-256 = 2^{log2(2 * (held + 10)) - 256:.1f} for each Load; page: at most 2^-235", 2 * (held + 10) <= 2**21)
check(f"Corollary 5, 3^17 and 3^25 in bits: {17 * log2(3):.1f}, {25 * log2(3):.1f}; page: 26.9, 39.6", [round(h * log2(3), 1) for h in (17, 25)] == [26.9, 39.6])

print("3. rime-wider-groups.md")
check(f"the factor 1 + 2^-14 in bits: {log2(1 + 2**-14):.1e}; page: under 1e-4", log2(1 + 2**-14) < 1e-4)

print("4. rime-wider-own-test.md, section 5: Lemma 3 of rime-wider.md at the variances of Table 1")
RHO2 = (Fr("7.04")**2 * 2**20, Fr("1.403")**2 * 2**20)


def hidden(T, N, f, size, piece, noise):
    g = N - T + 1
    return [1 / (rho * (Fr(1, comb(N - f, g) * v) + (Fr(comb(g, size)**2, comb(N - f, size) * s) if size else 0))) for rho, v, s in zip(RHO2, piece, noise)]


for T, N, f, size, piece, noise, page in ((3, 5, 1, 0, (12992277, 516007), (1, 1), 0.25), (5, 7, 2, 2, (6610000, 262526), (218786090, 8689399), 0.43),
                                          (7, 10, 3, 3, (8738330, 347056), (28620558, 1136706), 0.54)):
    at, more = hidden(T, N, f, size, piece, noise), hidden(T, N, f + 1, size, piece, noise)
    check(f"{T} of {N}: rho^2 at f = {f} is {float(at[0]):.3f}, {float(at[1]):.3f}, and at f = {f + 1} {float(more[0]):.3f}, {float(more[1]):.3f}; page: {page}",
          min(at) >= 1 and all(round(float(x), 2) == page for x in more) and 2 * f < T <= 2 * (f + 1))

print("5. rime-wider-quantum.md")
wire = lambda holders: 32 * (holders - 1) + 64 * holders  # steps 7 and 9 of key generation: a seal to each other holder, a digest from each holder
gb = [wire(10) * comb(25, 10) / 1e9, wire(9) * comb(25, 9) / 1e9, wire(9) * 30000 / 1e6]
check(f"opened points, a seed of a mask: {wire(10)} bytes, {gb[0]:.1f} GB in all; pieces {wire(9)} bytes, {gb[1]:.1f} GB or {gb[2]:.0f} MB; page: 928, 3.0, 1.7, 25",
      wire(10) == 928 and [round(gb[0], 1), round(gb[1], 1), round(gb[2])] == [3.0, 1.7, 25])
mask = 2816 * 5 * 2 + 1536 * 10  # row 10 of Table A
check(f"opened points, masks of a party: {comb(24, 9):,} of {mask:,} bytes, {comb(24, 9) * mask / 1e9:.0f} GB; page: 1.3 million, 43,520, 57", mask == 43520 and round(comb(24, 9) * mask / 1e9) == 57)
slot = 1 + 384 + 8 * 8098 + 512  # flag, fingerprint, input, value
check(f"section 5, a slot has {slot:,} qubits, and 80 slots 2^{log2(80 * slot):.2f}; page: 65,681, from 2^22.3 s to 2^23.4 s", slot == 65681 and 22.3 <= log2(80 * slot) <= 22.4)
square, search = -26 * log2(3), 2 + 64 + 128 - 225.35
check(f"Theorem 3, the square of 3^-13 is 2^{square:.1f}, {search - square:.1f} bits under the search at 2^{search:.2f}; page: 2^-41, ten bits", round(square) == -41 and round(search - square) == 10)

print("6. rime-wider-stores.md, section 3: all sets at once")
both = lambda a, var: erfc(a / sqrt(2 * mpf(var)))  # twice the upper tail of a normal; it bounds the chance of a size above a
over = lambda n, p, k: fsum(binomial(n, i) * p**i * (1 - p)**(n - i) for i in range(k + 1, n + 1))
sample = lambda P: (exp(mpf(2)**-59) * P)**(1 - mpf(2)**-14)  # the step to draws by Sample, section 1
for name, N, k, j, v, page in (("ramp", 19, 12, 1, 14279, 2.8e-4), ("ramp", 25, 15, 10, 1186, 4.1e-5), ("Pingo", 19, 12, 1, 15785, 5.0e-3), ("Pingo", 25, 15, 10, 1311, 1.2e-3)):
    a0 = ceil(1.6 * sqrt(j * v))
    few, far = over(N2, both(a0, j * v), N2 - N1), N2 * both(1023 - a0, j * v)
    union = sample(comb(N, k) * (few + far))
    check(f"{name}, {k} of {N}: a_0 = {a0}; too few small {float(few):.2e}; one large {float(far):.2e}; union over {comb(N, k):,} sets {float(union):.2e}; page: under 2e-12 and {page:.1e}",
          sample(few) < 2e-12 and union < page)
mass = lambda a, b: fsum(exp(-mpf(x)**2 / (2 * 14279)) for x in range(a, b))
p = (mass(512, 2000) + mass(513, 2000)) / mass(-2000, 2000)
one = 1 - (1 - p)**256
two = comb(19, 12) * over(6, one, 1)
check(f"ramp, 12 of 19: sets with two nonzero polynomials in e_2, in the mean {float(two):.1f}; page: about 16", round(two) == 16)
dep = [comb(19, 12) / Q, comb(25, 15) / Q]
check(f"sets with dependent columns at the chance 1/q: {dep[0]:.3f}, {dep[1]:.2f}; page: 0.006, 0.4", [round(dep[0], 3), round(dep[1], 1)] == [0.006, 0.4])

print("7. rime-wider-stores.md, after Lemma 4: hints")
mean = N2 * sqrt(TAU * (mpf(8192)**2 - 1) / 12) * sqrt(2 / pi) / (2 * GAMMA2)
check(f"mean count for normal coefficients of c t_0: {float(mean):.1f}; page: about 39", round(mean) == 39)
# 40 keys and 50 challenges each, in integers. s_2 is a centred binomial with the variance of the key at 17 of 25. Given the chances of
# the places, a binomial with their mean bounds the tail of the count (Hoeffding, 1956).
mp.dps = 20
rng, half, means, tails = random.Random(1), round(2 * comb(25, 9) * 1186 / 2**20), [], []
for _ in range(40):
    key = [[rng.getrandbits(13) - 4095 - rng.getrandbits(half).bit_count() + rng.getrandbits(half).bit_count() for _ in range(256)] for _ in range(6)]
    for _ in range(50):
        places = sorted(range(256), key=lambda _: rng.getrandbits(64))[:TAU]
        signs, total = [rng.getrandbits(1) for _ in places], 0
        for t in key:
            ring = [-x for x in t] + t + [-x for x in t]
            total += sum(map(abs, map(sum, zip(*(ring[256 * (1 + s) - i:256 * (2 + s) - i] for i, s in zip(places, signs))))))
        r = mpf(total) / (2 * GAMMA2 * N2)
        term, below = (1 - r)**N2, 0
        for i in range(OMEGA + 1):
            below, term = below + term, term * (N2 - i) / (i + 1) * r / (1 - r)
        means.append(r * N2)
        tails.append(1 - below)
m, t = fsum(means) / len(means), fsum(tails) / len(tails)
check(f"2,000 drawn pairs of key and challenge: mean count {float(m):.1f}, share of nonces above 55 at most {float(100 * t):.1f}%; page: about 39, under 1%", round(m) == 39 and t < 0.01)
sys.exit(bad > 0)
