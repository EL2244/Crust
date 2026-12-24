#!/usr/bin/env python3
"""Figures for proofs/other-sets-yedoma.md, other-sets-yedoma-adaptive.md, yedoma-as-specified.md and yedoma-imports.md.

Run from code/calc: python3 terms/yedoma.py
Inputs are read from the outputs that each line names, or stated with their page. Levels are read, and no attack is priced here.
1. Typical matrices, rates and distances on ML-DSA-44 and 87.  2. The simulated attempt.  3. The work of honest parties and the plateau.  4. Imports.
"""
import re
from fractions import Fraction as F
from math import comb, e, log2
from pathlib import Path

CALC, q, bad = Path(__file__).resolve().parents[1], 8380417, []
read = lambda name, form: [float(x) for x in re.search(form, (CALC / (name + ".out")).read_text(), re.S).groups()]
lg = lambda x: log2(x.numerator) - log2(x.denominator)
near = lambda x, printed: abs(x - printed) < 0.75      # "about" and "near" on these pages, in bits


def check(text, holds):
    print(("ok   " if holds else "FAIL ") + text)
    bad.extend([] if holds else [text])


# k, l, tau, beta, bits of a nonce, cells (FIPS 204); log2 delta (Table 1 of other-sets-yedoma.md); cap on L (section 6 there)
SETS = {44: (4, 4, 39, 78, 18, 44, -71.59, 16384), 87: (8, 7, 60, 120, 20, 16, -70.56, 9362)}
a0, tries, miss = {}, {}, {}
for s, (k, l, tau, beta, bits, C, delta, L) in {**SETS, 65: (6, 5, 49, 196, 20, 16, 0, 0)}.items():
    a0[s] = F(2**bits - 2 * beta - 1, 2**bits)**(256 * l) * F(q - 1 - C * (2 * beta + 1), q)**(256 * k)
    miss[s], tries[s] = read("variants/sets_yedoma_rates", r"ML-DSA-%d, stages[^\n]*too many hints ([\d.]+)%%; attempts ([\d.]+)" % s)
check("control: both norm tests pass with 0.195355 on ML-DSA-65, as in exact_seeds_specified.out", round(float(a0[65]), 6) == read("variants/exact_seeds_specified", r"a0 = ([\d.]+)")[0])

print("1. other-sets-yedoma.md, Theorem 1 and Typical matrices and rates")
for s, share, rates, bounds in ((44, -24, (0.08, 0.039), (-70, -68)), (87, -48, (0.18, 0.066), (-70, -68))):
    k, l, tau, beta, bits, C, delta, L = SETS[s]
    w, kept = read("variants/sets_yedoma_distance", r"ok   %d: under 2\^-\d+, and under 2\^(-\d+).*?ok   %d: two fresh polynomials give under 2\^(-\d+)" % (s, s))
    x = log2(2**w + 2 * tries[s] * 2**64 * 2**kept) + 80
    check(f"ML-DSA-{s}: means 2^{w:.0f} and 2^{kept:.0f}, {tries[s]} attempts a signature; by Markov a share 2^{x:.2f} is not typical, under 2^{share}", x < share)
    chi, = read("security/ladder-t0-chi", r"ML-DSA-%d, all but 2\^-%d of keys: chi >= ([\d.]+)" % (s, {44: 128, 87: 256}[s]))
    rate = float(a0[s]) * chi; gap = (rate - rates[1]) / 3      # a third each for Lemma 6 on low bits and the two uses of Hoeffding's bound
    check(f"ML-DSA-{s}: both norm tests pass with {float(a0[s]):.6f}, a mean rate of {float(a0[s]) * (1 - miss[s] / 100):.2f}; with chi {chi} a rate of {rate:.5f}, over {rates[1]}", gap > 0)
    most = log2(((q - 1) // C + 1) / q) * 256 * k      # the largest mass of a value of w1
    power = [log2(2 * gap**2 * log2(e)) + n for n in (-most, 256)]
    check(f"ML-DSA-{s}: Hoeffding over w1 and over 2^256 digests fails with 2^-x, log2 x at least {power[0]:.0f} and {power[1]:.0f}; both under 2^-257", min(power) > log2(257))
    for p, bound in zip(rates, bounds):
        x = log2((float(a0[s]) * 2**delta + 2**-80) / p)
        check(f"ML-DSA-{s}: Lemma 11 at a rate of {p} gives 2^{x:.2f}, under 2^{bound}", x < bound)

print("2. other-sets-yedoma.md, Rungs and loss; other-sets-yedoma-adaptive.md, The work of the reduction")


def draws(a, L):      # the mean of exact_seeds_specified.py
    heads, tails = (1 - (1 - a)**L) / a, sum((1 - (1 - a)**i) / a for i in range(L)) / L
    return (heads + tails) / (a * heads + heads / L) + 2


def short(tau):      # SampleInBall: 8 bytes of signs, then 248 for tau places
    at = [F(1)] + [F(0)] * tau
    for _ in range(248):
        for i in range(tau - 1, -1, -1):
            move = at[i] * F(257 - tau + i, 256); at[i] -= move; at[i + 1] += move
    return lg(1 - at[tau])


check(f"control: ML-DSA-65 returns 2.8 and 12.2 draws and 2^{short(49):.1f}", [round(draws(0.195 * 0.9957, L), 1) for L in (1, 814)] == [2.8, 12.2] and round(short(49)) == -425)
for s, slots, means, ball in ((44, 47, (3, 11), -531), (87, 34, (3, 10), -331)):      # slots: residues in the first reply to Shift (Lemma 5)
    k, l, tau, beta, bits, C, delta, L = SETS[s]
    values, a = 256 * (k + l), float(a0[s]) * (1 - miss[s] / 100)
    cost = lambda L: lg((300 * L + 461) * values * F(2**24, 2**512) + 300 * F(L, 2**512))
    room = [lg(F(1, 2**298) - F(1, 2**299) - F(n, 509**slots)) for n in (1, 31)]
    mean = [draws(a, n) for n in (1, 814)]
    check(f"ML-DSA-{s}: draws of {values} values, {mean[0]:.1f} in the mean at L = 1 and {mean[1]:.1f} at L = 814", tuple(map(round, mean)) == means)
    check(f"ML-DSA-{s}: draws from 512 bits cost 2^{cost(2**160):.1f} at L = 2^160, in a room of 2^{room[0]:.2f}; control: 2^{cost(2**200):.1f} at L = 2^200 does not fit", cost(2**160) < room[0] < cost(2**200))
    check(f"ML-DSA-{s}: they cost 2^{cost(L):.2f} at L = {L}, under 2^-454; under adaptive corruption the room is 2^{room[1]:.2f}, over 2^-299.6", cost(L) < -454 and room[1] > -299.6)
    check(f"ML-DSA-{s}: 256 bytes do not suffice for a challenge with 2^{short(tau):.1f}", round(short(tau)) == ball)

print("3. The work of honest parties among 25 with 8 corrupt on nine slots, at 2^64 batches of 36")
AES, KECCAK, RATE = 7.0e9 / 1.5, 0.45e9, 136      # bytes a second of the counts (variants/_cores.py, streams_keccak_work.py); bytes of a permutation
calls = lambda aes, keccak, s: log2((keccak - aes) / (1 / KECCAK - 1 / AES) / RATE * 36 / tries[s] * 25) + 64
guess, sets = log2(sum(comb(25, j) for j in range(9))), log2(comb(25, 8))
print(f"     the guess costs {guess:.2f} bits and the sets of 8 cost {sets:.2f}")
aes, keccak = read("variants/streams_keccak_work", r"Yedoma, all 25 online: ([\d.]+), ([\d.]+)")
level, loss = read("margins/tables", r"\| gates \| ([\d.]+).*?\[Yedoma with eight corrupt\][^\n]*?ML-DSA-65, ([\d.]+)")
n = calls(aes, keccak, 65); work = n + log2(3) + 18; flat = work - level + loss
check(f"yedoma-as-specified.md: {aes} and {keccak} core-seconds give 2^{n:.1f} permutations, and three times this 2^{work:.1f} gates", round(n, 1) == 102.6 and round(work) == 122)
check(f"yedoma-as-specified.md: at the level {level} less {loss} the plateau is 2^{flat:.1f}, and 2^{flat + guess:.1f} under the guess", near(flat, -81) and near(flat + guess, -60))
aes, keccak = read("variants/sets_yedoma_costs", r"ML-DSA-44, profile two.*?\(25, 8, 9\) [^|]*\|[^|]*\|[^|]*\|[^|]*\| (\S+) \|\|[^\n]*? Keccak (\S+) s")
gates, depth = read("variants/sets_machinery_levels", r"ML-DSA-44: [\d.]+, [\d.]+, ([\d.]+), ([\d.]+)")
n = calls(aes, keccak, 44); work = n + 18
check(f"other-sets-yedoma-adaptive.md: {aes:.0f} and {keccak:.0f} core-seconds give 2^{n:.1f} permutations, or 2^{work:.1f} gates", round(n) == 102 and round(work) == 120)
for losses, printed in (((0.1, 1.1), (-27, -21)), ((6.5,), (-21, -15)), ((21.2,), (-6, 0))):      # losses from Table 2 there
    for loss in losses:
        x = work - gates + loss, work - depth + loss
        check(f"other-sets-yedoma-adaptive.md: at the levels {gates} and {depth} less {loss} the plateau is 2^{x[0]:.1f} and 2^{x[1]:.1f}", all(map(near, x, printed)))

print("4. yedoma-imports.md, at Q = 2^128, D = 2^64, 2^20 splits (section 3) and n = 2^100 (section 7 of seed-engine-quantum.md)")
theta = (2 * 2**96 + 2**50)**2; col = log2(4 * (2 * 2**96.5 + 2**50)**2 * (2**128 + 2**100)) - 512; th = log2(theta)
check(f"a derived key: 2^-127 and 2^{th - 255:.1f}, with the factor for sets 2^{sets - 127:.1f} and 2^{sets + th - 255:.1f}", (round(th - 255), round(sets - 127), round(sets + th - 255)) == (-61, -107, -41))
static, = read("security/second-committees-yedoma", r"control, depth 2\^64, printed (-[\d.]+)")
check(f"the quantum value reaches 2^{static} at 2^{static - th + 255:.1f} keys", near(static - th + 255, 6))
check(f"Proposition 8: Theta 2^-256 is 2^{th - 256:.1f}", round(th - 256) == -62)
first = read("security/second-committees-yedoma", r"2\^10 lists[^\n]*\n[^\n]*the guess (-[\d.]+), one carrier with a PRF (-[\d.]+)")
for j, printed in ((2, -54), (3, -23), (4, 0)):      # N_L = 2^10 + 1 at the power j, and the terms for keys once for each list
    x = [t + j * log2(1025) - 10 + (j - 1) * c + log2(j) for t, c in zip(first, (guess, sets))]
    check(f"Theorem 5 (b), from 2^{first[0]} and 2^{first[1]}: 2^{x[0]:.1f} and 2^{x[1]:.1f} on {j} lists", min(x) > 0 if j == 4 else max(x) < printed and near(max(x), printed))
rest = lg(F(3 * 2**20 * theta + 2**20 * (theta + 2**128), 2**448))
check(f"the part of P2 on H': Col is 2^{col:.1f} and the terms for splits 2^{rest:.1f}, under 2^-186 in all", log2(1 + 2**(rest - col)) + col < -186)
raise SystemExit(1 if bad else 0)
