#!/usr/bin/env python3
"""Numbers of proofs/adaptive-moulin-unaided.md.

Use: python3 adaptive-moulin-unaided-terms.py   (expected output: adaptive-moulin-unaided-terms.out)
All sizes are log2. Inputs come from proofs/moulin-unaided.md and proofs/moulin-unaided-engine.md (Lemmas 6, 8, 12, 14).
"""
from math import ceil, comb, log, log2, pi, sqrt


def add(*xs):
    m = max(xs)
    return m + log2(sum(2 ** (x - m) for x in xs))


def sm(s):
    return 1 - 2 * pi * pi * s * s / log(2)


ok = True


def check(name, value, bound):
    global ok
    good = value < bound
    ok &= good
    print(f"{name}: {value:.3f} < {bound}: {'pass' if good else 'FAIL'}")


def control(name, value, bound):
    global ok
    ok &= value >= bound
    print(f"control, {name}: {value:.3f} < {bound}: {'fails as due' if value >= bound else 'DID NOT FAIL'}")


small, draws, sums = 154112, 191935688, 185718704
tables = add(log2(small) - 100.48, log2(draws) - 104.04)
chains = log2(sums) - 104.62
check("static exponent of the samplers, again", add(tables, chains), -75.791)
control("chains counted twice", add(tables, chains + 1), -75.791)
check("tables", tables, -76.51)
check("chains", chains, -77.15)
back = [21.7 + sm(2.5)]
for s0, n in [(4.329, 176 * 16384), (3.953, 4 * 16384), (4.062, 45056), (4.076, 43520)]:
    soft = sqrt(s0 * s0 - 3.2**2)
    back += [log2(n) + sm(3.2 * soft / s0), log2(n) + sm(s0), log2(n) + sm(soft)]
check("hints, backward", add(*back), -83.5)
check("exponent a run", add(-76.51, -77.15 + 1, -83.5 + 1), -75.3)
control("exponent a run with three passes over chains", add(-76.51, -77.15 + log2(3), -83.5 + 1), -75.3)
check("a small value beyond 100, 128 runs", log2(128 * small * 2) - 100**2 / (2 * 4.2**2) / log(2), -383)
check("noise of the extraction", log2(4051 * 2**26.48 + 128 * 100), 39)
control("noise of the extraction, cap doubled", log2(8101 * 2**26.48 + 128 * 100), 39)
check("value of the extraction", 40 + log2(2**25.34 + 128 * 100 + 0.5), 66.99)
check("ends a run", add(-130.74, -161.8 + 1, -265, -300, 182 - 512, -329, -383), -130.6)
check("finite draws a run", add(27.6 - 400, 37 + 48 - 400), -300)
check("search for keys, over Q_h", add(-256, 1 - 256, 66 - 512, -512), -254)

P = 16476570255361
run, att, qc = 64, 60, 2**22 + 1
p3 = -3 * log2(P)
print("factor on RLWE: static %.1f, adaptive %.1f" % (log2(5) + run, log2(6) + run))
print("factor on MLWE_38 and MLWE_6: static %.1f, adaptive %.1f" % (add(8 + log2(qc) + run, 12 + log2(qc + 1)), add(8 + log2(qc + 1) + run + log2(65), 12 + log2(qc + 1))))
print("factor on MLWE_6 alone: static %.1f, adaptive %.1f" % (12 + log2(qc + 1), add(14 + log2(qc + 1) + run, 12 + log2(qc + 1))))
print("loss on rank 6 with no resharing: %.1f" % log2(65 * 2))
part = add(run - 130.7, add(att, run + 1) + p3), add(run - 130.6, add(att, run + log2(3)) + p3)
print("statistical part: static %.3f, adaptive %.3f; rounded up %.1f, %.1f" % (*part, *(ceil(10 * x) / 10 for x in part)))
for T, N in [(2, 3), (3, 5), (7, 10), (17, 25), (67, 100)]:
    stat = log2(T) + add(-130.6, log2(3) + p3) - add(-130.7, 1 + p3)
    guess = log2(sum(comb(N, j) for j in range(T)))
    print(f"{T} of {N}, equal sessions: RLWE {log2(6 * T / 5):.1f}, statistical {stat:.1f}, guessing {guess:.1f} bits")
for K in (4, 32):
    print(f"batch of {K}: A1 adds {100 * 2816 * K / (5895 + 1280 + 3 + K * (768 + 768 + 1 + 3 + 1280)):.0f}% to the pads after the final check")
stream = 2816 * 6 * 2**44 / P
print(f"A1 for one attempt: {stream / 1e3:.0f} kB of stream a peer, {16 * stream / 1e6:.2f} MB at 17 signers")
print("pass" if ok else "FAIL")
