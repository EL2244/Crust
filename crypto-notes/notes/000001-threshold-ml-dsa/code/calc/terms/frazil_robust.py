#!/usr/bin/env python3
"""Figures in the limits and counts of the pages on robust Frazil and on Frazil's streams from AES.

Run: python3 calc/terms/frazil_robust.py   (from code/; seconds; exit code 0 if each figure of the pages is met)

All logarithms are to the base 2. Inputs are read from the stored outputs named in the code, or formed by the rules of the
scripts behind them. A trial key is counted at 2^-256 for each hidden key, as the pages do.
"""
import io
import os
import re
import sys
import types
from contextlib import redirect_stdout
from math import ceil, comb, log, log1p, log2, sqrt

CALC = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
N, f = 25, 8
n0, own = comb(N, f), comb(N - 1, f)          # seeds in all, and seeds of one holder
bad = []


def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text)
    if not ok:
        bad.append(text)


def read(name, pattern):
    """The numbers in the groups of a pattern, from a stored output."""
    found = re.search(pattern, open(os.path.join(CALC, name)).read())
    return [float(x.replace(",", "")) for x in found.groups()]


def rules(name, end):
    """The rules of a script, up to a given line, with nothing printed."""
    module = types.ModuleType("rules")
    module.__file__ = os.path.join(CALC, name)
    with redirect_stdout(io.StringIO()):
        exec(open(module.__file__).read().split(end)[0], module.__dict__)
    return module


print("1. proofs/frazil-robust-committees.md, Theorem 1 (c): the search among challenges at 2^22 names")
loss, = read("variants/frazil_robust_quantum.out", r"static [\d.]+; adaptive .*, ([\d.]+) among 25")
search, = read("security/frazil-robust-committees.out", r"D = 2\^64: .*search among challenges (-\d+)")
plain, priced = read("security/frazil-robust-committees.out", r"(?s)1,024 long-term.*?D = 2\^64: (-[\d.]+), priced (-[\d.]+)")
fixed = loss - 128 / 256                      # the part of the loss at 2^-128 that does not come from the power 255/256
term = 22 + search * 255 / 256 + fixed
check(f"22 + ({search:.0f}) 255/256 + {fixed:.2f} = {term:.1f}, page -10.6", round(term, 1) == -10.6)
check(f"it leads the oracle terms, {plain} and {priced} if priced", term > priced > plain)

print("\n2. proofs/frazil-robust-names-quantum.md, section 6, item 2: 25 holders, one of 36 audited")
NQ = rules("variants/frazil_robust_names_quantum.py", "\nSIZES = ")
wide = NQ.xsharp(N, f, 128, 64, 100, 32, 64)
check(f"tags of 32 bytes at the point of Table 1: 1/x#^2 = 2^{-2 * wide:.1f}, page 2^48", round(-2 * wide) == 48)
Q = n = 80
s, u = NQ.add(Q, n), (64 + Q) / 2 - 128
keys = NQ.add(2 + u, (s + NQ.NB - 256) / 2, (s + 30 - 256) / 2)        # x_c of section 6 of that script
x = NQ.add(NQ.xsharp(N, f, Q, 64, n, 16, 20, share=NQ.SHORT), keys)
e = NQ.sharp(Q, n, f)[1]
mean = (2.0 ** (x + 15) + sqrt(2.0 ** (30 + e) + f * 35)) ** 2
print(f"     tags of 16 bytes at Q = Q' = n = 2^80, D = 2^64, D_1 = 2^20; the keys of the coordinator put 2^{keys:.1f} into x#")
check(f"x# = 2^{x:.2f}, page 2^-12.4 rounded up; x#^2 = 2^{2 * x:.1f}, page 2^-25 and 2^25", ceil(10 * x) == -124 and round(2 * x) == -25)
check(f"the mean of min(nu_b, 2^30) is at most {mean:.1f}, page 510", ceil(mean) == 510)

print("\n3. proofs/frazil-robust-progress.md")
t, = read("variants/frazil_robust_progress.out", r"n = 1000000: (\d+) attempts")
ps, = read("variants/frazil_robust_progress.out", r"f = 8: .*, ([\d.]+)\n")
share, = read("variants/frazil_robust_progress.out", r"admitted share ([\d.]+)")
one, high = log2(t) - 58, log2(t * (t - 1) / 2) - 116                  # two or more of t, from above
low = high + (t - 2) * log1p(-2.0 ** -58) / log(2)                     # exactly two of t
check(f"Theorem 3, short names at t = {t:,.0f}: t 2^-58 = 2^{one:.1f}, Pr[Bin(t, 2^-58) > 1] = 2^{high:.1f}, page 2^-37 and 2^-75",
      round(one) == -37 and round(low) == round(high) == -75 and round(t / 1e5) == 18)
none = (1 - 0.135) ** 16                      # the proved share, as in variants/frazil_robust_lean_figures.out
check(f"the count, no pick: {none:.4f} at the share 0.135, page under 0.099; {(1 - 0.69) ** 16:.0e} at 0.69, below the sampled {share}",
      none < 0.099 and 0.69 <= share < 0.70 and round((1 - 0.69) ** 16 * 1e9) == 7)
check(f"n_1^2 times it is {9 * none:.2f} at n_1 = 3, over p+ = 0.591, and {4 * 0.099:.2f} at most at n_1 = 2, under p_s = {ps}", 9 * none > 0.591 and 4 * 0.099 < ps)
RS = rules("variants/frazil_robust_streams.py", '\nprint("\\n3. Known errors')
streams = sum(RS.name(f, N, 36, 128, 20, 0), [])
pages, nb = sum(ceil(b / 68) for b in streams), 64 - log2(35)          # 68 blocks a page (specs/seed-engine.md, section 1)
calls = {h: log2(h * own * pages) + nb for h in (N - f, N)}
check(f"limit 4, pages at Q = 2^64: {sum(streams):,} blocks or {pages:,} pages a seed, {own:,} seeds, 2^{nb:.1f} batches: "
      f"2^{calls[17]:.1f} calls of 17 honest holders (2^{calls[25]:.1f} of 25), page about 2^94", round(calls[17]) == 94 and calls[25] < 95)
qh = calls[25]
rest = {"the coordinator's bytes": log2(2 ** nb + 3) + qh - 256, "(S4)": qh - 242, "(S2)": qh + log2(257) - 256, "eps_call": qh - 249,
        "64 terms Q_h 2^-256": qh - 250, "the coin": 64 + qh - 375, "64 terms Q_h^2 2^-512": 2 * qh - 506}
print("     other terms on these calls: " + ", ".join(f"{k} {v:.1f}" for k, v in rest.items()))
check(f"they sum to 2^{NQ.add(*rest.values()):.1f}, page under 2^-100", NQ.add(*rest.values()) < -100)

print("\n4. proofs/frazil-robust-streams.md, among 25 at caps of 2^64")
bit = RS.adaptive(f, 2.0 ** 64)[1] / log(2)
far, = read("variants/frazil_robust_streams.out", r"the far end in beta costs 2\^(-\d+)")
k = next(k for k in range(1, 999) if log2(k) + bit * k + far >= 0)
check(f"section 5: {bit:.2f} bit a key, and k 2^({bit:.3f} k - 94) reaches 1 at k = {k}, page near 150", round(bit, 2) == 0.56 and round(k, -1) == 150)
blocks, nk = sum(sum(RS.name(f, N, 0, 512, 128, 0), [])), log2(RS.static(f, 2.0 ** 64, 2.0 ** 64)[0])
each, once = 64 + log2(N * own * blocks), 64 + log2(n0 * blocks)
check(f"section 7: 512 kits and 128 coins read {blocks:,} blocks a seed, so 2^{each:.1f} for all holders and 2^{once:.1f} formed once, page 2^105 and 2^101",
      (round(each), round(once)) == (105, 101))
check(f"n_K = 2^{nk:.1f} at one trial key a block: 2^{nk + each - 256:.1f} and 2^{nk + once - 256:.1f}, page 2^-77 and 2^-81",
      (round(nk + each - 256), round(nk + once - 256)) == (-77, -81))

print("\n5. proofs/frazil-streams.md, after Table 1: known streams at 17 of 25 and 2^64 names")
for row, want in (("three rounds, 36 attempts, 128 kits, 20 coins", (102, -88)), ("two rounds, 36 attempts, 20 coins", (102, -88)),
                  ("three rounds, the largest batch", (104, -86)), ("two rounds, the largest batch", (104, -86))):
    blocks = sum(read("variants/frazil_streams.out", "17 of 25, " + row + r": ([\d,]+), ([\d,]+), ([\d,]+), ([\d,]+)"))
    known = 64 + log2((n0 - 1) * blocks)
    check(f"{row}: {blocks:,.0f} blocks a seed, 2^{known:.1f} in all, first term 2^{66 + known - 256:.1f}, page 2^{want[0]} and 2^{want[1]}",
          (round(known), round(66 + known - 256)) == want)
check("control: the count for all holders, 4.1 bits higher, misses the figure 2^104", round(known + log2(N * own / n0)) != 104)
print("%d checks failed" % len(bad))
sys.exit(bool(bad))
