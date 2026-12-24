"""Figures that section 5 of proofs/frazil-robust.md reads from the Lean statements on robust Frazil.

Run:  python3 frazil_robust_lean_figures.py              (under a second)
Each figure puts the caps of the text into a formula of lean/RobustTables, named beside it. The formulas are copied by hand.
"""
import sys
from math import comb, log2, sqrt

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    bad.extend([] if holds else [name])


def turn(c, v, t, N=25, items=200):
    """Calls or moves of one step, Price.turn in Witness/Rows/CountsList.lean, with no call of the challenge hash."""
    return (7 * items + 39) * c + (items * (N + 1) ** 2 + 81 * N + 2) * v + (items * (9 * N + 2) + 39 * N + 50) * t


def sworn(v, t, deep=2, N=25):
    """The same with accounts on messages, wider and judging in Witness/SwornBlameCounts.lean, for cheaters that make no call."""
    return turn((N + 1) * (t + v) + N * ((deep + 5) * v + (N + 1) * t), v, t + v)


print("1. Progress among 25, batches of 36 attempts and 200 items, cheaters with no call")
h, m = turn(0, 1, 0), turn(0, 0, 1)
q = log2(sqrt(36 * 2 ** 127 / (h + 17 * m)))
busy, drift = 127 - log2(18 * 2 ** 80), log2(sqrt(35 * 2 ** 126 / (h + 17 * m)))
levy = 65 + log2(2 * 2 ** 80 / 2 ** 256 + (2 ** 80 + 1) ** 2 / 2 ** 511)
print("   ideal tools (FewFoul): a step has %d calls and %d moves; L (h' + 17 m) 2^-127 passes 1 at L = 36 n = 2^%.1f attempts, and at L = 2^%.1f if h' = m = 2^80, where the cap 2^65 adds 2^%.0f" % (h, m, q, busy, levy))
check("the term passes 1 at 2^56.2 and 2^42.8 attempts, and the cap adds under 2^-109", 56.1 < q < 56.2 and round(busy, 1) == 42.8 and levy < -109)
print("   the rate (TestedPass): L (h' + 17 m) 2^-126 passes 1 at L = 35 n = 2^%.1f attempts" % drift)
check("this is 2^55.7", round(drift, 1) == 55.7)
check("control: with the cap 2^65 in place of L the term would pass 1 by 2^47.4 attempts", log2(36 * 2 ** 62 / (h + 17 * m)) < 47.4)
h, m = sworn(1, 0), sworn(0, 1)
term, steps = log2((2 ** 83 + 52 * 2 ** 84) / 2 ** 127), log2(sqrt(2 ** 127 / (36 * (h + 52 * m))))
print("   accounts on messages (SwornProgress, SwornFoul): 2^64 steps have 2^%.2f calls and 2^%.2f moves; (h' + 52 m) 2^-127 is 2^%.1f at 2^83 and 2^84; 36 n times it passes 1 at 2^%.1f steps" % (64 + log2(h), 64 + log2(m), term, steps))
check("the counts stay under 2^83 and 2^84, the term under 2^-37, and the added term passes 1 near 2^48 steps", h < 2 ** 19 and m < 2 ** 20 and term < -37 and 47.5 < steps < 48.5)

print("\n2. Listed attempts for s passes at f = 8, one audited of 36, lists of nine, eight attempts at a start")
f, beta, n1, sigma = 8, 35, 9, 8
passes = (0.44 * (sigma + beta) + f * max(0.44 * beta, n1)) / 0.56
print("   ListedAttempts: %.2f s + %.0f" % (1 / 0.56, passes))
r, made = 0.53, 36 / 35
net = [r - w * made for w in (0.026, 0.049, 0.071)]
signed = (f * beta + (1 - r) * (sigma + beta) + f * max((1 - r) * beta, n1) + 0.026 * made * (sigma + beta + f * beta)) / net[0]
print("   VerifiedOften: net rates %.2f, %.2f, %.2f; %.2f s + %.0f" % (*net, 1 / net[0], signed))
check("these are 254 and 875", round(passes) == 254 and round(signed) == 875)

print("\n3. Lists that books with no pass can fill, at the proved share 0.135 (FewBlank, SkippedFew, TestedPass)")
blank = lambda n, share: n * (1 - share) ** 16
full = lambda share: next((n for n in range(1, 17) if 0.56 * n <= n * blank(n, share)), None)
mixed = lambda share: next((n for n in range(1, 17) if 0.56 * (1 - blank(n, share)) <= 0.44 * n * blank(n, share)), None)      # long lists have no pick, lists of one are tested
print("   from %d positions on full lists, from %d on lists of mixed lengths" % (full(0.135), mixed(0.135)))
check("six and four; control: at the share 0.69 no list of up to 16 positions", (full(0.135), mixed(0.135), full(0.69), mixed(0.69)) == (6, 4, None, None))

print("\n4. The forger at h = 2^128, m = a = g = 2^120, b = 2^113, batches of 128, 33 batches and one dispute a summary")
H, M, B = 2 ** 128, 2 ** 120, 2 ** 113
space = sum(comb(256, k) * 2 ** k for k in range(50))
check("vectors with at most 49 signs number under 2^226", space < 2 ** 226)
games = {"sworn accounts (SwornNumbers)": 3 * M, "batches, and batches with the run (OnLattices, OnChain)": 2 * M + 3 * 128 * B, "the whole (OnWhole)": 2 * (3 * M + 33 * M) + 3 * 128 * (B + 33 * M)}
out = []
for name, n in games.items():
    calls = log2(H + 36992 * n)
    out.append((calls, calls - log2(3) - 226, 2 * calls - 384))
    print("   %s: 2^%.1f calls; guesses of the challenge, three calls each, give over 2^%.1f; the step to the published form adds 2^%.1f" % (name, *out[-1]))
check("2^136.8, 2^137.5 and under 2^149 calls", round(out[0][0], 1) == 136.8 and round(out[1][0], 1) == 137.5 and out[2][0] < 149)
check("guesses give over 2^-91 and 2^-80, and the step, (n + 2)^2 2^-384 by PublishedOnSupport in lean/Common/Ladder, about 2^-109 and 2^-86", out[1][1] > -91 and out[2][1] > -80 and round(out[1][2]) == -109 and round(out[2][2]) == -86)
asked = [log2(H + 1088 * r) for r in (M, 2 ** 100)]
exact = log2(comb(256, 49) * 2 ** 49)
print("   counted by requests (MainRequestsAbove), at r = 2^120 and 2^100: 2^%.1f calls and 2^128 + 2^%.1f; a guess of the challenge at each call gives 2^%.1f and 2^%.1f; the step adds 2^%.1f and 2^%.1f" % (asked[0], log2(1088) + 100, *(c - exact for c in asked), *(2 * c - 384 for c in asked)))
check("guesses give under 2^-94, and the step about 2^-123 and 2^-128", max(asked) - exact < -94 and [round(2 * c - 384) for c in asked] == [-123, -128])
total = log2(2.0 ** -122 + 2.0 ** -123.9 + 2.0 ** -126)
check("batches (2^-122), the run (2^-123.9) and messages (2^-126) sum to 2^%.1f, under 2^-121" % total, total < -121)
sys.exit(1 if bad else 0)
