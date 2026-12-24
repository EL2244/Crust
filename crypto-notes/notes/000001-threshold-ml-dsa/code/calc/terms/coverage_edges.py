"""Figures in security/coverage.md, proofs/erasure-hosts.md and proofs/exact-large-rounds.md.

Run: python3 coverage_edges.py
Inputs are constants of the Lean statements and pages named on each line, and cells of
../variants/frazil_large_quantum_specified.out. Each line ends in ok if the page's figure is met.
"""
import re
import sys
from fractions import Fraction as F
from math import log2
from pathlib import Path

missed = []


def check(label, value, met):
    print(f"{label}: {value} | {'ok' if met else 'MISSED'}")
    if not met:
        missed.append(label)


def lg(x):
    x = F(x)
    return log2(x.numerator) - log2(x.denominator)


print("security/coverage.md, Glaze, the closed quantum bounds (lean/Glaze/Game/Quantum/Statement: Summed, Closed, Joined)")
factor = log2(1.0003) + 0.56 + log2(1.55)
check("   factor 1.0003 * 2^0.56 * 1.55 on the lattice terms, under 2^1.2", f"2^{factor:.2f}", 1.15 < factor < 1.2)
count = lg(8192 + 262 * 2**64)
check("   8192 + 262 r advantages against the engine at r = 2^64, some 2^72", f"2^{count:.2f}", round(count) == 72)

print("security/coverage.md, note (r), the step to the published SelfTargetMSIS (proofs/quantum-lift.md 5.10)")
loss = lambda q, n=0: (lambda d: F(d, 2**156) + F(d**2, 2**397) + F(d**3, 2**383))(2 * q + n + 2)
check("   loss at 2^127 queries and no classical call, 1 or more", f"2^{lg(loss(2**127)):.2f}", loss(2**127) >= 1)
check("   loss at 2^126 queries, under 1", f"2^{lg(loss(2**126)):.2f}", loss(2**126) < 1)

print("security/coverage.md, Frazil for large groups, adaptive, Q = 2^128, depth 2^64, beside the search at 2^-33 (proofs/quantum-lift.md 5.10)")
out = (Path(__file__).resolve().parent.parent / "variants" / "frazil_large_quantum_specified.out").read_text()
cells = {int(m[1]): (float(m[2]), m[3]) for m in re.finditer(r"D 2\^64, \d+ of (\d+): \S+ \S+ \| (\S+) \S+ \| (\S+) \|", out)}
search = -33
check("   whole keys among 100, 21 bits over", f"{cells[100][0] - search:.1f}", round(cells[100][0] - search) == 21)
check("   whole keys among 50, under", f"{cells[50][0] - search:.1f}", cells[50][0] < search)
check("   keys on parts among 25, under", f"{float(cells[25][1]) - search:.1f}", float(cells[25][1]) < search)
check("   keys on parts among 50, over", f"{float(cells[50][1]) - search:.1f}", float(cells[50][1]) > search)
check("   keys on parts among 100", cells[100][1], cells[100][1] == "void")

print("proofs/erasure-hosts.md, the guess of a key that has gone, n_k = 2^40, Q = 2^128, D = 2^64: Q eps_k; x^2 = 4 D Q eps_k")
for label, eps, want in (("64 bytes", F(2**40, 2**512), (-344, -278)), ("32 bytes", F(2**40, 2**256), (-88, -22)),
                         ("32 bytes, no nonce serves two keys", F(1, 2**256), (-128, -62))):
    got = lg(2**128 * eps), lg(4 * 2**64 * 2**128 * eps)
    check(f"   {label}", "2^%.0f; 2^%.0f" % got, got == want)

print("proofs/erasure-hosts.md, words under (M) among N = 25 when a reader speaks for its line: g_K + f + 1 words, N - g_K sound lines")
N = 25
check("   g_K = 8, f = 8: words; sound lines", f"{8 + 8 + 1}; {N - 8}", 8 + 8 + 1 <= N - 8)
check("   g_K = 8, f = 16: words", 8 + 16 + 1, 8 + 16 + 1 == N)
most = max(g for g in range(N) if g + 16 + 1 <= N - g)
check("   f = 16: largest g_K at which the sound lines are enough", most, most == 4)

print("proofs/exact-large-rounds.md, distance (a_0 delta + 2^-80) / p_s by Lemma 11 of proofs/yedoma.md, a_0 = 0.195356, delta = (2/3) 2^-70")
distance = lambda rate: (F("0.195356") * F(2, 3 * 2**70) + F(1, 2**80)) / F(rate)
check("   p_s = 0.132, within 2^-70", f"2^{lg(distance('0.132')):.2f}", distance("0.132") <= F(1, 2**70))
check("   control, p_s = 0.13, beyond 2^-70", f"2^{lg(distance('0.13')):.2f}", distance("0.13") > F(1, 2**70))

print("proofs/exact-large-rounds.md, published signers; the engine asks kappa >= 2 and M >= 2 (f + kappa - 1) + 1 (proofs/seed-engine-large.md)")
online, offline = F("8.232e3") * 62 * F("5.09"), F("731.5e6") * F("5.09")  # Beskar at 63 parties, benchmarks/published.md
check("   Beskar, GB a signature; share before the message", f"{float(online + offline) / 1e9:.2f}; {float(offline / (online + offline)):.4f}",
      round(float(online + offline) / 1e9, 1) == 3.7 and offline > 100 * online)
fits = lambda m, f, kappa: kappa >= 2 and m >= 2 * (f + kappa - 1) + 1
slots = max(k for k in range(64) if fits(64, 21, k))
check("   slots for 21 among 64", slots, slots == 11)
most = max(f for f in range(63) if fits(63, f, 2))
check("   corrupt parties among 63; slots for them", f"{most}; {max(k for k in range(63) if fits(63, most, k))}", most == 30 and not fits(63, most, 3))

sys.exit(1 if missed else 0)
