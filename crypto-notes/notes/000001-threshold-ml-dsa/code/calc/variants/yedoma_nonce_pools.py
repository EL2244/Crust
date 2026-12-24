"""Yedoma: the chance that a pool of nonces falls short (section 5 of specs/yedoma.md).

Run:  python3 yedoma_nonce_pools.py          (seconds)
A pool for n places takes L(n) = ceil((n + isqrt(n)) q / (7 * 2^20)) lines. Lines are uniform and independent
(Lemma A1 of proofs/yedoma.md), and each is kept with chance 7 * 2^20 / q (Lemma A3). The pool falls short if
fewer than n are kept. A pool serves a parts K of 768 places and b parts F of 512, with a, b at most 64.
Lines that fill up a last group are not counted, so the chances are upper bounds.
On slots the new parts with bits in one slot share a pool if the request names one slot for their residues. So counts
and names do not fix the pools, as the designs of lean/ExactSeeds/SlotBatch ask. Beside counts and names, a request in Lean
that carries nothing has two fields, a set of holders and an optional one.
"""
from fractions import Fraction
from math import comb, exp, isqrt, lgamma, log

q, kept, bad = 8380417, 7 << 20, []
def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds: bad.append(name)

def lines(n, margin=1):
    return -(-(n + margin * isqrt(n)) * q // kept)

def short(n, L):                                     # Pr[Bin(L, kept/q) < n], summed down from n - 1
    k, r = n - 1, kept / q
    term = exp(lgamma(L + 1) - lgamma(k + 1) - lgamma(L - k + 1) + k * log(r) + (L - k) * log(1 - r))
    total = 0.0
    while k >= 0 and term > 1e-18 * max(total, 1e-30):
        total += term
        term *= k / (L - k + 1) * (1 - r) / r
        k -= 1
    return total

def exact(n, L):
    return Fraction(sum(comb(L, k) * kept**k * (q - kept)**(L - k) for k in range(n)), q**L)

sizes = sorted({768 * a + 512 * b for a in range(65) for b in range(65)} - {0})
chance = {n: short(n, lines(n)) for n in sizes}
print("places; lines; chance to fall short")
for n in (512, 768, 1024, 1280, 5120, 24064, 40960, 81920):
    print(f"{n}; {lines(n)}; {100 * chance[n]:.3f}%")
worst, best = max(sizes, key=chance.get), min(sizes, key=chance.get)
print(f"{len(sizes)} sizes: most {100 * chance[worst]:.3f}% at {worst} places, least {100 * chance[best]:.3f}% at {best}")
check("the sums agree with exact fractions at 512, 768 and 1,280 places",
      all(abs(float(exact(n, lines(n))) / chance[n] - 1) < 1e-9 for n in (512, 768, 1280)))
check("each pool falls short with chance under 0.4%", chance[worst] < 0.004)
check("control: with no margin each pool falls short with chance over 40%",
      min(short(n, lines(n, 0)) for n in sizes) > 0.4)
one, two = lines(2 * 768), 2 * lines(768)
print(f"two parts K with bits in one slot: {one} lines under one slot of residues, {two} under two")
check("the slots that a request names change the number of lines", one != two)
bell = [1]
for n in range(7):
    bell.append(sum(comb(n, k) * bell[k] for k in range(n + 1)))
cuts, fields = bell[7]**9, 2**25 * (2**25 + 1)
print(f"63 new K on nine slots among 25: 2^{log(cuts, 2):.1f} ways to cut pools, 2^{log(fields, 2):.1f} values of the two fields")
check("the ways to cut pools outnumber the values of these fields", cuts > fields)
print("all checks hold" if not bad else "a check failed")
raise SystemExit(1 if bad else 0)
