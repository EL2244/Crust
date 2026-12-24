#!/usr/bin/env python3
"""Figures of proofs/glaze-lasting-instances.md, section 4, and the count of base transfers in ideas/test-hidden/glaze-lasting-ladder.md.
Run: python3 lasting_instances_limits.py   (from code/calc/variants; a few seconds)

Logarithms are base 2. Controls: the stacked samples of Lemma I6 on a small modulus, and the bound on short vectors one bit higher.
"""
import sys
from collections import Counter
from math import comb, e, lgamma, log, log2, pi, sqrt

q, P, Q = 8380417, 240 * 2**13 * 8380417 + 1, 2**132 - 10239
SETS = {"ML-DSA-87": (8, 7, 2.0), "ML-DSA-65": (6, 5, 20 / 3)}
entropy = lambda s: log2(2 * pi * e * (s * s + 1 / 12)) / 2
ok = True


def shortest(k, l):
    """The largest beta, in tenths of a bit, for which a uniform matrix has a nonzero vector (A^T x, x) shorter than beta modulo q with chance under 2^-128."""
    def chance(b):
        terms = [(lgamma(257) - lgamma(d + 1) - lgamma(257 - d)) / log(2) + 256 * (k + l) * log2(1 + 2 ** (b + 1) * q ** (-d / 256)) - l * (256 - d) * log2(q) for d in range(256) if d * log2(q) / 256 <= b]
        return max(terms) + 8
    best = max(b / 10 for b in range(10, 200) if chance(b / 10) < -128)
    assert chance(best + 1) > 0
    return best


print("1. Lemma I5: set | log2 beta | log2 of the ratio below which it binds | bits for each use | slots of the engine, values on samples for each use | log2 of slots in all, for a secret of width 3.2 at rank 33")
for name, (k, l, v) in SETS.items():
    b, bits = shortest(k, l), 256 * k * (l + 1) * log2(q)
    per = [bits / (log2(m) - entropy(s)) for m, s in ((Q, 3.2), (P * Q, 185000))]
    uses = 33 * 256 * 3.2**2 / v
    print("%s | %.1f | %.1f | %.0f | %.0f, %.0f | %.1f" % (name, b, b - 1 + log2(v) / 2 - log2(q), bits, *per, log2(uses * per[0] + 33 * 256 * entropy(3.2) / (132 - entropy(3.2)))))
    print("   part (d), any secret: log2 of the ratio %.1f, of the vectors %.1f, of the slots %.1f" % (b - log2(6) + log2(v) / 2 - log2(q), log2(256 * k * l * log2(q) + 1), log2(256 * k * l * log2(q) + 1) + 8))
print("   ratios of noise to modulus: ML-DSA-87 %.1f, ML-DSA-65 %.1f, engine key %.1f, own secret %.1f; slots asked: %.1f for 9 x 2^44 attempts of 45 slots, 78 at 2^64 sessions of 16,384 slots, 80 at 65,536" % (
    log2(sqrt(2) / q), log2(sqrt(20 / 3) / q), log2(3.2 / Q), log2(185000 / P / Q), log2(9 * 45) + 44))
print("   vectors that are uniform given the matrix, by wide combinations of the rows: least ratio " + ", ".join(
    "%s %.1f" % (n, log2(sqrt(v * 256 * (k + l)) * q ** (l / (k + l)) / sqrt(2 * pi * e) / q)) for n, (k, l, v) in SETS.items()))

# Lemma I6 on a toy: q = 5, g = 2, one row. If the top term is uniform and then the next, the sum is uniform modulo q^2. With the top term left out, the lower term reads the higher digit of its matrix.
top = Counter((x + 5 * u) % 25 for x in range(5) for u in range(5))
same = lambda on: [Counter((a * s + on * 5 * u) % 25 for u in range(5)) == Counter((a % 5 * s + on * 5 * u) % 25 for u in range(5)) for a in range(25) for s in range(-2, 3)]
low, bare = all(same(1)), same(0)
ok = ok and len(top) == 25 and len(set(top.values())) == 1 and low and not all(bare)
print("2. Lemma I6: under a uniform multiple of q the lower term reads its matrix modulo q only: %s; control, with no such multiple this fails in %d of %d cases" % (low, bare.count(False), len(bare)))
for g in (1, 2, 6):
    r = 15 * g - 8
    print("   g = %d: modulus of %.0f bits, rank %d, 8 samples, ratio %.1f; the square holds %d elements, %.1f MB of shares" % (g, g * log2(q), r, log2(sqrt(2)) - g * log2(q), r * (r + 1) // 2, r * (r + 1) / 2 * 256 * g * 23 / 8e6))

# Part (d) of Lemma I5 on a toy: one row modulo a small prime. The vectors that lie near the group are never more than half, unless the whole image lies in the group.
def near(q0, m, a, n):
    group, norm = [((a * x) % q0 / q0, x / q0) for x in range(q0)], lambda u, v: sqrt(sum(min((s - t) % 1, (t - s) % 1) ** 2 for s, t in zip(u, v)))
    least, image = min(norm(g, (0, 0)) for g in group[1:]), [((n[0] * y) % m / m, (n[1] * y) % m / m) for y in range(m)]
    far = [min(norm(x, g) for g in group) for x in image]
    return sum(d < least / 6 for d in far) / m, max(far) < 1e-9, sum(d < least / 2 for d in far) / m
cases = [near(q0, m, a, (n0, n1)) for q0 in (13, 17) for m in (8, 13, 26, 30, 51) for a in range(q0) for n0 in range(0, m, 3) for n1 in range(0, m, 2) if n0 or n1]
ok = ok and all(x <= 0.5 or inside for x, inside, _ in cases) and any(w > 0.5 and not inside for _, inside, w in cases)
print("   Lemma I5 (d) on a toy: %d cases, over half only inside the group: %s; control, at half of the least length it fails in %d" % (len(cases), all(x <= 0.5 or i for x, i, _ in cases), sum(w > 0.5 and not i for _, i, w in cases)))

print("3. A fresh secret for each sample, at rank 34 or more: kB for one sample of 256 slots, sent; received at 17 signers")
vec, bind = 35 * 256 * 80 / 8e3, 34 * 256 * (148 + 16 * 1.06) / 8e3
print("   vectors %.0f; %.0f, commitments to the fresh secret %.0f; %.0f; a session of eight samples %.1f; %.1f MB, against %.0f kB for its samples without a fresh secret; uses of the instance: log2 %.1f to %d" % (
    vec, vec, bind, 16 * 34 * 256 * (148 + 1.06) / 8e3, 8 * (vec + bind) / 1e3, 8 * (vec + 16 * 34 * 256 * 149.06 / 8e3) / 1e3, 8 * 256 * 73 / 8e3, log2(9 * 45 / 256) + 44, 70))
print("   Lemma I7, fresh secrets inside the hash: slots in all | log2 width of the errors at 0.1 nat | bits of Q, of a slot | log2 uses; the same by a Renyi step of order 2^11 (a sketch)")
for n in (52.7, 78, 80):
    shift = log2(2**16 * 50) / 2      # the bound of the lemma on the square of a shift, for a coefficient, at rank 50
    wide = shift + n / 2 + log2(14 / 0.1)
    fine = log2(8 * sqrt(2 * 50 * 256 * 2)) + (n + 11 + log2(10)) / 4 - log2(sqrt(100)) / 2
    print("   %.1f | %.1f | %.0f, %.0f | %.1f; %.1f | %.0f, %.0f" % (n, wide, 132 + 2 * (wide - 1.7), 73 + wide - 1.7, n - 8 + 1, fine, 132 + 2 * (fine - 1.7), 73 + fine - 1.7))
tail = lambda dof, d: -dof * (d - log(1 + d)) / 2 / log(2)
ok = ok and tail(128, 5) + 7 < -200 and tail(256, 4) < -200 < tail(128, 3) + 7
print("   tails: six times the mean at one of 128 roots 2^%.0f, five times for a shift 2^%.0f; control, four times at a root 2^%.0f" % (tail(128, 5) + 7, tail(256, 4), tail(128, 3) + 7))
col = sqrt(2 * 7 * 256 * 4 + 2)
both = col * sqrt(25 * 17)
print("4. At q, on ML-DSA-87's instance: noise of a column %.0f, on a key of 25 pieces and 17 senders %.0f" % (col, both))
print("   a square of two phases needs p^2 2^%.1f under q = 2^23; a phase times digits in -1, 0, 1 allows p up to %.1f before masks" % (log2(16 * both**2 * 12), q / (both * sqrt(256 * 2 / 3) * sqrt(17) * 12)))
print("   a cell of q/2 for a bit under a digit of one bit bears a dither of q/80, which hides the noise of %.1f log2 values at 0.1 nat; a proof of a score holds log2 %.1f bits" % (log2(0.2 * (q / 80 / col) ** 2), log2(557 * 44)))

print("5. Coins on transfers")
pairs = comb(25, 2) - comb(16, 2)
print("   base transfers once for a key: %d pairs with an honest end, log2 of the uses %.1f, %.1f at 2^10 set-ups; in each pool at 2^64 runs %.1f; MB for a party %.0f, on ML-DSA-87's shape about %.0f; leaves kept %.0f MB" % (
    pairs, log2(512 * pairs), log2(512 * pairs) + 10, log2(512 * 16) + 64, 24 * 4.0 / 2, 24 * 4.0 / 2 * 17.9 / 13.6, 24 * 0.52))
print("all controls hold" if ok else "A CONTROL FAILS")
sys.exit(0 if ok else 1)
