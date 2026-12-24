#!/usr/bin/env python3
"""What a reduction from Gaussian LWE to Graupel's generator would need (security/generator.md, Table 2, the Renyi step after it, and renewed seeds).

Run: python3 code/calc/security/generator-gaps.py   (standard library; seconds)
Figures are base-2 logarithms unless a unit is named. The noise is D_3.2, the target is 2^-128 over all values, and p = 48 cells.
The cited statements leave parameters free, which trade the ratio q/p for the further price, so each row shows several choices.
Their asymptotic side conditions (sizes polynomial in a security parameter, p dividing q) are not tested. The dimension l of the LWE instance under Alwen et al. and Bai et al. is log q times the
ratio of degree to modulus of a ring, for the three ratios below, with no room for the loss of the reduction. So it is a least figure.
The maps, primes and sizes are those of graupel/core/reference, and the cap of 2^64 blocks is that of proofs/graupel.md.
"""
import runpy
from math import ceil, e, exp, log, log1p, log2, pi, sqrt
from pathlib import Path

par = runpy.run_path(str(Path(__file__).resolve().parents[2] / "graupel/core/reference/params.py"))
P, T, SLOTS, ROWS, CAP, DEGREE = par["P"], par["TUNED"], 15360, 60, 64, 61440
RING = [("the first yardstick of generator-rings.md", 1124), ("the second", 1028), ("Graupel's own ring", sum(map(log2, par["QS"])))]
mass = lambda s, cut: {x: m / sum(w.values()) for w in [{x: exp(-x * x / (2 * s * s)) for x in range(-cut, cut + 1)}] for x, m in w.items()}
chi = mass(3.2, 100)
below = lambda dist, j: min(1.0, sum(m for x, m in dist.items() if x <= j))
cut = lambda bits: next(b for b in range(100) if 2 * sum(chi[x] for x in range(b + 1, 101)) <= 2.0**-bits)


def step(t):
    run = [0] * 17 + [v for w, v in zip(T["step%d_widths" % t], T["step%d_values" % t]) for _ in range(w)]
    return [run[abs(y)] * (1 if y > 0 else -1) for y in range(-384, 385)]


MAPS = [(3, step(0)), (3, step(1)), (2, [max(abs(y) - 1, 0) // 96 for y in range(-384, 385)])]  # outputs of a slot in a block, values
moved = lambda f, d: sum(f[(y + d) % len(f)] != f[y] for y in range(len(f)))
values, edges = CAP + log2(8 * SLOTS), CAP + log2(SLOTS * sum(n * moved(f, 1) for n, f in MAPS))
print("values %.2f; samples of a row %.2f; edges of the maps %s; values times edges %.2f" % (values, values - log2(ROWS), [moved(f, 1) for _, f in MAPS], edges))

print("== Table 2, for 2^75, 2^31 and 2^21 samples an instance")
M = [values - log2(ROWS) - CAP + b for b in (CAP, 20, 10)]
row = lambda f, form="%.1f": "; ".join(form % f(m) for m in M)
mean, B, p = sum(abs(x) * m for x, m in chi.items()), cut(128 + values), log2(48)
print("mean size of the noise %.2f; cut B = %d, whose tails over all values sum to under 2^-128" % (mean, B))
print("statistical: %.1f if a value must keep B from each edge, which fails with chance (2B + 1)p/q; %.1f by the chance p|e|/q that noise e crosses an edge" % (128 + values + log2(2 * B + 1), 128 + values + log2(mean)))


def alwen(m, gamma, bits):
    """q = 2 beta gamma n m p, n = (l + lambda + 1) log q / log 2 gamma + 2 lambda, advantage m (2 n eps + 3 / 2^lambda) an instance."""
    lam, q = 128 + values + log2(3), 40.0
    for _ in range(100):
        n = (DEGREE / bits * q + lam + 1) * q / log2(2 * gamma) + 2 * lam
        q = log2(2 * mean * gamma * n) + m + p
    return q - p, n, values + log2(2 * n)


for name, bits in RING:
    print("Alwen et al., %.1f dimensions a bit of q (%s):" % (DEGREE / bits, name))
    for gamma in (1, 2, 4, 2**10):
        print("  gamma = %d: %s; dimension %s; loss %s" % (gamma, *(row(lambda m: alwen(m, gamma, bits)[k], f) for k, f in enumerate(("%.1f", "%.0f", "%.0f")))))


def bogdanov(m, b, r):
    """At q = r m B p, search LWE succeeds with chance (eps / 4qm)^2 / (1 + 2Bp/q)^m. The theorem itself asks q > 2Bp alone."""
    g = m + log2(r * b)
    return g, 2 * (128 + values - m + 2 + g + p + m) + 2**m * log1p(2 / r * 2.0**-m) / log(2)


for r in (2, 1 / 2, 1 / 8):
    print("Bogdanov et al., q = %g mBp: %s; search LWE below 2^-(%s)" % (r, row(lambda m: bogdanov(m, B, r)[0]), row(lambda m: bogdanov(m, B, r)[1], "%.0f")))
    print("  cut where the tails of one instance sum to 1/2, which costs a search one bit, B = %s: %s; below 2^-(%s)" %
          (row(lambda m: cut(m + 1), "%d"), row(lambda m: bogdanov(m, cut(m + 1), r)[0]), row(lambda m: 1 + bogdanov(m, cut(m + 1), r)[1], "%.0f")))
for kappa in (128, 32, 1024):
    c = lambda m: ceil((128 + values - m) / log2(kappa))
    print("Alperin-Sheriff and Apon, kappa = %d: %s; c = %s; loss 4(mB)^c in part 1, %s; 4m^c in part 2, which asks for a wider B, %s" %
          (kappa, row(lambda m: log2(4 * e * B * kappa) + m), row(c, "%d"), row(lambda m: 2 + c(m) * (m + log2(B)), "%.0f"), row(lambda m: 2 + c(m) * m, "%.0f")))


def bai(m, k, bits):
    """beta = 1/2p and alpha = 3.2 root(2 pi) / q, where the bound (1 + 1.05 alpha / beta)^m of their Lemma 5.2 reaches n^k. The target is not read."""
    g = m
    for _ in range(50):
        g = m + log2(2 * 1.05 * 3.2 * sqrt(2 * pi) / (k * log(DEGREE / bits * (g + p))))
    return g


for k in (1, 2, 10):
    print("Bai et al., factor n^%d, at the three ratios: " % k + " | ".join(row(lambda m: bai(m, k, bits)) for _, bits in RING))

print("== a chain of look-ups modulo 769")
noise = [next(j for j in range(-100, 101) if below(chi, j) >= (y + 0.5) / P) for y in range(P)]  # the look-up that turns a residue into noise
b, cells = max(noise), len(set(noise))
print("the look-up has %d cells, values up to %d and deviation %.2f; log2 of 769/%d is %.1f" % (cells, b, sqrt(sum(x * x for x in noise) / P), cells, log2(P / cells)))
kim = -log2(2 * b * cells / P)
print("Kim, Q (2Bp/q)^tau: %.2f bit a layer; %d layers bring it to 1 and %d to 2^-128" % (kim, ceil(values / kim), ceil((values + 128) / kim)))


def chain(look):
    """log2 of the expected count of values that differ, by number of look-ups, between a chain that starts at noise 0 and one that starts at true noise."""
    gaps = range(-2 * b, 2 * b + 1)
    move = {d: [look[(y + d) % P] - look[y] for y in range(P)] for d in gaps if d}
    move = {d: {x: v.count(x) / P for x in set(v) if x} for d, v in move.items()}
    last = {d: SLOTS * sum(n * moved(f, d) for n, f in MAPS) / P for d in move}
    now, out = {d: look.count(d) / P for d in move}, []
    for _ in range(80):
        out.append(CAP + log2(sum(w * last[d] for d, w in now.items())))
        now = {x: sum(w * move[d].get(x, 0) for d, w in now.items()) for x in move}
    return out


need = lambda o, goal: next((k + 1 for k, x in enumerate(o) if x <= goal), None)
o = chain(noise)
print("the gap of the two noises as a Markov chain, with Graupel's maps as the last look-up: %.2f bits a layer; %d look-ups bring the count to 1 and %d to 2^-128" % (o[-2] - o[-1], need(o, 0), need(o, -128)))
rate, start = log2(P / (4 * b)), edges + log2(sum(map(abs, noise)) / P**2)
assert all(x <= start - k * rate + 1e-9 for k, x in enumerate(o))
print("by hand, a rising look-up shrinks the mean gap by 4B/q, or %.2f bits: %d and %d look-ups" % (rate, 1 + ceil(start / rate), 1 + ceil((start + 128) / rate)))
odd = chain([noise[y * 100 % P] for y in range(P)])
assert not all(x <= start - k * rate + 1e-9 for k, x in enumerate(odd))
print("control, the same values in the order of 100y: %.2f bit a layer, under the rule for a rising look-up as it must be" % (odd[-2] - odd[-1]))

print("== the Renyi step inside the forgery game")
loss = lambda a, lam, x, F: (lam + 2 * x / log(2) * sum(y**(1 - a) - 1 for y in F)) / a  # x is edges over q, and F(j) = Pr[e <= j]
F = [below(chi, j) for j in range(60)]
for lam in (128, 192):
    for name, orders in (("any order", [1 + i / 100 for i in range(1, 9000)]), ("whole orders", range(2, 90))):
        best = [min((loss(a, lam, 2**(edges - k * log2(P)), F), a) for a in orders) for k in (9, 10, 11)]
        print("lambda = %d, q = 769^9, 769^10, 769^11, %s: loss %s bits, at orders %s" % (lam, name, ", ".join("%.1f" % x for x, _ in best), ", ".join("%.1f" % a for _, a in best)))
q, small = 4099, mass(3.2, 12)
f, F = [(32 * y + q) // (2 * q) % 16 for y in range(q)], [below(small, j) for j in range(13)]
stay = sorted(sum(m for x, m in small.items() if f[(y + x) % q] == f[y]) for y in range(q))
events = [(k / q, sum(stay[:k]) / q) for k in range(1, q + 1)]         # the k points that stay least, in the true game and in the noisy one
for a in (2, 9):
    moment, term = sum(x**(1 - a) for x in stay) / q, lambda n: 1 + loss(a, 0, n / q, F) * a * log(2)
    holds = lambda n: all(log2(x) <= log2(y) + loss(a, -log2(y), n / q, F) + 1e-12 for x, y in events)
    assert abs(moment - term(16)) < 1e-9 and abs(moment - term(8)) > 1e-3 and holds(16) and not holds(0)
    print("modulo 4,099 on 16 cells, order %d: the moment is %.6f by enumeration and by the formula, and the bound holds on the worst events; "
          "controls, half of the edges or none, break as they must" % (a, moment))

print("== renewed seeds")
print("(1 + 2Bp/q)^m at q/p = 16, B = 1 and the %d samples of a row in one block: 2^%.0f" % (8 * SLOTS // ROWS, 8 * SLOTS / ROWS * log2(1 + 2 / 16)))
