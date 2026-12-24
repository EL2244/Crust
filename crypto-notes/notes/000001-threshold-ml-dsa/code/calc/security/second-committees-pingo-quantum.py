"""Pingo beside second committees, against quantum queries (proofs/second-committees-pingo-glaze.md, section 3): constants of the proof and the terms of the bounds.

Run: python3 second-committees-pingo-quantum.py   (a second)
"""
from itertools import combinations
from math import ceil, comb, cosh, log, log2, pi, sinh, sqrt

two, D0 = lambda e: 2.0**e, 2.0**-512
up = lambda x: ceil(10 * x - 1e-6) / 10
SETS = [(5, 5, 2, 3), (5, 7, 2, 3), (5, 7, 2, 5), (5, 9, 2, 3), (7, 10, 3, 4), (7, 10, 3, 7), (9, 13, 4, 7), (9, 13, 4, 9), (13, 19, 6, 13), (17, 25, 8, 17)]  # T, N, f, T'

print("1. Constants")
holders = lambda p: p[1] - p[3] + 1
seeds_under = lambda p, k: comb(p[1] - k, holders(p) - k)


def meet(a, b):
    """An upper bound on the pairs of classes of dealt seeds, one of each parameter set, that share a field of an input under root."""
    if a == b:
        return comb(a[1], holders(a))
    sizes = [k for k in range(1, min(holders(a), holders(b)) + 1) if seeds_under(a, k) == seeds_under(b, k)]
    return sum(comb(min(a[1], b[1]), k) * seeds_under(a, k) for k in sizes)


own, cross = max(meet(a, a) for a in SETS), max(meet(a, b) for a, b in combinations(SETS, 2))
print("   classes of dealt seeds: most in one parameter set", own, "; most pairs that meet across two sets", cross)
assert 0 < cross < own
groups = set()
for t, n, f, _ in SETS:
    groups |= {(n, k) for k in (1, 2, t - f)}
used = sum(max(comb(n, k) for n, j in groups if j == k) for k in {k for _, k in groups})
print("   groups whose seed signing reads, over all parameter sets, log2:", round(log2(used), 2))
equal = log2(own / 2) - 256, log2(used / 2) - 256
print("   equal strings, log2 of the factor on the square of the count: dealt seeds", round(equal[0], 2), "; seeds of groups", round(equal[1], 2))
assert max(equal) < -235.8 and log2(two(equal[0]) + two(equal[1])) < -233
one_key = max(n + comb(n, 2) + comb(n, t - f) for t, n, f, _ in SETS)
assert log2(one_key) - 256 < -235 < log2(4 * one_key) - 256
print("   a plain seed of one key equals a listed one, log2 for each number:", round(log2(one_key) - 256, 2))
near = log2(19) - 255
toss = max(log2(comb(t, f)) for t, n, f, _ in SETS) + near
block = max(log2(t * (f + 1) * (comb(t - 1, f) + comb(t, f) + comb(t, 2)) + a * 19 * comb(t - 1, f)) for t, n, f, a in SETS) + near
print("   hidden pieces made uniform, log2: for a label of the toss", round(toss, 2), "; for a layer of a block", round(block, 2))
assert toss < -236 and block < -227
print("   two points under coin with one name and one value g of 4,096 bits, over all names, log2:", round(512 + log2(25) + 2 * 513 - 4096))
assert 512 + log2(25) + 2 * 513 - 4096 < -1000 < 512 + log2(25) + 2 * 513 - 2048


def bound(part, d, seeds, r0, runs, priced, m=1, hit=0, r=None, size=25, f=8, active=17):
    """All terms in queries at Q = 2^128 and n = 2^104, with the advantages of the core and the terms that read no call at zero.
    part: plain or reset, static; guess-plain or guess-reset, by the split on places; late, the default form with no guess."""
    q, n, qn, qa, qs, ql = two(128), two(104), two(64), two(72), two(64), two(80)
    s, u, r = q + n, d * q * two(-256), r or r0
    adaptive, reset = part not in ("plain", "reset"), part != "plain" and part != "guess-plain"
    slots, ell, strings = seeds * (size - 1) * r0, 4 * f * qa + 2 * f, seeds + runs

    def chain(eps, w):
        a = 2 * sqrt(d * q) * (sqrt(eps) + sqrt((w + 2) * s * D0)) + n * sqrt(2 * s * D0)
        return (a + sqrt(n * eps + 2 * a * sqrt(n * eps)))**2
    outer = 2 * sqrt(2 * r0 * u) + 2 * sqrt(d * q * n * D0) + 2 * sqrt(r * u) + 2 * sqrt(m * d * q / two(255)) + 2 * pi * sqrt(3 * s * D0) * (sqrt(d * q) + n)
    ext, put = 8 * s * sqrt(ell * D0), sqrt(s * two(-256)) + sqrt(2 * s * D0) + sqrt(s * (qa if reset else qn) * D0)
    put += (sqrt(f * s * two(-256)) if adaptive else 0) + (sqrt(s * D0) if part == "late" else 0)
    inner = chain(14 * two(-256), 47) + chain(two(-254), 5) + 2 * sqrt(9 * s * qs * active * two(-508)) + ext**2 + (n * two(-256) if reset else 0)
    inner += (ell * D0 + r * two(-235)) if adaptive else 0
    y = (sqrt(inner + (pi * sqrt(2 * d * q) + 2 * sqrt(2) * n)**2 * (s + ell) * D0 + put**2) + ext + put)**2
    factor = {"late": 1.05 * sum(comb(hit, k) for k in range(f + 1)), "plain": 1, "reset": 1}.get(part, sum(comb(size, k) for k in range(f + 1)))
    search = (sqrt(n) + 2 * sqrt(d * q))**2 * D0
    if reset:
        small = (2 * r0 + 2 * r + 3 * m + 2) * n * two(-256) + max(r0, m, ql) * search + n * two(-247) + r * r * two(-235) + r * ql * ql * two(-385)
    else:
        small = (2 * r0 + 2 * r + 3) * n * two(-256) + r0 * search + 48 * runs * two(-256)
    small += n * n * two(-509) + r0 * r0 * two(-233)
    seed = 2 * (2 * sqrt(d * q * strings * D0) + sqrt((n + strings) * strings * D0))**2
    kem, beside = slots * (4 * u if priced else 0), 4 * (2 * sqrt(2 * d * q) + sqrt(n))**2 * s * D0 + slots * slots * two(-256)
    if adaptive:
        mu, ln = 1 / (two(256) - n), log(d)
        c = 1 + min(j * sinh(ln / (2 * j)) / sqrt(cosh(ln / (2 * j))) for j in range(1, 60))
        a = 2 * q * mu * (1 + kem) / (1 - 8 * d * q * mu)
        outer += c * sqrt(kem) + 4 * sqrt(d * a)
        beside += (2 * sqrt(d * a) + sqrt(2 * n * mu * (1 + kem + 4 * d * a)))**2
    rest = beside + kem + (sqrt(small + r * factor * y) + outer)**2
    return log2((sqrt(rest) + sqrt(6 * seed))**2 if adaptive else rest + seed)


print("2. Controls: one list of 25 and one run at depth 2^64 give the figures of the theorems for one list")
found = [up(bound(p, two(64), 25, 1, 25, x)) for p, x in (("plain", False), ("plain", True), ("reset", False), ("late", False), ("late", True))]
print("   static plain, priced; static bound; no guess, priced:", found)
assert found == [-55.9, -52.6, -55.9, -55.0, -43.8]
assert up(bound("late", two(64), 25, 1, 25, False, m=two(16), hit=8, r=25)) == -43.0
assert up(bound("plain", two(64), 50, 1, 25, True)) != -52.6, "twice the seeds must show in the priced figure"

guess = log2(sum(comb(25, k) for k in range(9)))
show = lambda x: "void" if x >= 0 else f"{up(x):.1f}"
print("3. 17 of 25 beside 2^64 runs on other lists, no reset. The guess of places takes", round(guess, 1), "bits")
print("   seeds, cap on runs, depth | log2 slots | static; priced | by the split; priced | no guess; priced | count times the search among challenges; the same times the guess")
for ls, lr in ((None, 0), (10, 10), (10, 20), (20, 20)):
    for ld in (32, 64):
        seeds = 25 if ls is None else 2**ls
        cells = [show(bound(p, two(ld), seeds, 2**lr, two(64), x)) for p in ("reset", "guess-reset", "late") for x in (False, True)]
        plain = [show(bound(p, two(ld), seeds, 2**lr, two(64), x)) for p in ("plain", "guess-plain") for x in (False, True)]
        assert plain == cells[:4], "the plain form has the same figures"
        core = lr + ld + 128 - 225
        print(f"   {seeds}, 2^{lr}, 2^{ld} | {log2(seeds * 24 * 2**lr):.1f} | {cells[0]}; {cells[1]} | {cells[2]}; {cells[3]} | {cells[4]}; {cells[5]} | {show(core)}; {show(core + guess)}")
print("4. One list: the guess as a black box multiplies the priced static bound. Depth | black box; by the split")
for ld in (32, 64):
    box, split = guess + bound("plain", two(ld), 25, 1, 25, True), bound("guess-plain", two(ld), 25, 1, 25, True)
    print(f"   2^{ld} | {up(box):.1f}; {up(split):.1f}")
    assert split < box
print("5. No guess, no cap on lists: log2 of the seeds from which the priced terms pass the count times the search among challenges, at a cap of 2^10 on runs")
for ld in (32, 64):
    first = next(k for k in range(50, 300) if bound("late", two(ld), two(k / 10), 2**10, two(64), True) > 10 + ld + 128 - 225)
    print(f"   2^{ld} | {first / 10:.1f}")
    assert 10 < first / 10 < 20
