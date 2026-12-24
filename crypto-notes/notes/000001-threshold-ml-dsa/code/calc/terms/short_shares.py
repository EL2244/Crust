#!/usr/bin/env python3
"""Packing bounds for one share each, and terms of the chain proofs.

Run: python3 code/calc/terms/short_shares.py

Pages: ideas/walls/short-shares.md, proofs/lower-bounds/short-shares.md, specs/signs-on-lines.md,
proofs/simplex-lists.md, proofs/simplex-prepared.md, proofs/simplex-progress.md.
Each line ends with the figure of the page, and the script stops if one is not met.
"""
from decimal import ROUND_CEILING, Context
from fractions import Fraction as Q
from math import comb, floor, log2, pi


def show(label, value, page, met):
    print(f"  {label}: {value}; page: {page}")
    assert met, label


print("proofs/lower-bounds/short-shares.md, section 5, and ideas/walls/short-shares.md: least variance factor, rounded down")
down = lambda x, places: f"{floor(x * 10**places) / 10**places:,.{places}f}"
for t, n, real_page, complex_page in ((2, 3, None, None), (3, 5, "1.94", None), (7, 10, "4.43", None),
                                      (17, 25, "34.4", "8.5"), (67, 100, "1,455", "102")):
    m = n - t + 2
    first = Q(t * (n - t + 1), n)
    for name, factor, page in (("real", t * m**3 / (2 * pi**2 * n), real_page), ("complex", Q(t * m**2, 8 * n), complex_page)):
        places = len(page.partition(".")[2]) if page else 2
        met = factor > first and down(factor, places) == page if page else factor < first
        show(f"{t} of {n}, Theorem 8 {float(first):.2f}, packing with {name} weights", down(factor, 2), page or "under Theorem 8", met)

print("specs/signs-on-lines.md, packed batch: the audit in the range of Lemma 1 of proofs/moulin-forms-steps.md")
slots, block, f = 16, 240, 63  # the cap on slots and the largest K_B of the page; f of the lemma
audited = slots * block // 4
show("K_a (2f + 1)", f"{audited} * {2 * f + 1} = {audited * (2 * f + 1):,}", "960 * 127, range 155,000",
     audited == 960 and audited * (2 * f + 1) <= 155_000)

print("proofs/simplex-lists.md, after Theorem 6: Table 1 of proofs/aggregate.md at 2^15 terms of 100 keys, bits")
u = log2(2**15 * 100)
forgery = 181.0  # margins/tables.out, Yardstick, core
for label, bits, page in (("forgery", forgery - u, "159.4"),
                          ("forgery, unregistered keys, W = 1,008", forgery - u - log2(1008), "149.4"),
                          ("inner game at the ideal bound", 218 - u, "196.4"),
                          ("advice on starting states", (496.1 - u) / 3, "158.2")):
    show(label, f"{bits:.1f}", page + ", above 128.5", f"{bits:.1f}" == page and bits > 128.5)
each, once = -82.8, -49.6  # aggregate/reduction-costs.out, part 6, two layers at 2^64
show("log2 of the part that honest work sets, over all keys", f"{each + u:.1f}", "about -61, under -49.6",
     round(each + u) == -61 and each + u < once)

print("proofs/simplex-prepared.md, table after Proposition 4: an epoch misses, rounded up, the same with the bias of the draw")
TERMS = 400
up = lambda x: f"{Context(2, ROUND_CEILING).divide(x.numerator, x.denominator):.1e}"


def few(n, f, most):
    """gamma(j) for leaders corrupted once named: j uniform draws from n voters take at most f values."""
    seen, out = [1] + [0] * f, [Q(1)]
    for j in range(1, most + 1):
        seen = [seen[d] * d + (seen[d - 1] * (n - d + 1) if d else 0) for d in range(f + 1)]
        out.append(Q(sum(seen), n**j))
    return out


def miss(n, margin, late):
    """Both bounds of Proposition 4 over all stages, for a = 2, b = 3 and w = 1,000, with a bound on the tail of the sum."""
    f = (n - 1) // 3
    p, stages, x = Q(f, n), 22 + 24 * (f + 1), margin + 1
    if not late:
        return stages * (x + 1) * p**x / (1 - p) ** 2 + (stages * 1000 + 1) * p**margin
    run = few(n, f, x + TERMS + f)
    star = lambda j: sum(run[j + t] / (1 - p) ** t for t in range(f + 1))
    tail = 2 * comb(n, f) * (TERMS + 1) * p ** (x + TERMS) / (1 - p) ** 2  # gamma*(j) < 2 C(n, f) p^j, since p < 1/3
    first = sum((d + 1) * star(x + d) for d in range(TERMS)) + tail
    return (stages + f) * (x + 1) * first + (stages * 1000 + 1 + f) * run[margin]


# The bias multiplies gamma(j) by at most (1 + 2^-121)^j, under 1 + 2^-100 for all terms that count.
assert Q(1, 128) + Q(1, 2**128) <= (1 + Q(1, 2**121)) / 128 and (1 + Q(1, 2**121)) ** 1000 < 1 + Q(1, 2**100)
for n, margin, fixed, named in ((25, 15, "9.1e-3", None), (25, 25, "1.1e-7", "8.6e-2"), (25, 35, "1.2e-12", "1.3e-6"),
                                (100, 40, "5e-14", None), (100, 70, "2e-28", "5e-4"), (100, 90, "4.2e-38", "1.4e-12")):
    for name, late, page in (("fixed ahead", False, fixed), ("corrupted once named", True, named)):
        bound = miss(n, margin, late)
        biased = bound * (1 + Q(1, 2**100))
        met = up(biased) == up(bound) and Q(page) * 4 / 5 < biased <= Q(page) if page else bound >= 1
        show(f"N = {n}, w/2 - b = {margin}, {name}", up(bound) if bound < 1 else "above 1", page or "no bound", met)

print("proofs/simplex-progress.md, Runs: calls of Sign that run out of attempts")
signs = 0.0629  # least chance that an attempt signs, proofs/gyre-joins.md, section 4
calls = log2(25 * 2 * 10 * 10 * 365.25 * 86_400)
show("log2 of first calls, 25 members, ten years", f"{calls:.1f}", "under 38", calls < 38)
for attempts, one, term in ((814, -76, -38), (1000, -93, -55)):
    bits = attempts * log2(1 - signs)
    show(f"{attempts} attempts, log2 for one call and for all", f"{bits:.1f}, {bits + calls:.1f}", f"under {one}, under {term}",
         bits < one and 38 + one <= term)
