"""Numbers in proofs/pingo-helpers-committees.md: types of lists, constants of the steps, what long-term seeds open, and the terms of the bounds.

Run: python3 helped_committees.py   (a few seconds)

The terms are those of helped_quantum.py, pingo_dealt_quantum.py and security/second-committees-pingo-quantum.py, at the counts
for many lists. Controls return the figures that these scripts print for one list.
"""
import sys
from itertools import combinations
from math import ceil, comb, cosh, log, log2, pi, sinh, sqrt

from _helped_rows import ROWS, key, name

two, D0, P3 = (lambda e: 2.0**e), 2.0**-512, float(2**80 - 93)**3
up = lambda x: ceil(10 * x - 1e-6) / 10
show = lambda x: "void" if x >= 1 else f"{up(log2(x)):.1f}"
failed = []
need = lambda ok, what: failed.extend([] if ok else [what])


def levels(r):
    """The levels that a description can give: by the largest team, or by a from 1 to 6 on dealt masks."""
    kind, t, n, f, a = r[:5]
    if "d" in r[10]:
        return range(2, 8)
    return range(t - f, n - a + 2) if kind == "teams" else [max(key(r)[5], t - f)]


FAMILY = {"seeds, Gaussian": [r for r in ROWS if "o" in r[10] and r[0] != "stock"], "seeds, stock": [r for r in ROWS if "o" in r[10] and r[0] == "stock"],
          "dealt": [r for r in ROWS if "d" in r[10]]}
print("1. Family | parameter sets; types; log2 of types | most lines | most listed groups | most groups whose seed one key reads | log2 of C(N, f) | log2 of the sum over j <= f")
for what, rows in FAMILY.items():
    types = [(r, g) for r in rows for g in levels(r)]
    sizes = lambda r, g: range(1, g + 1) if "d" in r[10] else (1, 2, r[1] - r[3])
    read = max(sum(comb(r[2], k) for k in sizes(r, g)) for r, g in types)
    exact, every = [log2(comb(r[2], r[3])) for r in rows], [log2(sum(comb(r[2], j) for j in range(r[3] + 1))) for r in rows]
    print(f"   {what} | {len(rows)}; {len(types)}; {log2(len(types)):.1f} | {max(r[2] for r in rows)} | {max(comb(r[2], g) for r, g in types):,} | {read:,} | {min(exact):.1f} to {max(exact):.1f} | {min(every):.1f} to {max(every):.1f}")
    need(all(2 <= g <= r[2] - r[3] for r, g in types) and read < 2**21, f"the levels of {what}")
need([len(x) for x in FAMILY.values()] == [16, 4, 2] and max(r[2] for r in ROWS) == 25, "the parameter sets")
listed, classes = max(comb(r[2], g) for rows in FAMILY.values() for r in rows for g in levels(r)), sum(comb(25, k) for k in range(1, 10))
equal = 2 * log2(listed) - 257, log2(classes) - 257
print(f"   equal strings, log2 of the factor on the square of the cap: any two dealt seeds {equal[0]:.1f}; two seeds in the class of one group of up to nine parties {equal[1]:.1f}")
room = log2(two(equal[0]) + two(equal[1]) + two(128 - 385))
print(f"   their sum, with equal bytes of two among 2^64 runs of Name: {up(room):.1f}")
need(room < -212 < equal[0] + 1, "equal strings")
print(f"   64 bytes of an input hold two notes or two parts of a toss: {log2(2 * 99) - 256:.1f} and {1 - 256}, against 1/p^3 = {-log2(P3):.1f}")
need(2 * 99 * two(-256) < 1 / P3, "level 5 by fields")
new = two(-320) + two(-424) + two(-1000)
print(f"   Name, short streams and the table for Matrix, for each call: under 2^-319.9: {new * (1 + two(-60)) < two(-319.9)}")
need(new * (1 + two(-60)) < two(-319.9), "the terms of the form")


def dealers(n, g):
    return [(set(s), s[m % g]) for m, s in enumerate(combinations(range(n), g))]


def opened(groups, stores, seeds):
    """Whether stores, and long-term seeds with a recording of round 1, give all seeds of a key. A long-term seed opens what others dealt to its party."""
    return all(s & stores or (s & seeds) - {d} for s, d in groups)


def short(n):
    """How many sets X of f + 1 long-term seeds open all. A group meets X in one member x only if it is x with all parties outside X, and X fails if x deals there."""
    dealer = {frozenset(s): d for s, d in dealers(n, n // 2 + 1)}
    return sum(all(dealer[frozenset(range(n)) - x | {i}] != i for i in x) for x in dealer)


print("2. N = 2f + 1, level f + 1. N | f stores and one long-term seed give all seeds | f + 1 long-term seeds alone | f + 2 alone | control: f stores alone")
for n in (5, 7, 9, 11):
    f = n // 2
    groups = dealers(n, f + 1)
    beside = [opened(groups, set(c), {x}) for c in combinations(range(n), f) for x in range(n) if x not in c]
    alone = [[opened(groups, set(), set(x)) for x in combinations(range(n), k)] for k in (f + 1, f + 2)]
    none = [opened(groups, set(c), set()) for c in combinations(range(n), f)]
    print(f"   {n} | {sum(beside):,} of {len(beside):,} | {sum(alone[0])} of {len(alone[0])} | {sum(alone[1])} of {len(alone[1])} | {sum(none)} of {len(none)}")
    need(sum(beside) * (f + 1) == f * len(beside) and all(alone[1]) and not any(none), f"seeds among {n}")
    need(sum(alone[0]) == short(n), f"the count by dealers among {n}")
print("   f + 1 long-term seeds alone, by dealers:", "; ".join(f"{short(n):,} of {comb(n, n // 2 + 1):,} among {n}" for n in (13, 17)))
need(all(short(n) > 0 for n in {r[2] for r in ROWS if "o" in r[10] and r[1] == r[2]}), "some sets of f + 1 seeds")
full = [r for rows in list(FAMILY.values())[:2] for r in rows if list(levels(r)) == [r[2] - r[3]]]
print(f"   parameter sets on seeds whose level is N - f: {len(full)}, all with N = T: {all(r[1] == r[2] for r in full)}")
need(len(full) == 17 and all(r[1] == r[2] for r in full), "the level N - f")

print("3. Classical queries, log2 for each call, beside 2^64 runs on other lists, with no cap v. Seeds; cap on runs | slots | paid once; with ML-KEM as a search | R times the terms of one key: seeds; dealt | R times the search among challenges")
once = lambda seeds, runs: 3 * seeds * two(-256) + two(-255) + (seeds + runs) * D0 + two(-319.9)
for seeds, r in ((25, 1), (2**10, 2**10), (2**20, 2**20)):
    slots = seeds * 24 * r
    print(f"   {seeds}; 2^{log2(r):.0f} | {log2(slots):.1f} | {show(once(seeds, two(64)))}; {show(once(seeds, two(64)) + slots * two(-256))} | {show(r * two(-250.6))}; {show(r * two(-222.8))} | {log2(r) - 225.35:.1f}")
need(show(once(25, 25 * two(64))) == "-249.7", "the control for one list")
print(f"   ML-KEM as a search passes R times the search among challenges from 2^{256 - 225.35 - log2(24):.1f} seeds on")
free = lambda seeds, r, rd: seeds * 24 * r * two(-174) + seeds * (24 * r)**2 * two(-256) + seeds * (rd * rd * two(-256) + 3 * two(17 - 256) * rd + two(-254)) + two(128 - 257) + (seeds + rd)**2 * two(-511) + rd * rd * two(-384)
print(f"   terms paid once that read no call, at 2^64 runs and rounds: {[show(free(s, r, two(64))) for s, r in ((25, 1), (2**10, 2**10), (2**20, 2**20))]}")


def bound(form, d, seeds, r, runs, priced=0, guess=0, load=0, size=25, f=8, active=12):
    """All terms in queries at Q = 2^128 and n = 2^104, with the advantages of the core and the terms that read no call at zero.
    priced: 1 for the tries of the signer, 2 for ML-KEM as a search too; guess: the factor under adaptive corruption; load: 8 on an open key."""
    q, n, qn, qa, qs, qp = two(128), two(104), two(64), two(72), two(64), two(62)
    s, u, slots, strings = q + n, d * q * two(-256), seeds * (size - 1) * r, seeds + runs
    search = (sqrt(n) + 2 * sqrt(d * q))**2

    def chain(eps, w, nu=1):
        a = 2 * sqrt(d * q) * (sqrt(eps) + sqrt((w * nu + 2) * s * D0)) + n * sqrt((nu + 1) * s * D0)
        return (a + sqrt(n * eps + 2 * a * sqrt(n * eps)))**2
    ell = 29 * f * qa if form == "dealt" else 4 * f * qa + 2 * f
    ext, bind = 8 * s * sqrt(ell * D0), (pi * sqrt(2 * d * q) + 2 * sqrt(2) * n)**2 * (s + ell) * D0
    x1 = 2 * sqrt(2 * r * u) + 2 * sqrt(d * q * n * D0) + 2 * sqrt(r * u)
    small = r * search * D0 + n * n * two(-509) + 48 * runs * two(-256) + r * r * two(-212)
    if form == "dealt":
        outer = x1 + 2 * sqrt(u) + 2 * sqrt(d * q / P3) + 2 * pi * sqrt(6 * f * s * D0) * (2 * sqrt(f * d * q) + f * n)
        put = sqrt(s * two(-256)) + sqrt(s * qn * D0)
        inner = 2 * sqrt(s * (9 * qs + 20 * qp) * active / P3 / P3) + ext**2
        small += (4 * r + 1) * n * two(-256) + n / P3 + chain(5.0**-96, 2**10, 2**20) + chain(two(-239.9), 2**10, 2**20)
    else:
        outer = x1 + 2 * sqrt(max(d * q / two(255), load * u)) + 2 * pi * sqrt(3 * s * D0) * (sqrt(d * q) + n)
        put = sqrt(s * two(-256)) + sqrt(2 * s * D0) + sqrt(s * qn * D0)
        inner = chain(14 * two(-256), 47) + chain(two(-254), 5) + 2 * sqrt(9 * s * qs * active * two(-508)) + ext**2 + (r * two(-235) if guess else 0)
        small += (4 * r + max(3, load)) * n * two(-256)
    w = (sqrt(small + r * (sqrt(inner + bind + put**2) + ext + put)**2) + outer)**2
    seed = 2 * (2 * sqrt(d * q * strings * D0) + sqrt((n + strings) * strings * D0))**2
    kem = slots * 4 * u if priced > 1 else 0
    beside = 4 * (2 * sqrt(2 * d * q) + sqrt(n))**2 * s * D0 + slots * slots * two(-256) + search * two(-424) + (3 * seeds * search * two(-256) if priced else 0)
    if not guess:
        return seed + beside + kem + w
    mu, ln = 1 / (two(256) - n), log(d)
    c = 1 + min(j * sinh(ln / (2 * j)) / sqrt(cosh(ln / (2 * j))) for j in range(1, 60))
    a = 2 * q * mu * (1 + kem) / (1 - 8 * d * q * mu)
    beside += (2 * sqrt(d * a) + sqrt(2 * n * mu * (1 + kem + 4 * d * a)))**2
    return (sqrt(beside + kem + (sqrt(guess * w) + c * sqrt(kem) + 4 * sqrt(d * a))**2) + sqrt(6 * seed))**2


dealt = dict(f=12, active=25)
print("4. Controls: one list of 25 and one run at depth 2^64")
found = [show(bound("seeds", two(64), 25, 1, 25, p, load=x)) for x in (0, 8) for p in (0, 1, 2)] + [show(bound("dealt", two(k), 25, 1, 25, **dealt)) for k in (32, 64)]
print("   closed and open keys on twelve teams: all, with tries, with ML-KEM; dealt masks at 2^32 and 2^64:", found)
need(found == ["-55.9", "-54.8", "-52.4", "-55.5", "-54.6", "-52.4", "-60.8", "-28.8"], "the figures for one list")
need(show(bound("seeds", two(64), 50, 1, 25, 2)) != "-52.4", "twice the seeds must show in the priced figure")
nf = {"seeds": sum(comb(25, j) for j in range(9)), "dealt": sum(comb(25, j) for j in range(13))}
print("5. Quantum queries, beside 2^64 runs on other lists, with no cap v. Seeds; cap on runs; depth | open keys on twelve teams, static: all; priced | adaptive | dealt masks, static | adaptive | R times the search among challenges, at 4DQ 2^-225.35; times 2^20.8; times 2^24")
for seeds, r in ((25, 1), (2**10, 2**10), (2**20, 2**20)):
    for ld in (32, 64):
        cells = ["; ".join(show(bound(form, two(ld), seeds, r, two(64), p, g, **more)) for p in (0, 2))
                 for form, more in (("seeds", dict(load=8)), ("dealt", dealt)) for g in (0, nf[form])]
        core = r * 4 * two(ld + 128 - 225.35)
        print(f"   {seeds}; 2^{log2(r):.0f}; 2^{ld} | " + " | ".join(cells) + f" | {show(core)}; {show(core * nf['seeds'])}; {show(core * nf['dealt'])}")
print("6. One list, priced: the guess as a black box; by the split after ML-KEM. Depth | open key on twelve teams | 3 of 5 | dealt masks")
for ld in (32, 64):
    five = dict(size=5, f=2, active=3)
    both = [(g * bound(form, two(ld), n, 1, n, 2, **more), bound(form, two(ld), n, 1, n, 2, g, **more))
            for form, n, g, more in (("seeds", 25, nf["seeds"], dict(load=8)), ("seeds", 5, 16, five), ("dealt", 25, nf["dealt"], dealt))]
    print(f"   2^{ld} | " + " | ".join(f"{show(x)}; {show(y)}" for x, y in both))
print("failed: " + ", ".join(failed) if failed else "all checks and controls hold")
sys.exit(bool(failed))
