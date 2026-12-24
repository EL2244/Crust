#!/usr/bin/env python3
"""Round errors of Theorem 4 for the shapes of Section 8, with and without slack, and the sizes that they lead to."""
import sys
from itertools import count
from math import ceil, isqrt, log2, sqrt

sys.dont_write_bytecode = True
from shapes import P1, P2, PD, REGISTRY, fits, wide

LANES = 4  # an upper bound on the multiplication lanes Ln; these rounds never bind
STEPS = sorted({int(1.02**i) - 1 for i in range(450)})  # thresholds tried above the Johnson bound


def heavy(d, t, s, binary):
    """Tree positions that cover more than s leaves, in t strata of 2^d leaves."""
    total, size, triples = 0, 1, 0 if binary else d // 3
    for _ in range(triples):  # eight children go under three nodes, and those under one
        total += 2**d // (8 * size) * sum(c * size > s for c in (3, 3, 2, 8))
        size *= 8
    for _ in range(d - 3 * triples):  # binary nodes
        size *= 2
        total += 2**d // size * (size > s)
    return t * total


def errors(shape, cap):
    """Bits of eps and eps0 for each level at the best thresholds a tried, with at most cap heavy positions."""
    q, nb, words, binary = 2.0**(64 * shape.f.e), shape.nb, shape.f.w, shape.binary
    lv = [dict(K=k + (shape.hiding and i == 0), d=d, t=t, g=g, n=t << d, m=shape.m[i])
          for i, (k, d, t, g) in enumerate(shape.levels)]
    for v in lv:
        v["D"] = shape.nfin * 2**(v["m"] - shape.m[-1]) - 1
        v["s"] = next(s for s in count(1) if heavy(v["d"], v["t"], s, binary) <= cap) if cap else 0
        assert heavy(v["d"], v["t"], v["s"], binary) * v["s"] <= 2 * v["n"]

    def L(v, b):
        return v["n"] * (b - v["D"]) // (b * b - v["n"] * v["D"])

    def B(v, b):  # correlated agreement, at the least multiplicity that b allows
        assert b * b > v["n"] * v["D"] and v["D"] <= v["n"] - 2
        M = max(3, ceil(1 / (2 * (b / sqrt(v["n"] * v["D"]) - 1))))
        return 8 / 3 * v["n"]**2 * (M + 0.5)**3 / v["D"]

    def level(i, a, chi):
        v = lv[i]
        n, t, s = v["n"], v["t"], v["s"]
        here = L(v, a + chi * s)
        after = L(lv[i + 1], lv[i + 1]["a"] + chi * lv[i + 1]["s"]) if i + 1 < len(lv) else 1
        if i == 0:
            first = here * max(2**31, (LANES + 2) * 2**(nb + words - 6)) / q
        else:
            first = here * (here - 1) / 2 * lv[i - 1]["D"] / q
        b = a + (1 + chi) * s
        folds = (B(v, b) + 2 * L(v, b)) / q
        b = a + (v["K"] + 1) * s
        assert a - v["D"] > (v["K"] - 1) * s and b <= n
        if chi:
            query = ((b - 1) / n)**t + (t + 1) * after / q
        else:
            query = after * (((b - 1) / (n - 2**v["d"]))**(t - 1) + (t + 1) / q)
        return max(first, folds, query / 2**v["g"])

    for i in reversed(range(len(lv))):
        least = isqrt(lv[i]["n"] * lv[i]["D"]) + (16 if cap else 1)  # shorter lists help eps0
        lv[i]["a"] = min((least + x for x in STEPS), key=lambda a: level(i, a, 1))
    bits = [[-log2(level(i, v["a"], chi)) for i, v in enumerate(lv)] for chi in (1, 0)]
    return bits + [max(heavy(v["d"], v["t"], v["s"], binary) for v in lv)]


def retune(shape, fmt, target, cap):
    """Keep every k, d and g, and take the least numbers of strata that meet the target, from the last level up."""
    levels = list(shape.levels)
    for i in reversed(range(len(levels))):
        k, d, t0, g = levels[i]
        for t in count(t0 * 3 // 4):
            levels[i] = (k, d, t, g)
            if errors(shape.with_levels(levels, fmt), cap)[0][i] >= target:
                break
    return shape.with_levels(levels, fmt)


def span(values, digits=0):
    return f"{min(values):.{digits}f} to {max(values):.{digits}f}"


CAP, NU = 2**14, 59  # heavy positions; coordinates of an accumulator's point at P2 and PD
WIDE = [retune(s, wide("wide PD", 45, 4), 197, 0) for s in PD]

if __name__ == "__main__":
    for shapes in (P1, P2, PD, WIDE):
        slack = shapes in (P1, PD)  # P2 uses only the sequential bound
        print(f"{shapes[0].f.name:16} no slack" + "   2^14 heavy positions: eps, eps0, cost, log2 m" * slack)
        for s in shapes:
            plain, line = min(errors(s, 0)[0]), ""
            if slack:
                eps, eps0, hv = errors(s, CAP)
                N, _, h = s.positions()
                m = min(N, s.calls() + hv) + 2 * h
                line = f"   {min(eps):8.3f} {min(eps0):8.2f} {plain - min(eps):6.2f} {log2(m):6.2f}"
            print(f"  {s.name:14} {plain:8.3f}{line}")
    worst = min(REGISTRY, key=lambda s: min(errors(s, 0)[0]))
    print(f"Least over all {len(REGISTRY)} shapes of the prototype: {min(errors(worst, 0)[0]):.3f} ({worst.name})")

    print("\nWide PD: levels, calls, h_t, h, log2 N")
    for s in WIDE:
        N, ht, h = s.positions()
        print(f"  {s.name:14} {str(s.levels):58} {s.calls():5} {ht:4} {h:4} {log2(N):6.2f}")

    print("\nkB               P2      PD wide PD")
    for row in zip(P2, PD, WIDE):
        print(f"  {row[0].name:14}" + "".join(f"{s.size() / 1e3:7.1f} " for s in row))
    for name, shapes in (("PD", PD), ("wide PD", WIDE)):
        print(f"  {name} against P2: {span([100 * a.size() / b.size() for a, b in zip(shapes, P2)], 1)} %")
    more = [retune(s, wide("", 43, 4), 193.2, CAP) for s in PD]
    print("  43 bytes and 2^-193.2, with slack, against PD:",
          span([100 * (a.size() / b.size() - 1) for a, b in zip(more, PD)], 1), "% more;",
          f"least eps0 {min(min(errors(s, CAP)[1]) for s in more):.1f},"
          f" largest log2 N {max(log2(s.positions()[0]) for s in more):.2f}")
    for digest, target in ((42, 177.7), (41, 177.2)):
        s = retune(PD[5], wide("", digest, 4), target, CAP)
        print(f"  final proof at {digest} bytes and 2^-{target}, with slack: {s.levels},"
              f" {s.size() / 1e3:.1f} kB, eps0 {min(errors(s, CAP)[1]):.1f}")

    print("\nFraction used of a parent's calls, constraints and spare words")
    for shapes in (P2, PD, WIDE):
        w12, w13, pair, m8, m16, final, deep = shapes
        print(" ", w12.f.name)
        cases = [(m8, 8, s) for s in shapes if s is not m16 or m16.levels != m8.levels]
        cases += [(m16, 16, w12), (m16, 16, w13), (pair, 2, w12), (pair, 2, w13), (pair, 1, m8), (pair, 1, m16),
                  (final, 1, pair), (deep, 1, pair)]
        for parent, k, child in cases:
            used = fits(parent, [child] * k, NU)
            print(f"    {parent.name:12} {k:2} x {child.name:14}" + "".join(f"{x:6.2f}" for x in used)
                  + "  too large" * (max(used) > 1))
