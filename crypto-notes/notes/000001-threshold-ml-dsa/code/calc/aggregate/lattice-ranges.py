#!/usr/bin/env python3
"""Prices, ranges and levels of the lattice aggregate.

Run from code/calc/aggregate: python3 lattice-ranges.py
_lattice-parameters.jsonl and _lattice-192-parameters.jsonl hold the parameters at the two levels,
for all sets, forms and sizes.
Prices are classical core-SVP bits by margins/_coresvp.py, with a faster search over the same profiles. Where the identity
block has the wider bound, it is scaled down with the modulus. This is a reading of our own, and lattice-sis.py
prices these instances without it. Where the identity block has the narrower
bound, it is given the wider one, which can only lower a price. A solution meets all its bounds, so an instance
takes the highest of its readings. Tiers of trees also take the count of Wagner's generalized birthday algorithm
(Crypto 2002). Prices stop at 496 bits. Ranges and levels are rounded down, and errors up.
Bounds 1 and 2 are two counts of the extractor's reruns, as the parameter files give them: bound 1 has the smaller factor and so the better range, bound 2 the smaller error of a fold.
"""
import json
from importlib.util import module_from_spec, spec_from_file_location
from math import ceil, erf, floor, inf, log2, sqrt
from multiprocessing import Pool
from pathlib import Path

spec = spec_from_file_location("coresvp", Path(__file__).resolve().parent.parent / "margins" / "_coresvp.py")
cs = module_from_spec(spec)
spec.loader.exec_module(cs)
C, TOP, MLDSA = cs.EXPONENT["classical"], 1700, 181.0
PRINTED = {("standard", 0): [92, 92, 81, 76], ("tight", 0): [126, 126, 82, 76], ("wide", 0): [90, 89, 78, 75], ("wide", 1): [84, 83, 70, 66]}
down = lambda x: f"{floor(10 * x + 1e-9) / 10:.1f}"
up = lambda x: f"{ceil(10 * x - 1e-9) / 10:.1f}"


def euclidean(rows, cols, lq, bound):
    """The first vector is least at the widest lattice or just under the width k that a block touches, so two widths and a bisection serve."""
    if log2(bound) >= lq:
        return 0.0
    w, step = min(cols, 6 * rows + 4096), max(8, rows // 256)

    def ok(b):
        under = rows + step * ((ceil(sqrt(rows * lq / cs.log_delta(b))) - 1 - rows) // step)
        widths = [w] + ([under] if max(rows + step, b) <= under < w else [])
        return any(cs._profile_head(lq, rows, x, b)[0] <= log2(bound) for x in widths)

    lo, hi = cs.MIN_BLOCK - 1, min(w, TOP)
    if not ok(hi):
        return C * TOP
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if ok(mid) else (mid, hi)
    return C * hi


def largest(rows, cols, lq, bound):
    """At each width the cost falls steeply in the block size and then rises."""
    if log2(bound) >= lq - 1:
        return 0.0
    best, step, cols = C * TOP, max(8, rows // 256), min(cols, 6 * rows + 4096)
    for w in [cols] + list(range(rows + step, cols, step)):
        def cost(b):
            head, used = cs._profile_head(lq, rows, w, b)
            p = erf(bound / (2 ** head / sqrt(used) * sqrt(2)))
            return C * b + max(0.0, -used * log2(p) - cs.SIEVE_OUTPUT * b) if p > 0 else inf
        lo, hi = cs.MIN_BLOCK, min(w, int(best / C) + 1)
        if hi < lo or cost(hi) > best + 400:
            continue
        while hi - lo > 2:
            m1, m2 = lo + (hi - lo) // 3, hi - (hi - lo) // 3
            lo, hi = (lo, m2) if cost(m1) < cost(m2) else (m1, hi)
        best = min([best] + [cost(b) for b in range(lo, hi + 1)])
    return best


def wagner(rows, lq, cols, bound):
    """2^k lists of 2^(bits/(k+1)) entries. A column may serve r lists, each with entries up to bound/r."""
    bits, best = rows * lq, inf
    for k in range(1, 40):
        for r in (2 ** i for i in range(k + 1) if 2 ** i <= bound):
            if r * cols / 2 ** k * log2(2 * (bound // r) + 1) >= bits / (k + 1):
                best = min(best, k + bits / (k + 1))
    return best


def price(key):
    q, rows, width, bounds, scale = json.loads(key)
    lq, by, readings = log2(q), {}, []
    for block, norm, value in bounds:
        by.setdefault(norm, {})[block] = value
    for norm, v in by.items():
        if "digits" in v:
            readings.append(min(largest(rows, width, lq, v["digits"]), wagner(rows, lq, width, v["digits"])))
        elif "u" not in v:
            readings.append(euclidean(rows, width, lq - scale, v["u and scaled x"]))
        elif norm == "Euclidean":  # each scale 2^(j/4) gives a bound that a solution meets
            top = max(0, int(4 * log2(8 * v["x"] / v["u"])))
            readings.append(max(euclidean(rows, width, lq - j / 4, sqrt(v["u"] ** 2 + v["x"] ** 2 / 2 ** (j / 2))) for j in range(top + 1)))
        else:  # a pair of length B has entries up to 2 B / sqrt(3)
            u, x = (v[b] * (2 / sqrt(3) if norm == "Pair" else 1) for b in "ux")
            readings.append(largest(rows, width, lq - log2(max(1, x / u)), u if x >= u else max(u, x)))
    return key, max(readings)


def key(line, i):
    bounds = [(b["block"], b["norm"], b["value"]) for b in i["bounds"]]
    return json.dumps([line["modulus"], i["degree"] * i["rank"], i["width"], bounds, i["scale"]])


def sis_term(line, prices, theorem):
    """log2 of the sum of factor / 2^price over the instances of one size, and the largest term."""
    terms = [(i["log2_factor"][theorem] - prices[key(line, i)], i["name"], prices[key(line, i)]) for i in line["instances"]]
    return log2(sum(2.0 ** t[0] for t in terms)), max(terms)


def level(terms):
    """The largest log2 Q at which the sum of c Q^e stays under 1, for terms (log2 c, e)."""
    lo, hi = 0.0, 400.0
    while hi - lo > 1e-4:
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if sum(2.0 ** min(c + e * mid, 9) for c, e in terms) < 1 else (lo, mid)
    return lo


def main():
    lines = [json.loads(x) for c in ("lattice", "lattice-192") for x in open(Path(__file__).with_name(f"_{c}-parameters.jsonl"))]
    keys = sorted({key(x, i) for x in lines for i in x["instances"]})
    with Pool() as pool:
        prices = dict(pool.map(price, keys, 8))
    print(len(lines), "sizes and forms,", len(keys), "distinct instances")

    print("A. The faster search against margins/_coresvp.py")
    p, q = log2(17179869053), log2(8380417)
    for rows, cols, lq, bound, norm in ((1536, 3072, q, 724481, "linf"), (192, 5376, p, 31, "linf"), (896, 17152, 33, 955113, "l2"),
                                        (512, 27648, 47.75, 1079855, "l2")):
        fast, plain = (largest if norm == "linf" else euclidean)(rows, cols, lq, bound), cs.sis(rows, cols, lq, bound, norm, "classical")
        assert abs(fast - plain["lattice"]["bits"]) < 1e-6
        print(f"  {rows} by {cols}, {norm}: {fast:.1f}, equal")
    table = [largest(1024, 1049600, 28, 81880), largest(1024, 263168, 28, 106444), largest(768, 104192, 30, 26572),
             euclidean(1152, 52480, 24.27, 578170), largest(1024, 263168, p, 77786)]
    assert [round(x, 1) for x in table] == [205.3, 195.9, 191.8, 253.5, 263.7]
    print("  five more instances:", " ".join(f"{x:.1f}" for x in table))

    print("B. The worst size among lists of up to 1,024 and up to 65,536 keys")
    ranges = {}
    for name in ("standard", "tight", "wide"):
        for form in ("direct", "half"):
            own = [x for x in lines if x["set"] == name and x["form"].startswith(form)]
            least = min((prices[key(x, i)], i["name"]) for x in own for i in x["instances"])
            print(f"  {name}, {'full' if form == 'direct' else form} form: least price {least[0]:.1f} ({least[1]})")
            for theorem in (0, 1):
                cells = []
                for cap in (10, 16):
                    some = [x for x in own if x["log2_keys"] <= cap]
                    worst = max(sis_term(x, prices, theorem) for x in some)
                    star = max(x["log2_phi_star"][theorem] for x in some)
                    cells.append((max(x["log2_phi"][theorem][1] for x in some), star, -worst[0] / 2, (MLDSA - star) / 2, worst[1]))
                kappa = max(x["log2_kappa"][theorem] for x in own)
                ranges[name, form, theorem] = [floor(c[i]) for i in (2, 3) for c in cells]
                pair = lambda i: ", ".join(f"{c[i]:.2f}" if i < 2 else down(c[i]) for c in cells)
                print(f"    bound {1 + theorem}: Phi_2 {pair(0)}; Phi* {pair(1)}; kappa {up(kappa)}; against SIS {pair(2)};",
                      f"against ML-DSA-65 {pair(3)}")
                print(f"      the largest term at 65,536 keys: {cells[1][4][1]}, price {cells[1][4][2]:.1f}")
            if form == "direct":
                attacks = {"guessing a round": -max(x["log2_kappa"][1] for x in own), "SIS": least[0], "ML-DSA-65": MLDSA}
                print("    known attacks:", ", ".join(f"{k} {v:.1f}" for k, v in attacks.items()) + f"; the least {floor(min(attacks.values()))}")

    assert all(ranges[name, "direct", theorem] == row for (name, theorem), row in PRINTED.items())
    by_wagner = [v for k, v in prices.items() for q0, rows, width, bounds, _ in [json.loads(k)]
                 if bounds[0][0] == "digits" and v == wagner(rows, log2(q0), width, bounds[0][2])]
    print(f"  the ranges are as printed; Wagner's count sets {len(by_wagner)} prices, the least {min(by_wagner):.1f}")

    print("C. The form with a digest, tight set, at the worst size for each term")
    own = [x for x in lines if x["form"].startswith("with a digest")]
    ring = min(v["bits"] for v in cs.lwe(4096, p, [(sqrt(0.5), 4096), (1.0, 2 * 11114 * 4096)], "classical").values())
    slots, bias = log2(11114), log2(1.5)
    least = min((prices[key(x, i)], i["name"]) for x in own for i in x["instances"])
    kappa, phi = max(x["log2_kappa"][0] for x in own), max(x["log2_phi"][0][0] for x in own)
    sis = max(sis_term(x, prices, 0)[0] for x in own)
    print(f"  least price of SIS {least[0]:.1f} ({least[1]}); ring-LWE {ring:.1f}; Phi_1 {phi:.2f}; log2 of the slots {slots:.1f}")
    print(f"  rounds {down(-kappa)}; digests {down((256 - log2(3)) / 2)}; SIS {down(-sis / 2)}; ring-LWE {down((ring - phi - slots - 1) / 2)};",
          f"ML-DSA-65 at 2^14 keys {down(MLDSA - 14 - slots)}")
    whole = lambda x, u, s=0.0: level([(bias + x["log2_kappa"][0], 1), (bias + log2(3) - 384, 2), (bias + log2(6) - 257, 2),
                                       (bias + log2(1.04) + sis_term(x, prices, 0)[0] + s, 2),
                                       (bias + 1 + slots + x["log2_phi"][0][0] - ring, 2), (bias + u + slots - MLDSA, 1)])
    levels = {u: min(whole(x, u) for x in own) for u in (14, 28, 40)}
    print("  all terms, with the factors for biased entries:", "; ".join(f"{down(v)} at 2^{u} keys" for u, v in levels.items()))
    assert floor(min(levels.values())) == 125
    tight = [x for x in lines if x["set"] == "tight" and x["form"].startswith("direct")]
    star = lambda cap: max(x["log2_phi_star"][0] for x in tight if x["log2_keys"] <= cap)
    print("  with no digest, as many honest keys as the list holds:",
          "; ".join(f"{down((MLDSA - star(u) - u) / 2)} under a cap and {down((MLDSA - star(16) - u) / 2)} with none at 2^{u}" for u in (10, 14, 16)))

    print("D. Controls")
    x = next(x for x in lines if (x["set"], x["form"], x["log2_keys"], x["log2_slots"]) == ("tight", "direct", 10, 10))
    weak = dict(prices)
    for i in x["instances"]:
        if i["name"] == "level 3":
            q0, rows, width, bounds, scale = json.loads(key(x, i))
            weak[key(x, i)] = price(json.dumps([q0, rows, width, [(b, n, 4 * v) for b, n, v in bounds], scale]))[1]
    before, after = -sis_term(x, prices, 0)[0] / 2, -sis_term(x, weak, 0)[0] / 2
    assert after < 120 < before
    print(f"  bounds of level 3 four times as wide move the tight set's range from {down(before)} to {down(after)}, under the printed one")
    assert min(whole(x, 14, 20.0) for x in own) < 120
    print("  SIS prices 20 bits lower put the form with a digest under 120 bits")


if __name__ == "__main__":
    main()
