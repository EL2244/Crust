#!/usr/bin/env python3
"""ratios.py > results/ratios.txt: the ratios that README.md and chapters 1 to 8 and 15 quote, computed from the stored measurements.
A ratio is the time of the form named first divided by the time of the form named second."""
import csv, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
I, G, Z, Z5 = "ice-lake", "granite-rapids", "zen-4", "zen-5"
THREE = (I, G, Z)
rows = lambda path: list(csv.DictReader(open(os.path.join(HERE, path))))


def cell(file, core, column="ratio", **want):
    found = [r for r in rows(f"ablations/results/{core}/{file}.csv") if all(re.fullmatch(p, r[k]) for k, p in want.items()) and r["scenario"] in ("warm", "loop", "repeated")]
    return [float(r[column]) for r in found if r[column]]


def over(file, comparison, a, b, curves=("P-384", "P-521"), backends=(".*",), cores=THREE, **want):
    """the best of the forms a over the best of the forms b"""
    return [min(x) / min(y) for c in curves for k in backends for core in cores
            for x, y in [[cell(file, core, comparison=comparison, curve=c, backend=k, form=f, **want) for f in (a, b)]] if x and y]


def show(key, what, values, digits=3):
    values = list(values)
    if not values:
        sys.exit("ratios.py: no values for " + key)
    listed = " (" + ", ".join(f"{v:.{digits}f}" for v in values) + ")" if len(values) <= 12 else f" ({len(values)} values)"
    print(f"{key}: {what}: {min(values):.{digits}f} to {max(values):.{digits}f}{listed}")


P384, P521, BOTH = ("P-384",), ("P-521",), ("P-384", "P-521")
print("Order of values: curve, backend, then Ice Lake, Granite Rapids, Zen 4 (Zen 5). Warm calls or kernels in a loop.")
print("Ablation files give their own column ratio; calls of the benchmark are compared in time.\n")

print("# Doubling")
show("window-eight", "P-521 six-bit window, eight multiplications over seven (first family, second family)",
     over("scalar", "window", "tangent", "seven first family", P521) + over("scalar", "window", "tangent", "seven second family.*", P521))
show("doubling-eight", "P-521 doubling, eight multiplications over the better seven", over("scalar", "doubling", "tangent", "seven .*", P521))
show("doubling-standard", "P-384 doubling, best of standard and modified over tangent", over("scalar", "doubling", "textbook.*|modified.*", "tangent", P384))
show("mul-standard", "[k]P in scalar code, standard doubling with an inverted table over the best form",
     over("scalar", "mul", "textbook with.*", "six-bit table|seven.*"))
show("mul-complete", "[k]P in scalar code, complete formulas over the best incomplete form", over("scalar", "mul", "complete", "(?!complete).*"))
show("five-round", "AVX-512F, best other form with a point at every step over the five-round pair",
     over("vector", "family", "modified|seven.*|six.*|tangent|textbook", "five-round-pair", backends=("AVX-512F",)))
show("plane-step", "routine for [k]P on P-384 with IFMA, doubling on the chain over doubling in the plane (cycles)",
     over("shapes", "steps", "doubling on the chain", "doubling in the plane", P384, column="cycles"))
show("plane-step-kernels", "P-384 IFMA-256, test kernels, doubling that stores the previous line over doubling in the plane", over("vector", "family", "tangent", "plane", P384, ("IFMA-256",)))
show("two-at-a-time", "IFMA-128 and P-521 IFMA-512, 2M + 6S over the better of modified Jacobian and plane",
     over("vector", "family", "six-squares", "modified|plane", backends=("IFMA-128",)) + over("vector", "family", "six-squares", "modified|plane", P521, ("IFMA-512",)))
FOUR = THREE + (Z5,)
show("points-521", "P-521, eight points, best of standard and tangent over the best seven-multiplication form",
     over("vector", "points", "textbook|modified|tangent", "seven.*", P521, cores=FOUR))
show("points-521-4m3s", "the same over the best 4M + 3S form", over("vector", "points", "textbook|modified|tangent", "seven-(first|second|pair)", P521, cores=FOUR))
show("points-384", "P-384, the same over the best seven-multiplication form", over("vector", "points", "textbook|modified|tangent", "seven.*", P384, cores=FOUR))
for core in FOUR:
    best = min((r for r in rows(f"ablations/results/{core}/vector.csv") if r["comparison"] == "points" and r["curve"] == "P-521" and r["form"].startswith("seven")), key=lambda r: float(r["ratio"]))
    print(f"    P-521, seven multiplications, fastest on {core}: {best['formula']}")

print("\n# Addition and [k]G")
show("nine-kernel", "XYZZ addition over the addition in nine: scalar, then eight P-384 points",
     over("scalar", "addition", "XYZZ", "run of nine") + over("vector", "additions", "xyzz", "run-of-nine", P384))

print("\n# [k]P")
show("inverted-table", "scalar code, table made affine by an inversion over a common denominator", over("scalar", "mul", "six-bit table by an inversion", "six-bit table"))
MORE = ("sapphire-rapids", Z5)
for key, a, b in (("merged-256", "one table", "four merged digits"), ("comb-over-merged", "four merged digits", "four bases"), ("comb-over-table", "one table", "four bases"),
                  ("two-bases", "two bases", "four bases"), ("six-bases", "six bases in bytecode", "four bases")):
    show(key, f"ECDH on P-384 with IFMA in four lanes, {a} over {b}", over("shapes", "shape-256", a, b, P384))
    show(key + "-more", "the same on Sapphire Rapids and Zen 5", over("shapes", "shape-256", a, b, P384, cores=MORE))
show("comb-521", "ECDH on P-521 with IFMA, six bases in bytecode over the routine with paired windows; then Sapphire Rapids, Zen 5",
     over("shapes", "designs", "six bases in bytecode", "paired windows", P521, ("ifma",), THREE + MORE))
show("coz-table", "ECDH with one table, built by co-Z additions over built in levels", over("multiples", "odd-multiples", "coz", "215", backends=("mulx", "portable"), op="ecdh"))
show("table-plans", "the same, plans of 211 and 212 multiplications over that of 215", (x for f in ("211", "212") for x in over("multiples", "odd-multiples", f, "215", backends=("mulx", "portable"), op="ecdh")))
double = lambda core, op, form: [1 / x for x in cell("double-base", core, op=op, form=form)]
for key, what, op, form in (("double-base-two-calls", "[a]G + [b]P in constant time over key generation and ECDH", "sum", "key generation and ECDH"),
                            ("double-base-complete", "the same, complete addition over incomplete", "sum", "incomplete addition"),
                            ("double-base-unified", "the same, complete addition over unified", "sum", "unified addition"),
                            ("verify-constant", "verification by the constant-time sum over the ordinary one", "verify", "the code")):
    show(key, what, (x for k in THREE for x in double(k, op, form)))
for core in THREE:
    show("variable-time-" + core, "[a]G + [b]P, constant over variable time", double(core, "sum", "variable time"))
small = [r for r in rows("results/small.csv") if r["scenario"] == "warm" and r["library"] == "small" and r["run"] in ("beside", "mac")]
show("peer", "C and Rust, ECDH over ECDH with stored peer tables", (float(r["ecdh"]) / float(r["ecdh_one"]) for r in small if r["ecdh"] and r["ecdh_one"]), 2)
show("key-small", "C and Rust, verification over verification with per-key tables", (float(r["verify"]) / float(r["verify_one"]) for r in small if r["verify"] and r["verify_one"]), 2)
show("eight-512", "a single ECDH over one result of eight by the comb, ifma at 512 bits", (1 / x for c in BOTH for k in FOUR for x in cell("eight", k, curve=c, backend="ifma", form="one of eight by comb at 512 bits")), 2)

print("\n# C implementation: bytecode programs, layouts and divsteps exchanged (time; divsteps in cycles)")
for b in ("ifma", "mulx"):
    for key, form in (("c-trees", "mixed Jacobian"), ("c-trees-xyzz", "XYZZ"), ("c-trees-nine", "nine-multiplication")):
        show(f"{key}-{b}", f"key generation, {form} additions over trees", over("programs", "sums", form.split("-")[0], "trees", backends=(b,)))
    show("c-plane-" + b, "ECDH, Jacobian doubling over the slope plane, both in bytecode", over("programs", "bases", "Jacobian.*", "plane.*", backends=(b,)))
    show("c-plane-tangent-" + b, "ECDH, best tangent doubling over the slope plane, both in bytecode", over("programs", "bases", "tangent.*", "plane.*", backends=(b,)))
    if b == "ifma":
        ns = lambda comparison, form: [cell("programs", k, "ns", comparison=comparison, curve=c, backend=b, form=form)[0] for c in BOTH for k in THREE]
        share = lambda form: [n * d / e for n, d, e in zip([320] * 3 + [435] * 3, ns("doubling", form), ns("bases", form))]
        jacobian = over("programs", "doubling", "Jacobian.*", "plane.*", backends=(b,))
        show("c-plane-loop-ifma", "a doubling in the slope plane, bytecode over the assembly loop", over("programs", "doubling", "plane.*", "code", backends=(b,)), 2)
        show("c-plane-share-ifma", "share of the 320 or 435 doublings in ECDH, slope plane in bytecode", share("plane.*"))
        show("c-plane-share-code-ifma", "the same in the code", share("code"))
        show("c-plane-one-ifma", "one Jacobian doubling over one in the slope plane, both in bytecode", jacobian, 2)
        show("c-plane-estimate-ifma", "estimate: the code's share times that ratio less one", (s * (j - 1) for s, j in zip(share("code"), jacobian)))
    cycles = lambda k, c, op: cell("programs", k, "cycles", comparison="instruction", curve=c, backend=b, op=op)[0]
    show("c-inversion-in-products-" + b, "an inversion over one of 64 independent multiplications (cycles)", (cycles(k, c, "inversion") / cycles(k, c, "product") for c in BOTH for k in THREE), 0)
show("c-chord", "key generation with IFMA, trees without the instruction CHORD over trees", over("programs", "sums", "trees without CHORD", "trees", backends=("ifma",)))
for key, form in (("c-trees", "mixed Jacobian"), ("c-trees-xyzz", "XYZZ")):
    show(key + "-plain-ifma", f"the same, {form} additions over trees without CHORD", over("programs", "sums", form, "trees without CHORD", backends=("ifma",)))
    show(key + "-portable", f"key generation, portable, {form} additions over trees", over("programs", "sums", form, "trees", backends=("portable",)))
SCALAR = ("mulx", "portable")
show("nine-call", "key generation, XYZZ additions over additions in nine: ifma, mulx, portable", over("programs", "sums", "XYZZ", "nine", backends=("ifma",) + SCALAR))
for key, a, b in (("trees", "mixed Jacobian", "two sums"), ("trees-xyzz", "XYZZ", "two sums"), ("three-points", "two sums", "three points on five tables"),
                  ("parabola", "two sums", "tree and parabola"), ("parabola-step", "two sums", "tree and parabola in STEP"), ("two-sums", "doubling and tree", "two sums")):
    show(key, f"key generation, columns of four tables, {a} over {b}: mulx, portable", over("programs", "columns", a, b, backends=SCALAR))
print("    Rows on layouts: key generation without routines, four cores; ifma in four lanes, ifma-8 in eight.")
for key, b in (("ifma", "ifma-4"), ("ifma-8", "ifma-8"), ("mulx", "mulx"), ("portable", "portable")):
    part = lambda form, **w: [x for c in BOTH for k in FOUR for x in cell("layouts", k, curve=c, backend=b, op="keygen", form=form, **w)]
    if b != "portable":
        show("c-passes-" + key, "one lookup in a pass over shared scans", part("one", comparison="passes"))
        show("c-masks-" + key, "masked lookups at their best layout over shared scans at the layout in use", over("layouts", "masks", r"\d.*", "shared scans", backends=(b,), cores=FOUR))
    show("c-scans-" + key, "share of the scans", part("scans", comparison="phases"))
    show("c-steps-" + key, "share of the column steps", part("steps", comparison="phases"))
    show("c-serial-" + key, "share of column steps and inversion", map(sum, zip(part("steps", comparison="phases"), part("inversion", comparison="phases"))))
    size = lambda k, c, s: {r["form"]: r for r in rows(f"ablations/results/{k}/layouts.csv") if (r["comparison"], r["curve"], r["backend"], r["scenario"]) == ("size", c, b, s)}
    kib = lambda r: int(re.search(r"(\d+) bytes", r["how"])[1]) / 1024
    best = lambda low=0, high=1e9: {(c, k): min((r for r in size(k, c, "warm").values() if low <= kib(r) <= high), key=lambda r: float(r["ratio"])) for c in BOTH for k in FOUR}
    show("c-size-" + key, "the fastest warm layout over the layout in use", (float(r["ratio"]) for r in best().values()))
    show("c-size-kib-" + key, "its tables, KiB", map(kib, best().values()), 0)
    show("c-size-cold-" + key, "the same layout from memory over the layout in use", (float(size(k, c, "cold-mem")[r["form"]]["ratio"]) for (c, k), r in best().items()))
    show("c-size-32-" + key, "the fastest warm layout of 24 to 33 KiB over the layout in use", (float(r["ratio"]) for r in best(24, 33).values()))
phase = lambda k, c, b, names: sum(cell("layouts", k, "ns", comparison="phases", curve=c, backend=b, op="keygen", form=names))
for name in ("trees", "inversion"):
    show("c-lanes-" + name, f"{name}, mulx over ifma", (phase(k, c, "mulx", name) / phase(k, c, "ifma-4", name) for c in BOTH for k in FOUR), 2)
for key, name in (("sums", "scans|trees"), ("inversion", "inversion")):
    show("lanes-" + key, f"{name.replace('|', ' and ')}, mulx over ifma-8", (phase(k, c, "mulx", name) / phase(k, c, "ifma-8", name) for c in BOTH for k in FOUR), 2)
for key, b in (("mulx", "mulx"), ("ifma", "ifma-4")):
    for comparison in ("joins in bytecode", "joins"):
        show(f"{comparison.replace(' in ', '-')}-{key}", "two sums over parabola steps at one layout (4x16, 6x15)", over("layouts", comparison, "(4x16|6x15) sums", "(4x16|6x15) top", backends=(b,), cores=FOUR))
for key, form in (("c-rule", "half-delta"), ("c-rule-fitted", "half-delta; fitted batches"), ("c-thirteen", "thirteen instructions")):
    show(key, "inversion with IFMA, " + form + " over its baseline", (x for c in BOTH for k in THREE for x in cell("divsteps", k, comparison="gain", curve=c, form=form)))
show("c-order", "inversion with IFMA, the code over the best order of its steps", (1 / x for c in BOTH for k in THREE for x in cell("divsteps", k, comparison="rule", curve=c, form="period three; byte")))
show("step-three", "bare step, half-delta over the best period-three step", over("divsteps", "step", "half-delta", "period three.*", ("",)))
steps = lambda **want: [x for c in BOTH for k in THREE for x in cell("divsteps", k, curve=c, **want)]
for op in ("keygen", "sign", "ecdh"):
    show("inversion-share-" + op, "share of one inversion in the call, all backends", steps(comparison="share", op=op))
for b in ("ifma", "ifma128", "mulx"):
    show("generator-order-" + b, "inversion, generator's order over the stored one", steps(comparison="order", backend=b, op="inversion", form="generator's order"))
show("update", "a batch with IFMA over the same without the update in vector registers", steps(comparison="batch", form="the code"))
for form in ("as one; 256 bits", "as one; 512 bits"):
    show("pair-" + form[-8:-5], f"two inversions {form} over one inversion", steps(comparison="pair", form=form), 2)
show("divide", "a division over an inversion", steps(comparison="divide"))
show("power", "squarings of Fermat's method over an inversion: ifma, ifma128, avx2, mulx, portable", steps(comparison="power"), 1)
show("power-scalar", "the same, mulx and portable", steps(comparison="power", backend="mulx|portable"), 1)
for key, form in (("public-exit", "leaves at g = 0"), ("public-checked", "checked candidate.*")):
    show(key, f"inversion of public data, {form.strip('.*')}, over the full count", steps(comparison="public", form=form), 2)
