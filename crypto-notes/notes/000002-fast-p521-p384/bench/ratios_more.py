#!/usr/bin/env python3
"""Prints the ratios that chapters 9 to 15 and the appendices quote from the stored measurements.

Every ratio is the time of the alternative divided by the time with the technique.

    python3 ratios_more.py > results/ratios-more.txt
"""
import collections, csv, os, re, statistics, sys

HERE = os.path.dirname(os.path.abspath(__file__))
X86 = ["ice-lake", "granite-rapids", "zen-4", "zen-5"]


def read(*path):
    with open(os.path.join(HERE, *path)) as f:
        return [r for r in csv.DictReader(l for l in f if not l.startswith("#"))]


def show(name, values):
    """One line with the range, then each value, or the two ends of a long list."""
    v = {k: x for k, x in values.items() if x is not None}
    if not v:
        sys.exit("ratios_more.py: no values for " + name)
    print("%s: %.3f to %.3f" % (name, min(v.values()), max(v.values())))
    if len(v) > 24:
        v = {k: v[k] for k in (min(v, key=v.get), max(v, key=v.get))}
    print("    " + ", ".join("%s %.3f" % (k, x) for k, x in v.items()))


def ablation(file, comparison, curve, backend, op, column="ratio"):
    """{core: {form: value}} of one comparison."""
    out = {}
    for core in X86:
        path = ("ablations", "results", core, file + ".csv")
        if not os.path.exists(os.path.join(HERE, *path)):
            continue
        rows = {r["form"]: float(r[column]) for r in read(*path) if r[column] and r["scenario"] in ("warm", "loop", "repeated")
                and (r["comparison"], r["curve"], r["backend"], r["op"]) == (comparison, curve, backend, op)}
        if rows:
            out[core] = rows
    return out


def forms(file, comparison, curve, backends, op, slow, fast, cores=X86, column="ratio"):
    """The best of the forms slow over the best of the forms fast, by backend and core."""
    out = {}
    for b in backends:
        for core, r in ablation(file, comparison, curve, b, op, column).items():
            if core in cores:
                out["%s %s" % (b, core)] = min(r[f] for f in slow) / min(r[f] for f in fast)
    return out


HEAD = {(r["machine"], r["library"], r["curve"], r["op"]): r for r in read("results", "headline.csv") if r["batch"] == "1"}


def head(machine, library, curve, op, column="warm_at_scalar_clock"):
    r = HEAD.get((machine, library, curve, op))
    return float(r[column]) if r and r[column] else None


pieces = lambda core: {r["routine"]: r for r in read("ablations", "results", core, "routines.csv")}


def scalar_fields():
    print("## Scalar field arithmetic")
    s = lambda c, curve, op, slow, fast: forms("scalar", c, curve, ["scalar"], op, slow, fast, column="cycles")
    show("P-521 dependent product, 81 word products over Toeplitz 54 (better form)",
         s("product", "P-521", "dependent product", ["81 in columns"], ["Toeplitz 54", "Toeplitz 54 signed"]))
    show("P-384 doubling, Montgomery over two folds (better form of each)",
         s("reduction-doubling", "P-384", "doubling", ["Montgomery", "Montgomery between the rows"], ["two folds", "two folds between the rows"]))
    show("P-384 product, Montgomery two words a step over two folds (better form of each)",
         s("reduction-product", "P-384", "product", ["Montgomery", "Montgomery between the rows"], ["two folds", "two folds between the rows"]))
    show("P-384 doubling, every product reduced over six reductions",
         s("reduction-doubling", "P-384", "doubling", ["every product reduced"], ["two folds"]))
    six, inv, text = ["six-bit table"], ["six-bit table by an inversion"], ["textbook with an inverted table"]
    seven = ["seven first family with the addition in 11"]
    show("P-384 [k]P, standard doubling and inverted table over tangent doubling and uninverted table", s("mul", "P-384", "mul", text, six))
    show("P-384 [k]P, inverted over uninverted table", s("mul", "P-384", "mul", inv, six))
    show("P-384 [k]P, standard over tangent doubling, both tables inverted", s("mul", "P-384", "mul", text, inv))
    show("P-521 [k]P, standard doubling and inverted table over seven multiplications and uninverted table", s("mul", "P-521", "mul", text, seven))
    show("P-521 [k]P, inverted over uninverted table", s("mul", "P-521", "mul", inv, six))
    chain = ablation("scalar", "product", "P-521", "scalar", "dependent product", "cycles")["ice-lake"]["Toeplitz 54"]
    piece = pieces("ice-lake")
    print("P-521 product on Ice Lake, cycles: test kernel, dependent %.1f; mulx, one alone and dependent %s, ending within the next %s" % (chain, piece["Lmul521x"]["chained"], piece["Lproduct521x"]["cycles"]))


def vector_fields():
    print("## Vector field arithmetic (test kernels, ratios of time)")
    every, narrow = ["IFMA-128", "IFMA-256", "IFMA-512"], ["IFMA-128", "IFMA-256"]
    v = lambda curve, b, op, slow, fast, cores=X86: forms("vector", "fields", curve, b, op, [slow], [fast], cores)
    show("P-384 product, Montgomery on 52-bit limbs over the fold on 48-bit limbs", v("P-384", every, "product", "montgomery-52", "fold-plain"))
    show("P-384 product, schoolbook over Karatsuba, without Granite Rapids", v("P-384", every, "product", "fold-plain", "fold-karatsuba", ["ice-lake", "zen-4", "zen-5"]))
    show("P-384 product, schoolbook over Karatsuba, Granite Rapids", v("P-384", every, "product", "fold-plain", "fold-karatsuba", ["granite-rapids"]))
    show("P-521 product, schoolbook over two levels, 128 and 256 bits", v("P-521", narrow, "product", "11-plain", "11-two-cuts"))
    show("P-521 product, schoolbook over two levels, 512 bits", v("P-521", ["IFMA-512"], "product", "11-plain", "11-two-cuts"))
    ten = v("P-521", ["IFMA-128"], "product", "11-plain", "10-digit")
    ten.update(v("P-521", ["IFMA-512"], "product", "11-plain", "10-sign"))
    show("P-521 product, eleven limbs over ten (digit form at 128 bits, sign form at 512)", ten)
    show("P-521 squaring at 128 bits, eleven limbs over ten", v("P-521", ["IFMA-128"], "square", "11-plain", "10-digit"))
    show("P-521 product at 512 bits, one level over ten limbs, Intel", v("P-521", ["IFMA-512"], "product", "11-one-cut", "10-sign", X86[:2]))


# a doubling of the shared assembly and the test kernel of the same family and limbs
SAME = (("P-384", "IFMA-256", "plane", "Lifma384twice"), ("P-384", "IFMA-256", "tangent", "Ltimes384double"), ("P-521", "IFMA-256", "plane", "Lifma521twice"),
        ("P-384", "IFMA-128", "plane", "Lifma128384twice"), ("P-521", "IFMA-128", "plane", "Lifma128521twice"), ("P-521", "IFMA-256", "seven-second", "Lifma521double"))


def assembly():
    print("## Pieces of the shared assembly (cycles)")
    at = {core: pieces(core) for core in X86}
    cycles = lambda core, name, column="cycles": float(at[core][name][column])
    show("test kernel, searched for the core, over the doubling of the same kind",
         {"%s %s %s %s" % (c, b, form, core): ablation("vector", "family", c, b, "doubling", "cycles")[core][form] / cycles(core, name) for c, b, form, name in SAME for core in X86})
    show("routine for [k]P on P-384 with IFMA, doubling that stores the previous line over doubling in the plane", {core: cycles(core, "Ltimes384double") / cycles(core, "Ltimes384plane") for core in X86})
    show("P-521 with IFMA, seven multiplications across lanes over TWICE", {core: cycles(core, "Lifma521double") / cycles(core, "Lifma521twice") for core in X86})
    pairs = (("Lsquare384x", "Lproduct384x"), ("Lsquare521x", "Lproduct521x"), ("Lavx2521sqr", "Lavx2521mul"), ("Lifma128384sqr", "Lifma128384mul"), ("Lifma128521sqr", "Lifma128521mul"),
             ("Lifma384lanes3", "Lifma384lanes1"), ("Lifma521sqr", "Lifma521mul"), ("Lifma521sqr8", "Lifma521mul8"))
    for column in ("cycles", "chained"):
        show("Ice Lake, squaring over multiplication, " + column, {a: cycles("ice-lake", a, column) / cycles("ice-lake", b, column) for a, b in pairs if at["ice-lake"][a][column] and at["ice-lake"][b][column]})
    show("TWICE and STEP, 512 bits over 256", {"%s %s" % (n, core): cycles(core, n + "8") / cycles(core, n) for n in ("Lifma384twice", "Lifma384step", "Lifma521twice", "Lifma521step") for core in X86})


def orders():
    print("## Orders of the assembly and settings of other cores (whole calls, time)")
    folder = os.path.join(HERE, "ablations", "results")
    rows = [dict(r, core=m) for m in sorted(os.listdir(folder)) if os.path.exists(os.path.join(folder, m, "orders.csv")) for r in read(folder, m, "orders.csv")]
    key = lambda r: "%s %s %s" % (r["core"], r["curve"], r["op"])
    for b in dict.fromkeys(r["backend"] for r in rows if r["comparison"] == "orders"):
        ends("generator's order over stored orders, " + b, {key(r): float(r["ratio"]) for r in rows if (r["comparison"], r["backend"], r["form"]) == ("orders", b, "generator's order")})
    x = {key(r) + " as " + r["form"]: float(r["ratio"]) for r in rows if r["comparison"] == "cores" and r["form"] not in ("this core", "without routines")}
    ends("settings and routines of another core over those of this core", x)
    show("    below 0.98", {k: v for k, v in x.items() if v < 0.98})


def arm():
    print("## Neoverse")
    best = collections.defaultdict(lambda: 1e9)
    for r in read("results", "tuning", "arm.csv"):
        m = re.match(r"(alone|shared):|doubling: (\d+) fold", r["form"])
        if m:
            k = r["core"], m.group(1) or m.group(2)
            best[k] = min(best[k], float(r["cycles"]))
    cores = ["Neoverse N1", "Neoverse V1", "Neoverse V2", "Neoverse N3"]
    show("P-384 doubling, NEON alone over two multiplications in general registers", {c: best[c, "alone"] / best[c, "shared"] for c in cores})
    show("P-384 doubling, 36 word products over 27", {c: best[c, "36"] / best[c, "27"] for c in cores})


def prefetch():
    print("## Prefetches and loads of code: time without over time with")
    rows = read("results", "tuning", "ahead.csv")
    for backend, column in (("detected", "no_ahead"), ("detected", "no_loads"), ("programs", "no_ahead")):
        for s in ("cold-mem", "cold-l2", "warm"):
            for ops in (("mul_base", "sign"), ("ecdh", "verify")):
                ends("%s, %s, %s, %s" % (backend, column, s, " and ".join(ops)), {"%s %s %s" % (r["processor"], r["curve"], r["operation"]): float(r[column])
                                                                                  for r in rows if (r["backend"], r["scenario"]) == (backend, s) and r["operation"] in ops})
    show("a second copy over the build", {" ".join(list(r.values())[:5]): float(r["copy"]) for r in rows})


def measures():
    print("## Measures against leaks: time without over time with (warm)")
    rows = [r for r in read("results", "tuning", "measures.csv") if r["scenario"] == "warm"]
    for column in list(rows[0])[6:]:
        ends(column, {"%s %s %s %s" % (r["processor"], r["curve"], r["backend"], r["operation"]): float(r[column]) for r in rows if r[column]})
    cycles = {(r["processor"], r["curve"], r["operation"], r["form"]): float(r["cycles"]) for r in read("results", "tuning", "portable.csv") if r["backend"] == "portable"}
    show("portable C without intrinsics for carries over with", {" ".join(k): v / cycles[k[:3] + (k[3].split("_")[0],)] for k, v in cycles.items() if k[3].endswith("no_intrinsics")})


SMALL = read("results", "small.csv")
CURVES, FOUR = ("P-384", "P-521"), ("keygen", "ecdh", "sign", "verify")
OPS = FOUR + ("verify_one", "ecdh_one")
FIVE = ("Sapphire Rapids", "Emerald Rapids", "Granite Rapids", "Zen 4", "Zen 5")
GROUPS = {"six cores with IFMA": FIVE + ("Ice Lake",), "seven cores without IFMA": ("Cascade Lake", "Zen 2", "Zen 3", "Neoverse"), "Macs": ("Apple",)}


def pick(run, lib, s="warm", by="gcc clang go"):
    """{processor and curve: row of small.csv}; on the servers clang built only small-portable, which counts if it is named alone"""
    return {"%s %s" % (r["processor"], r["curve"]): r for r in SMALL if r["run"] in run.split() and (r["library"], r["scenario"]) == (lib, s)
            and "efficiency" not in r["processor"] and (not r["compiler"] or r["compiler"] in by.split()) and (by == "clang" or r["compiler"] != "clang" or r["run"] == "mac")}


over = lambda a, b, x, y: {k: float(a[k][x]) / float(b[k][y]) for k in a if k in b and a[k][x] and b[k][y]}
each = lambda a, b, which, f=lambda x, y: x / y: {k + " " + o: f(float(a[k][o]), float(b[k][o])) for k in a if k in b for o in which if a[k][o] and b[k][o]}
among = lambda x, cores: {k: v for k, v in x.items() if k.startswith(cores)}
above = lambda x: "%d of %d above 1, median %.2f" % (sum(v > 1 for v in x.values()), len(x), statistics.median(x.values()))


def ends(name, x):
    show(name, x)
    cores = {p: [v for k, v in x.items() if k.startswith(p + " P-")] for p in dict.fromkeys(k.split(" P-")[0] for k in x)}
    print("    by core: " + ", ".join("%s %.2f to %.2f" % (p, min(v), max(v)) for p, v in cores.items()))


def implementations():
    c, aws, alone, go = pick("beside mac", "small"), pick("beside mac", "aws-lc"), pick("alone", "small"), pick("go", "small-go")
    print("## C implementation against AWS-LC (warm)")
    ends("AWS-LC over C, four operations", each(aws, c, FOUR))
    for name, cores in GROUPS.items():
        for o in FOUR:
            show("AWS-LC over C, %s, %s" % (o, name), among(over(aws, c, o, o), cores))
    for s in ("cold-all", "sleep-1000"):
        ends("AWS-LC over C, four operations, " + s, each(pick("beside", "aws-lc", s), pick("beside", "small", s), FOUR))
    show("C, P-384 ECDH with IFMA, microseconds", {k: float(r["ecdh"]) for k, r in among(c, GROUPS["six cores with IFMA"]).items() if "384" in k})
    show("AWS-LC, the same", {k: float(r["ecdh"]) for k, r in among(aws, GROUPS["six cores with IFMA"]).items() if "384" in k})
    show("C, verification over ECDH", over(c, c, "verify", "ecdh"))
    print("## C implementation with stored tables (assembly, warm)")
    show("verification with per-key tables over verification", over(c, c, "verify_one", "verify"))
    show("ECDH with stored peer tables over ECDH", over(c, c, "ecdh_one", "ecdh"))
    show("ECDH with stored peer tables over key generation", over(c, c, "ecdh_one", "keygen"))
    for lib in ("small", "small-no-routines"):
        show("ECDH with stored peer tables over [k]G, " + lib, over(pick("builds", lib), pick("builds", lib), "ecdh_one", "mul_base"))
    keys = pick("keys", "small")
    show("verification over verification with the tables of 256 keys in turn", over(keys, keys, "verify", "verify_table"))
    show("256 keys in turn over one key", over(keys, keys, "verify_table", "verify_one"))
    show("building per-key tables over verification", over(alone, alone, "prepare_key", "verify"))
    show("building per-key tables over the time saved by a verification",
         {k: float(r["prepare_key"]) / (float(r["verify"]) - float(r["verify_one"])) for k, r in alone.items()})
    show("building peer tables over ECDH", over(alone, alone, "prepare_peer", "ecdh"))
    show("building peer tables over the time saved by an ECDH", {k: float(r["prepare_peer"]) / (float(r["ecdh"]) - float(r["ecdh_one"])) for k, r in alone.items()})
    show("building peer tables, portable C over assembly", over(pick("alone", "small-portable"), alone, "prepare_peer", "prepare_peer"))
    show("fastp_init, ms", {k: float(r["init"]) / 1e3 for k, r in alone.items()})
    show("fastp_init of the portable C, ms", {k: float(r["init"]) / 1e3 for k, r in pick("alone", "small-portable").items()})
    print("## C implementation: backends, routines, settings and compilers (run builds; small-no-* run no routines)")
    b = lambda lib, *a, **k: pick("builds mac", lib, *a, **k)
    plain = {**b("small"), **b("small-no-routines")}  # bytecode programs on the detected backend
    for x, y in (("aws-lc", "small-portable"), ("small-portable", "small-no-avx2"), ("aws-lc", "small-no-avx2"), ("aws-lc", "small-mulx-routines"),
                 ("small-no-avx2", "small-no-routines"), ("small-no-routines", "small"), ("aws-lc", "small")):
        for o in ("ecdh", "mul_base"):
            show("%s over %s, %s, six cores with IFMA" % (x, y, o), among(over(b(x), b(y), o, o), GROUPS["six cores with IFMA"]))
    x = each(b("small-no-routines"), b("small"), ("mul_base",) + FOUR)
    ends("programs over routines", x)
    show("the same, above 1.02", {k: v for k, v in x.items() if v > 1.02})
    for o in ("mul_base",) + FOUR:
        show("the same, " + o, {k: v for k, v in over(b("small-no-routines"), b("small"), o, o).items() if v > 1.02})
    ends("mulx without routines over mulx with routines", each({**pick("builds", "small-no-routines"), **b("small-no-avx2")}, {**among(b("small"), ("Cascade",)), **b("small-mulx-routines")}, ("mul_base",) + FOUR))
    slow = lambda lib: {"%s %s" % (r["processor"], r["curve"]): r for r in SMALL if "efficiency" in r["processor"] and (r["library"], r["scenario"]) == (lib, "warm")}
    show("efficiency cores of the Macs, AWS-LC over small", each(slow("aws-lc"), slow("small"), FOUR))
    show("the same, programs over routines", each(slow("small-no-routines"), slow("small"), FOUR))
    ends("Rust over C", each(pick("beside", "small", by="rustc"), c, OPS))
    ends("portable C over assembly", each(b("small-portable"), b("small"), OPS))
    for o in FOUR:
        x = over(b("small-portable"), b("aws-lc"), o, o)
        show("portable C over AWS-LC, %s (%d of %d above 1)" % (o, sum(v > 1 for v in x.values()), len(x)), x)
        if any(v > 1 for v in x.values()):
            show("the same, above 1", {k: v for k, v in x.items() if v > 1})
    show("portable C over mulx without routines, ECDH", over(b("small-portable"), {**among(plain, ("Cascade",)), **b("small-no-avx2")}, "ecdh", "ecdh"))
    for by in ("clang", "rustc"):
        ends("portable code by %s over portable C by gcc" % by, each(pick("builds", "small-portable", by=by), pick("builds", "small-portable"), ("mul_base",) + FOUR))
    for lib in ("no-fences", "no-wide", "narrow", "avx2", "no-ifma", "no-avx2", "no-sve2", "no-pairs", "portable"):
        show("small-%s over the programs on the detected backend, ECDH" % lib, over(b("small-" + lib), plain, "ecdh", "ecdh"))
        x = {k: v for k, v in each(b("small-" + lib), b("small"), OPS).items() if v < 0.98}
        if x:
            show("    over small, calls more than 2% faster", x)
    ends("small-narrow over small", each(b("small-narrow"), b("small"), OPS))
    ends("small-no-avx2 over small-avx2", each(b("small-no-avx2"), b("small-avx2"), OPS))
    show("small-no-wide over small-no-routines, key generation", over(b("small-no-wide"), plain, "keygen", "keygen"))
    ends("small-no-routines over small-no-fences", each(plain, b("small-no-fences"), ("ecdh", "verify")))
    x = each(plain, b("small-no-fences"), ("keygen", "sign", "verify_one", "ecdh_one"), lambda x, y: x - y)
    for core in ("Sapphire", "Emerald"):
        show("small-no-routines less small-no-fences, P-521 on stored tables, %s Rapids, microseconds" % core, {k: v for k, v in x.items() if "P-521" in k and core in k})
    gap = lambda lib: pick("builds", lib, "scalar-3000")
    for x, y in (("no-fences", "-no-routines"), ("no-routines", ""), ("narrow", ""), ("no-ifma", "")):
        show("small-%s over small%s, server cost of ECDH with 3 ms between calls" % (x, y), over(gap("small-" + x), gap("small" + y), "ecdh", "ecdh"))
    show("AWS-LC over small, the same", over(gap("aws-lc"), gap("small"), "ecdh", "ecdh"))
    ends("small over small-no-dit", each(b("small"), b("small-no-dit"), OPS))
    ends("the same, added microseconds", each(b("small"), b("small-no-dit"), OPS, lambda x, y: x - y))
    for s in ("cold-all", "sleep-1000"):
        ends("%s less warm, microseconds" % s, each(pick("beside", "small", s), c, OPS, lambda x, y: x - y))
    for s in ("warm", "cold-all", "sleep-1000"):
        show("slowest over fastest process, run beside, " + s, {k: float(r["spread"]) for k, r in pick("beside", "small", s).items()})
    print("## Layouts of the stored combs (run combs; bytecode programs)")
    base = {**pick("combs", "small"), **pick("combs", "small-no-routines")}
    layouts = {l: over(pick("combs", "comb-" + l), base, "mul_base", "mul_base") for l in ("start", "eight", "top", "sums", "fours")}
    for l, x in layouts.items():
        ends("[k]G, %s over the default layout" % l.upper(), x)
    show("[k]G, the fastest layout over the default", {k: min(x[k] for x in layouts.values() if k in x) for k in base})
    print("## Go implementation")
    ends("standard library over Go", each(pick("go-std", "go"), go, FOUR))
    ends("AWS-LC over Go", each(pick("go", "aws-lc"), go, FOUR))
    show("standard library's verification over Go's", over(pick("go-std", "go"), go, "verify", "verify"))
    show("the same over verification with per-key tables", over(pick("go-std", "go"), go, "verify", "verify_one"))
    show("ECDH over ECDH with stored peer tables", over(go, go, "ecdh", "ecdh_one"))
    show("building peer tables over ECDH", over(go, go, "prepare_peer", "ecdh"))
    show("building per-key tables over verification", over(go, go, "prepare_key", "verify"))
    show("building per-key tables, ms", {k: float(r["prepare_key"]) / 1e3 for k, r in go.items()})
    x = each(pick("three", "small"), pick("three", "small-go"), FOUR)
    ends("C over Go in the same processes (%s)" % above(x), x)
    ends("the same with stored tables", each(pick("three", "small"), pick("three", "small-go"), OPS[4:]))
    print("## Speculative store bypass disabled (run ssbd)")
    rows = read("results", "tuning", "ssbd.csv")
    for b in dict.fromkeys(r["backend"] for r in rows):
        ends("C, %s, disabled over enabled (tuning/ssbd.csv)" % b, {"%s %s %s" % (r["processor"], r["curve"], r["operation"]): float(r["ratio"]) for r in rows if r["backend"] == b})
    for lib, s, which in (("small-go", "ssbd-around", ("keygen", "ecdh", "sign", "ecdh_one")), ("small-go", "ssbd-thread", OPS), ("aws-lc", "ssbd-thread", OPS)):
        ends("%s, %s over warm" % (lib, s), each(pick("ssbd", lib, s), pick("ssbd", lib), which))
        ends("the same, added microseconds", each(pick("ssbd", lib, s), pick("ssbd", lib), which, lambda x, y: x - y))


def loaded():
    us = {(r["run"], r["library"], r["scenario"], r["work_us"], r["what"], "%s %s %s" % (r["processor"], r["curve"], r["op"])): float(r["us"]) for r in read("results", "loaded.csv")}
    ratio = lambda run, a, b, *s: {k[5]: v / us[(run, b) + k[2:]] for k, v in us.items() if k[:5] == (run, a) + s and (run, b) + k[2:] in us}
    print("## ifma and ifma128 on Ice Lake, 1 ms between calls (run narrow)")
    for s in (("warm", "0", "call"), ("sleep", "1000", "call"), ("scalar", "1000", "total"), ("copy", "1000", "call"), ("copy", "1000", "total")):
        for a, b in (("small-narrow", "small"), ("aws-lc", "small"), ("aws-lc", "small-narrow")):
            show("%s over %s, %s, %s" % (a, b, s[0], s[2]), ratio("narrow", a, b, *s))
    print("## Beside a busy sibling thread (run sibling)")
    for s in (("warm", "0", "call"), ("scalar", "1000", "total")):
        for a, b in (("small", "small-mulx-routines"), ("aws-lc", "small")):
            ends("%s over %s, Zen 2 and Zen 3, %s" % (a, b, s[0]), among(ratio("sibling", a, b, *s), ("Zen",)))
    ends("small over small-mulx-routines on an idle core (run builds)", among(each(pick("builds", "small"), pick("builds", "small-mulx-routines"), OPS), ("Zen 2", "Zen 3")))
    for gap in ("1000", "3000"):
        for a, b in (("small-no-fences", "small-no-routines"), ("small-no-routines", "small"), ("aws-lc", "small")):
            ends("%s over %s, server cost, %s microseconds of scalar work" % (a, b, gap), among(ratio("sibling", a, b, "scalar", gap, "total"), FIVE))


def scenarios():
    print("## Scenarios (headline.csv, cycles at the scalar clock)")
    machines = list(dict.fromkeys(k[0] for k in HEAD))
    ratio = lambda a, b, ops, column: {"%s %s %s" % (m, c, o): head(m, a, c, o, column) / head(m, b, c, o, column)
                                       for m in machines for c in CURVES for o in ops if head(m, a, c, o, column) and head(m, b, c, o, column)}
    for s in ("warm", "cold_l2", "cold_mem"):
        ends("AWS-LC over small, [k]G, ECDH, signing, verification, " + s, ratio("aws-lc", "small", ("mul_base", "ecdh", "sign", "verify"), s + "_at_scalar_clock"))
    for s in ("cold_l2", "cold_mem"):
        for lib in ("small", "aws-lc"):
            ends("%s, [k]G, %s less warm, thousand cycles" % (lib, s), {"%s %s" % (m, c): (head(m, lib, c, "mul_base", s + "_at_scalar_clock") - head(m, lib, c, "mul_base")) / 1e3
                                                                     for m in machines for c in CURVES if head(m, lib, c, "mul_base", s + "_at_scalar_clock")})
        ends("small-no-routines over small, [k]G, ECDH, signing, verification, " + s, ratio("small-no-routines", "small", ("mul_base", "ecdh", "sign", "verify"), s + "_at_scalar_clock"))
    for column in ("%s_%sus" % (w, us) for w in ("scalar", "copy", "walk", "sleep") for us in (30, 300, 3000)):
        ends("AWS-LC over small, [k]G, ECDH, ECDHE, signing, " + column, ratio("aws-lc", "small", ("mul_base", "ecdh", "ecdhe", "sign"), column))
    for column in ("scalar_30us", "scalar_3000us", "copy_3000us", "sleep_3000us"):
        ends("small-narrow over small, " + column, ratio("small-narrow", "small", ("mul_base", "ecdh", "ecdhe", "sign"), column))
    for m in machines:
        rows = [r for r in read("results", m, "summary.csv") if (r["library"], r["op"], r["scenario"], r["work_us"], r["what"]) == ("small", "ecdh", "scalar", "3000", "total") and r["processes"] != "0"]
        print("%s, ECDH at 3 ms of scalar work, server cost and standard error, thousand cycles: " % m + ", ".join("%s %.0f, %.1f" % (r["curve"], float(r["cycles"]) / 1e3, float(r["error"]) / 1e3) for r in rows))
    print("## Other libraries over AWS-LC (warm)")
    for arch, ms in (("x86-64", [m for m in machines if "neoverse" not in m]), ("Arm", [m for m in machines if "neoverse" in m])):
        for lib in dict.fromkeys(k[1] for k in HEAD if not k[1].startswith(("small", "aws-lc", "control", "fiat"))):
            x = among(ratio(lib, "aws-lc", ("mul_base", "ecdh", "sign", "verify"), "warm_at_scalar_clock"), tuple(ms))
            show("%s, %s" % (lib, arch), x)
            if min(x.values()) < 1:
                show("    below 1", {k: v for k, v in x.items() if v < 1})
    show("graviola, P-384 ECDH, x86-64", {k: v for k, v in ratio("graviola", "aws-lc", ("ecdh",), "warm_at_scalar_clock").items() if "neoverse" not in k})
    show("RustCrypto, P-521 signing, x86-64", {k: v for k, v in ratio("rustcrypto", "aws-lc", ("sign",), "warm_at_scalar_clock").items() if "neoverse" not in k and "521" in k})
    show("P-521 ECDH, AWS-LC over OpenSSL with nistp", {k: v for k, v in ratio("aws-lc", "openssl4-nistp", ("ecdh",), "warm_at_scalar_clock").items() if "neoverse" in k and "521" in k})
    show("AWS-LC, signing less [k]G, thousand cycles", {"%s %s" % (m, c): (head(m, "aws-lc", c, "sign") - head(m, "aws-lc", c, "mul_base")) / 1e3 for m in machines for c in CURVES})
    show("small, P-384 ECDH over X25519 in AWS-LC", {m: head(m, "small", "P-384", "ecdh") / head(m, "aws-lc", "25519", "ecdh") for m in machines})
    show("small, P-384 ECDH over P-256 ECDH in AWS-LC", {m: head(m, "small", "P-384", "ecdh") / head(m, "aws-lc", "P-256", "ecdh") for m in machines})


COMMIT = "verified-garbage-f1d1d33"


def versus():
    print("## Verified Garbage")
    every = {(r["scenario"], r["machine"], r["library"], r["curve"], r["op"]): r for r in read("results", "verified-garbage-cores.csv")}
    us = {k[1:]: float(r["us"]) for k, r in every.items() if k[0] == "warm"}
    for s in ("warm", "cold-mem", "sleep"):
        for name, ops in (("key generation and signing", ("keygen", "sign")), ("ECDH and verification", ("ecdh", "verify"))):
            show("release 0.1.1 over commit f1d1d33, %s, %s" % (name, s), {"%s %s %s" % (m, c, op): float(r["us"]) / float(every[s, m, COMMIT, c, op]["us"])
                                                                          for (t, m, l, c, op), r in every.items() if (t, l) == (s, "verified-garbage-0.1.1") and op in ops})
    # the crate in the processes of C (+c) or Go (+go); Go's warm rows leave out the way into Go and are held against the crate beside AWS-LC
    for lib, settings in (("small", (("warm", "+c"), ("cold-mem", "+c"), ("scalar-1000", "+c"))), ("small-go", (("warm", ""), ("sleep", "+go"), ("cold-mem", "+go"), ("sleep", ""), ("cold-mem", "")))):
        for s, where in settings:
            x = {"%s %s %s" % (m, c, op): float(r["us"]) / float(every[s, m, lib, c, op]["us"]) for (t, m, l, c, op), r in every.items() if (t, l) == (s, COMMIT + where) and op in FOUR and (s, m, lib, c, op) in every}
            ends("commit f1d1d33%s over %s, %s (%s, geometric mean %.2f)" % (where, lib, s, above(x), statistics.geometric_mean(x.values())), x)
            if lib == "small-go":
                print("    cases above 1, of eight: " + ", ".join("%s %d" % (m, sum(v > 1 for k, v in x.items() if k.startswith(m + " "))) for m in dict.fromkeys(k.split()[0] for k in x)))
                show("    the same, key generation and signing", {k: v for k, v in x.items() if k.split()[2] in ("keygen", "sign")})
        name = COMMIT + settings[0][1]
        show("the same, warm, geometric mean for each core", {m: statistics.geometric_mean(us[m, name, c, op] / us[m, lib, c, op] for c in CURVES for op in FOUR)
                                                              for m in dict.fromkeys(k[0] for k in us if k[1] == name)})
        show("verification in commit f1d1d33 over verification with per-key tables in " + lib,
             {"%s %s" % (m, c): t / us[m, lib, c, "verify_one"] for (m, l, c, op), t in us.items() if (l, op) == (name, "verify")})
    for s in ("warm", "cold-mem"):
        ends("commit f1d1d33 beside C over the same beside AWS-LC, " + s,
             {"%s %s %s" % (m, c, op): float(r["us"]) / float(every[s, m, COMMIT, c, op]["us"]) for (t, m, l, c, op), r in every.items() if (t, l) == (s, COMMIT + "+c")})
    ends("commit f1d1d33 beside Go over the same beside AWS-LC, cold-mem",
         {"%s %s %s" % (m, c, op): float(r["us"]) / float(every["cold-mem", m, COMMIT, c, op]["us"]) for (t, m, l, c, op), r in every.items() if (t, l) == ("cold-mem", COMMIT + "+go")})
    show("commit f1d1d33 less small-go, P-384 key generation and signing, microseconds",
         {"%s %s" % (m, op): t - us[m, "small-go", c, op] for (m, l, c, op), t in us.items() if (l, c) == (COMMIT, "P-384") and op in ("keygen", "sign")})
    for s in ("warm", "sleep", "cold-mem"):
        show("the way into Go, microseconds, " + s, {"%s %s" % (k[1], k[3]): float(r["us"]) for k, r in every.items() if (k[0], k[4]) == (s, "nothing")})
    six = "sapphire-rapids emerald-rapids granite-rapids zen-4 zen-5 ice-lake".split()
    for lib in (COMMIT, "small-go"):
        for name, ms in (("with IFMA", six), ("without IFMA", [m for m in dict.fromkeys(k[0] for k in us) if m not in six])):
            show("AWS-LC over %s, ECDH, %s" % (lib, name), {"%s %s" % (m, c): us[m, "aws-lc", c, op] / t for (m, l, c, op), t in us.items() if (l, op) == (lib, "ecdh") and m in ms})
    x = {"%s %s %s" % (m, c, op): us[m, "aws-lc", c, op] / t for (m, l, c, op), t in us.items() if l == COMMIT}
    show("AWS-LC over commit f1d1d33, below 1", {k: v for k, v in x.items() if v < 1})
    for s in ("warm", "sleep", "cold-mem", "scalar-1000"):
        show("slowest over fastest process, " + s, {" ".join(k[1:]): float(r["high"]) / float(r["low"]) for k, r in every.items() if k[0] == s and not k[2].endswith("go")})
    show("the same, rows small-go and +go, sleep", {" ".join(k[1:]): float(r["high"]) / float(r["low"]) for k, r in every.items() if k[0] == "sleep" and k[2].endswith("go") and k[4] != "nothing"})
    show("the same, warm, greatest for each core", {m: max(float(r["high"]) / float(r["low"]) for k, r in every.items() if k[:2] == ("warm", m) and k[4] != "nothing") for m in dict.fromkeys(k[1] for k in every)})


if __name__ == "__main__":
    for part in (scalar_fields, vector_fields, assembly, orders, arm, prefetch, measures, implementations, loaded, versus, scenarios):
        part()
