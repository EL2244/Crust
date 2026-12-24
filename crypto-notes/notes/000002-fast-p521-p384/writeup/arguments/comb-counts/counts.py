#!/usr/bin/env python3
"""counts.py: counts for the alternatives of chapters 3 to 5, from the formula catalogue, forms.py, lanes.py, out/kernels.csv, the shared assembly and stored timings of test kernels."""
import collections, csv, json, math, os, re, sys
sys.dont_write_bytecode = True
import forms, lanes
HERE = os.path.dirname(os.path.abspath(__file__))
NOTE = HERE + "/../../.."
RESULTS, MACHINES = NOTE + "/bench/ablations/results", ("ice-lake", "granite-rapids", "zen-4")
ASSEMBLY = open(NOTE + "/code/small/asm/machine_x86_64.S").read()
COST = {f["id"]: f["cost"] for f in json.load(open(NOTE + "/formulas/catalogue.json"))["formulas"]}
KERNEL = {(r["curve"], r["backend"], r["formula"]): r for r in csv.DictReader(open(HERE + "/out/kernels.csv"))}
def products(f): return sum({"M": 1, "S": 1, "D": 2}.get(k, 0) * v for k, v in COST[f].items())
def reductions(f): return sum(v for k, v in COST[f].items() if k in "MSD")
def ops(curve, backend, f): return int(KERNEL[curve, backend, f]["operations"])
def timed(machine, file, **want): return next(r for r in csv.DictReader(open(f"{RESULTS}/{machine}/{file}.csv")) if all(r[k] == v for k, v in want.items()))
def head(s): print("\n" + s)


def text(start, end):
    """The mnemonics between a label of the shared assembly and a later line; a call counts under the name of its target."""
    lines = re.search(rf"^{start}:$(.*?)^\s*{end}", ASSEMBLY, re.M | re.S)[1].splitlines()
    return collections.Counter(w[w[0] == "call"] for l in lines if l.startswith("\t") and (w := l.split()))


head("1. Forms of [k]G for P-384 with one multiplier (forms.py), 30 KiB of tables: field operations before the inversion")
print("form                                       a column: multiplications  linear operations   multiplications in all")
form = {k: forms.counts(k) for k in forms.FORMS}
for k, v in form.items():
    print("%-42s %25d %18d %24d" % (k, *v))
jac, run, dbl, lev, col, five = form.values()
assert jac[0] == products("dbl-jac-3m5s") + 4 * products("madd-jac-7m4s")
assert [f[0] for f in (run, dbl, lev, col)] == list(map(products, "chain-column-4-36m10s column-4-doubling-tree-41 column-4-level-doubling-40 column-4-prepared-31m8s".split()))
called = lambda a, b: sum(n for f, n in text("Lfastp384_base_adx_" + a, b).items() if re.match("Lfull384(mul|sqr)", f))
assert col[2] == called("first", r"\w+_next:") + 12 * called("column", r"\w+_end:") + called("end", "ret")       # the routine of gen/base384x.go
print("five tables against four: %.1f%% fewer multiplications; linear operations for each bit of the scalar %.2f against %.2f" % (100 - 100 * five[2] / col[2], five[1] / 35, col[1] / 29))

head("2. Three-point additions against pairs")
print("trees: points, in pairs, with three-point additions, fewer")
for n, a, b in ((5, "tree-5", "tree-5-27"), (6, "tree-6", "tree-6-33"), (8, "tree-8", "tree-8-47"), (12, "tree-12-split", "tree-12-78"), (13, "tree-13", "tree-13-86"), (16, "tree-16", "tree-16-107")):
    print("%4d %4d %4d %5.1f%%" % (n, products(a), products(b), 100 - 100 * products(b) / products(a)))
COLUMN = {4: products("column-4-prepared-31m8s"), 8: products("column-8-pair-39m13s9d"), 12: products("column-12-pair-101"), 5: five[0], 6: products("column-6-three-sums-54")}
print("columns: multiplications for each bit of the scalar, with as many teeth as the number of entries allows;", ", ".join(f"{t} tables {c}" for t, c in COLUMN.items()))
print("entries   pairs: 4      8     12   three points: 5      6   best against best")
for entries in (128, 192, 256, 320, 384, 448, 512, 768, 1024):
    teeth = lambda t: max(t * a + b for a in range(2, 11) for b in range(t) if (t + b) << a - 1 <= entries)
    per = {t: c / teeth(t) for t, c in COLUMN.items()}
    print("%7d %10.3f %6.3f %6.3f %17.3f %6.3f %+18.1f%%" % (entries, *per.values(), 100 * min(per[5], per[6]) / min(per[4], per[8], per[12]) - 100))

head("3. Doubling as two sums in eight lanes (P-384, eight tables of six teeth)")
tree, two = lanes.run(lanes.tree), lanes.run(lanes.pairs)
join = 7 * products("dadd-parabola-mixed-14m4s")
shorts = 3 * products("quad-add-7r4"), 3 * (2 * products("dbl-tangent-4m3s") + products("madd-tangent-7m4s"))
print(f"a tree in each lane (lanes.py): {tree} vector multiplications, then seven steps 2R + A in {join} multiplications")
print(f"two sums in pairs of lanes (lanes.py): {two} vector multiplications, then three steps 4R + A in {shorts[0]} multiplications (quad-add-7r4) or {shorts[1]} (two doublings in seven, an addition in eleven)")
print("no loss if a vector multiplication costs at most %.1f or %.2f multiplications of the final combination" % tuple((join - s) / (two - tree) for s in shorts))
for m in MACHINES:
    kernel = lambda f: float(timed(m, "vector", comparison="chains", curve="P-384", backend="IFMA-512", op="product", form=f)["cycles"])
    v, one = 8 * kernel("one a lane"), kernel("one across lanes")
    print("%-15s test kernels, IFMA-512: vector multiplication %5.1f cycles, one multiplication across lanes %4.1f, ratio %.1f; two sums take %+.0f or %+.0f cycles of %.0f" % (
        m, v, one, v / one, *((two - tree) * v - (join - s) * one for s in shorts), tree * v + join * one))

head("4. One kernel for two multiplications by W or by C")
print("A level of m >= 2 sums has m + 1 multiplications by W (one of them gives C) and m by C, of 8m - 3:", ", ".join(f"{2 * m + 1} of {8 * m - 3}" for m in (2, 4, 8)))
pairs = sum((m + 1) // 2 + m // 2 for m in (4, 2, 1))
print(f"Tree of eight: levels of 4, 2 and 1, {pairs} pairs. Vector operations:")
print("curve backend   product square sum  saved by a pair  tree of eight  saved")
for c, b in dict.fromkeys(k[:2] for k in KERNEL if k[2] == "two-products"):
    M, S, D = (ops(c, b, "field-" + f) for f in ("product", "square", "sum"))
    saved, t = ops(c, b, "two-products") - ops(c, b, "two-products-shared"), COST["tree-8"]
    whole = t["M"] * M + t["S"] * S + t["D"] * D
    print("%s %-9s %7d %6d %3d %16d %14d %5.1f%%" % (c, b, M, S, D, saved, whole, 100 * pairs * saved / whole))

head("5. Sequential additions with a third value in the table (chain-vieta-2m1s3d against chain-add-open-5m2s1d)")
a, b = "chain-add-open-5m2s1d", "chain-vieta-2m1s3d"
print(f"multiplications {products(b)} against {products(a)}, reductions {reductions(b)} against {reductions(a)}, squarings {COST[b]['S']} against {COST[a]['S']}")
print("eight lanes, IFMA-512, vector operations a step: eight reductions, six, saved; by teeth of a table: reading one more value as the handler scan8 does, net, additions more at equal table size")
for c, more in (("P-384", 9), ("P-521", 10)):
    x, y = min(ops(c, "IFMA-512", a), ops(c, "IFMA-512", "chain-add-7m2s")), ops(c, "IFMA-512", b)
    scan = f"Lifma{c[2:]}scan8_"
    group, copies = text(scan + "group", "jg")["vpermi2q"] // 2, text(scan + "block", scan + "group:")["vmovdqa64"] // 2      # for one value; a group has 16 entries
    print("%s %5d %5d %4d (%.0f%%)" % (c, x, y, x - y, 100 - 100 * y / x))
    for teeth in (6, more):
        read = group * 2**(teeth - 1) // 16 + copies
        print("  %2d teeth %4d %+5d (%+.0f%% of a step with its lookup) %+.0f%%" % (teeth, read, read - x + y, 100 * (read - x + y) / (x + 2 * read), 100 * teeth / (teeth - math.log2(1.5)) - 100))
print("scalar test kernels, P-384, 64 entries, cycles: two reductions (timed in a doubling); a step; one more value by byte planes, by 256-bit masks, by 128-bit masks (clang, gcc);")
print("net with byte planes, of a step with its lookup, without the squaring that becomes a multiplication; additions more at equal table size %+.0f%%" % (700 / (7 - math.log2(1.5)) - 100))
for m in MACHINES:
    d = lambda f: float(timed(m, "scalar", comparison="reduction-doubling", form=f)["cycles"])
    look = lambda f: [32 * float(timed(m, "tables", comparison="look-up", op="64 entries", form=f, backend="C " + cc)["cycles"]) for cc in ("clang", "gcc")]
    two, step = d("every product reduced") - d("two folds"), float(timed(m, "scalar", comparison="addition", curve="P-384", form="run of nine")["cycles"])
    print("%-15s %.0f; %.0f; %.0f, %.0f; %.0f, %.0f; %.0f, %.0f; %+.0f%%, %+.0f%%" % (
        m, two, step, *look("planes-128"), *look("masks-256"), *look("masks-128"), *(100 * (v - two) / (step + 2 * v) for v in look("planes-128"))))

head("6. States of the slope plane from which a run-time comb builds its tables, KiB")
# A value takes 48 or 66 bytes, and a state has four. Ten values determine a table of eight odd multiples: three states without their scale and the last scale
# (plane-odd-multiples-15), or two whole states and one value of each state between them. The rows with seven
# bases are the shared method (six bases and the start 2P), and the row with four bases on P-384 is the routine of gen/split384.go.
print("curve  bases states  whole states  values that determine the tables  first state only")
for name, size, bases, states, values in (("P-384", 48, 7, 1, 4), ("P-384", 48, 8, 1, 4), ("P-384", 48, 4, 3, 10), ("P-384", 48, 8, 3, 10),
                                          ("P-521", 66, 7, 1, 4), ("P-521", 66, 4, 4, 10), ("P-521", 66, 8, 3, 10)):
    print("%s %6d %6d %13.2f %33.2f %17.2f" % (name, bases, states, bases * states * 4 * size / 1024, bases * values * size / 1024, bases * 4 * size / 1024))

head("7. Paired windows against one six-bit table on P-521, multiplications")
n = text("Lfastp521avx2_times_windows", r"\w+_chain:")
mul, sqr = n["Lavx2lanes521mul"], n["Lavx2lanes521sqr"]
dbl, add, quad = products("dbl-tangent-4m3s"), products("madd-tangent-7m4s"), 4 * (mul + sqr)
table = products("table-32-five-centres-217") - 1   # the first tangent numerator is given
paired, single = 51 * (10 * dbl + add) + quad + add, 86 * (6 * dbl + add) + table
print(f"paired: 51 windows of {10 * dbl + add}, {mul} + {sqr} in four lanes for the tables and sums (gen/windows521.go), one subtraction: {paired}; in lanes {quad / paired:.3f}")
print(f"single: 86 windows of {6 * dbl + add} and a table of {table}: {single}; additions on the chain 52 against 86")

head("8. Doublings without Z (P-384, IFMA-512, one element across the lanes)")
for f in ("dbl-line3-5m3s", "dbl-line3-without-z"):
    print("%(formula)-20s operations %(operations)s, cycles by ports %(ports)s, by the critical path %(path)s" % KERNEL["P-384", "IFMA-512 row", f])
x, y = (ops("P-384", "IFMA-512 row", f) for f in ("dbl-line3-5m3s", "dbl-line3-without-z"))
later = (ops("P-384", "IFMA-512", "field-product") + 24) / 8    # 24 permutations transpose eight elements of eight limbs
print(f"saved {x - y}; one multiplication in lanes and 24 permutations for eight doublings: {later:.1f} a doubling; net {x - y - later:.1f}, {100 * (x - y - later) / x:.1f}% of a doubling")
row = lambda f, k: float(KERNEL["P-384", "IFMA-512 row", f][k])
t = float(timed("ice-lake", "vector", comparison="chains", curve="P-384", backend="IFMA-512", op="product", form="one across lanes, dependent")["cycles"])
path = row("dbl-line3-without-z", "path") * t / row("field-product-chain", "path")
print("a multiplication that waits for the last one: %.0f cycles by the critical path, %.0f timed on Ice Lake; the path of the doubling scaled by that ratio: %.0f cycles" % (row("field-product-chain", "path"), t, path))
print("larger of ports and scaled path: %.0f cycles with Z, %.0f without; the deferred multiplication %.0f cycles a doubling by ports" % (
    max(path, row("dbl-line3-5m3s", "ports")), max(path, row("dbl-line3-without-z", "ports")), later / 2))
