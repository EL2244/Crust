"""The terms of Tables 1 and 3 of proofs/seed-engine-large-adaptive.md ("the count") for the specified run, for proofs/tables-large-keys-adaptive.md.

Run:  python3 large_keys_cells.py        (seconds)

The count takes points of five bits among 25 and a link, whose batch has three binary rings. specs/frazil-large.md takes points of eight bits at all sizes
and the run with no link, where no batch has more than two (section 5 of proofs/frazil-large.md). For this run Theorem 1 drops the link, and puts 2^-263 for
the term on trees, 1.02 on the luck of rows, (1 + 2^-13) / 0.98 on the key and the bytes behind the integers among the keys of the first level.
All formulas are those of large_adaptive_costs.py. Terms are base-2 logarithms, and cells are rounded up as in the two tables. Bytes are not priced here.
"""
import contextlib
import io
import sys
from math import ceil, comb, log2
from pathlib import Path

HERE, bad = Path(__file__).resolve().parent, []
G = {"__file__": str(HERE / "large_adaptive_costs.py"), "__name__": "costs"}
with contextlib.redirect_stdout(io.StringIO()):
    exec((HERE / "large_adaptive_costs.py").read_text().split("\nup = lambda")[0], G)
add, call, counts, inv, link, quantum, rings, sizes, NONE = (G[k] for k in "add call counts inv link quantum rings sizes NONE".split())
STORED = (HERE / "large_adaptive_costs.out").read_text()
WIDTH = {s[0]: s[3] for s in G["SET"]}      # the bits of a point in the count


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def engine(M, f, w, tie):
    """Static, under the guess, and under falls as printed, under (W) and under (F), at 2^128 calls, 2^62 batches and 2^76 tests."""
    g, n0, L, _ = counts(M, f)
    links, n = (NONE, 2) if tie else (62, 3)
    falls = lambda name: add(128 + call(name, w, n0, L, n), log2(f + 1) + 128 - 256, 76 - 256, 62 + add(0 if name == "F" else L, log2(f + 2)) + inv(rings(w, sizes(name, w, n0, L)[0]), n),
                             links + L + link(w, 0 if name == "printed" else L))
    static = add(128 + call("printed", w, 0, 0, n), 128 - 256, 76 - 256, 62 + 2 + inv(rings(w, 0), n), links + link(w, 0))
    return (static, static + g, *map(falls, ("printed", "W", "F")))


def oracle(M, f, w, D, tie):
    """The eight columns of Table 3 at 2^128 queries."""
    x = lambda *a, **k: quantum(M, f, w, 128, D, *a, tie=tie, **k)
    guess = add(*[log2(comb(M, j)) + x(False, "printed", honest=M - j) for j in range(f + 1)])
    return x(False, "printed", False), x(False, "printed"), guess, x(True, "printed", False), x(True, "W", False), x(True), x(True, named=True), x(True, priced=True)


cell = lambda x, tenths: "void" if x > -1 else "%.1f" % (ceil(10 * x - 1e-9) / 10) if tenths else "%d" % ceil(x)
exact = lambda xs: ", ".join("%.2f" % x for x in xs)


def compare(name, old, new, tenths):
    """Prints both rows, and gives the rises of the terms and of the cells, with void cells left out."""
    a, b = ([cell(x, tenths) for x in row] for row in (old, new))
    print("   %s: %s -> %s | cells %s -> %s" % (name, exact(old), exact(new), " ".join(a), " ".join(b)))
    live = [i for i, x in enumerate(a) if x != "void"]
    return [new[i] - old[i] for i in live], [float(b[i]) - float(a[i]) for i in live]


print("1. Controls")
rows = ((25, 8), (50, 16), (100, 33))
check("with the link and the points of the count, these functions return the stored terms of Table 1", all("%d: %.2f; %.2f; %.2f, %.2f, %.2f," % (M, *engine(M, f, WIDTH[M], False)) in STORED for M, f in rows))
check("and those of Table 3", all(any("D 2^%d, %d: %s %s " % (D, M, *c[:2]) in l and "| %s | %s | %s %s %s %s " % tuple(c[2:]) in l for l in STORED.splitlines())
                                  for D in (64, 40) for M, f in rows for c in [[cell(x, True) for x in oracle(M, f, WIDTH[M], D, False)]]))
check("control: with points of eight bits the terms among 25 are not the stored ones", "25: %.2f; %.2f; %.2f, %.2f, %.2f," % engine(25, 8, 8, False) not in STORED)
x = [engine(100, 33, 8, tie)[0] for tie in (True, False)]
check("with no link the static term is 2^%.2f, under the 2^-120.8 of section 5 of proofs/frazil-large.md; control: 2^%.2f with the link is not" % tuple(x), x[0] < -120.8 < x[1])

print("2. Table 1, the engine: static, under the guess, under falls as printed, (W), (F). The count -> eight bits and no link")
one = {M: compare("among %d" % M, engine(M, f, WIDTH[M], False), engine(M, f, 8, True), False) for M, f in rows}
linked = compare("among 25, eight bits with the link and its three rings", engine(25, 8, 5, False), engine(25, 8, 8, False), False)
_, n0, L, _ = counts(25, 8)
print("   bits of the binary rings among 25, as printed, rows under (W) and test: %s -> %s" % tuple([rings(w, x)[0] for x in (0, L, n0)] for w in (5, 8)))
loss = lambda M, f, k: ceil(100 * (0.6875 + log2(k / 0.98) + log2(comb(M, f)) / 256)) / 100
print("   loss at 2^-128:", ", ".join("%d: %.2f -> %.2f" % (M, loss(M, f, 1), loss(M, f, 1 + 2 ** -13)) for M, f in rows))

print("3. Table 3: static short, long; the guess; falls as printed; under (W) short, long; named; priced. The count -> eight bits and no link")
three = {(D, M): compare("D 2^%d, among %d" % (D, M), oracle(M, f, WIDTH[M], D, False), oracle(M, f, 8, D, True), True) for D in (64, 40) for M, f in rows}

print("4. The largest rise, in bits")
print("   among 25, Table 1: term %.2f, cell %d (with the link %.2f, %d); Table 3 at depth 2^64: term %.2f, cell %.1f" % (*map(max, one[25]), *map(max, linked), *map(max, three[64, 25])))
check("among 50 and 100 no cell rises and no loss moves", all(max(x[1]) <= 0 for M in (50, 100) for x in (one[M], three[64, M], three[40, M])) and all(loss(M, f, 1) == loss(M, f, 1 + 2 ** -13) for M, f in rows))
sys.exit(1 if bad else 0)
