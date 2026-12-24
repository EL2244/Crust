#!/usr/bin/env python3
"""Figures of proofs/aggregate-precomputation.md and proofs/aggregate-quantum.md that the scripts behind these pages do not print.

Command: python3 aggregate_precomputation.py
Logarithms are to base 2. Parts A to D take the target, prices and terms of security/recursion-advice.py, and part E the
reductions and prices of aggregate/quantum-terms.py, with the row 2^86 of the record for depth 2^96. The price of filing a call
and the gates of a player are those of Table G1 (security/recursion-sizes.py). Each line ends with the figure of the page."""
import ast
import re
import sys
from math import log2
from pathlib import Path

CALC, bad = Path(__file__).resolve().parents[1], 0


def definitions(name, change=None):
    """The imports, functions and top-level values of a script, without the lines that print or end it."""
    text = (CALC / name).read_text()
    if change:
        assert text.count(change[0]) == 1
        text = text.replace(*change)
    runs = re.compile(r"(?<![\w.])(print|row|check|exit|under)\(")
    keep = [n for n in ast.parse(text).body if isinstance(n, (ast.Import, ast.ImportFrom, ast.FunctionDef))
            or isinstance(n, (ast.Assign, ast.Expr)) and not runs.search(ast.get_source_segment(text, n).replace("sys.exit", "exit"))]
    space = {"__file__": str(CALC / name)}
    exec(compile(ast.Module(keep, []), name, "exec"), space)
    return space


def show(what, x, page, ok, digits=2):
    global bad
    bad += not ok
    print("%-4s %s: %.*f; page %s" % ("ok" if ok else "FAIL", what, digits, x, page))


floor = lambda what, x, n: show(what, x, "2^%d" % n, int(round(x, 2)) == n)
near = lambda what, x, y: show(what, x, "%.1f" % y, "%.1f" % x == "%.1f" % y)

A = definitions("security/recursion-advice.py")
add, calls, line, W = A["add"], A["calls"], A["line"], A["W"]
CALL, DRAWN, PHI, FORGE, LATTICE = A["CALL"], A["DRAWN"], A["PHI"], A["FORGE"], A["LATTICE"]
name, old, seeds, inner, drawn, lin, flat, off = (A[k] for k in "name old seeds inner drawn lin flat off".split())
least = lambda terms, c=67: min(A["bears"](terms, U, c) for U in (1, 11, 12, 17, 20, 28))

print("A. aggregate-precomputation.md, section 4: salts expanded from seeds, least over U up to 2^28")
show("factor of the first bound of Lemma 3.3 on two names", 1.924 * 1.024 ** 2, "2.02", 1.924 * 1.024 ** 2 <= 2.02, 3)
shown = lambda bits: lambda m, g, U: log2(7.5) + m + DRAWN + calls(g) - bits
floor("advice, seeds of 256 bits, the term 7.5 m Q_R Q_h 2^-256", least([shown(256)]), 61)
floor("  the whole bound for registered keys", least([shown(256), name(512, 1), old, seeds(PHI), inner(256)]), 61)
floor("counted work, seeds of 256 bits, Q0 Q_R 2^-256 of Lemma 5.3 over the keys", least([lin(DRAWN, 256)]), 132)
floor("advice, seeds of 320 bits, by the second bound of Lemma 3.3", least([drawn(320), name(512, 1), old, seeds(0.11), inner(320)]), 96)
hop = lambda k, price: lambda x, g, U: k(U) + x + price - LATTICE
floor("counted work, seeds of 320 bits", least([lin(DRAWN, 320), flat(DRAWN - 320), off(512, log2(3)), lin(0, 256), hop(lambda U: U + 1, CALL)]), 186)

print("B. aggregate-precomputation.md, section 2: least price of MLWE at which the hop stays under an eighth of the target")
for what, copies, c in (("Corollaries 7.1 and 7.3, 1,008 positions", lambda U: W, 61), ("Corollary 7.2, U keys", lambda U: U, 67)):
    for size, grow, fixed in (("g + 2^109.3", 0.0, 109.3), ("13.6 g + 2^109.4", log2(13.6), 109.4)):
        x = max(log2(2.07) + copies(U) + 1 + add(fixed, g + grow) - line(g, U, c) + 3 for U in range(29) for g in A["GRID"])
        show("%s, distinguishers of %s gates" % (what, size), x, "at most 2^182", x <= 182)

print("C. aggregate-precomputation.md, counted work: an offline call filed by a plain program, least over U up to 2^28")
S = definitions("security/recursion-sizes.py")
FILE = S["G1"]["filing"]
show("filing one of 2^228 calls in a search tree", S["tree"](228), "allowed 2^20.3", S["tree"](228) <= FILE == 20.3)
for text, p in (("at 2^20.3 gates", FILE), ("at 2^20.3 + 2^17.2 gates", add(FILE, CALL))):
    print("  " + text)
    floor("unregistered keys, Corollary 7.4", least([lin(1, 256), off(443, 2), off(512, 1), lin(W, 256), hop(lambda U: W, p)] + A["table"], 61), 182)
    floor("registered keys, hashed salt", least([lin(1, 256), off(443), off(512, log2(3)), lin(0, 256), hop(lambda U: U + 1, p)]), 184)
    floor("registered keys, drawn salt", least([flat(DRAWN - 443), off(512, log2(3)), lin(0, 256), hop(lambda U: U + 1, p)]), 186)
    floor("the hop of Table 3", least([hop(lambda U: W, p)], 61), 227)
    floor("offline gates in full, unregistered keys", least([lin(W + p, FORGE)], 61), 109)
    floor("offline gates in full, registered keys", least([lin(p, FORGE)]), 113)
    for ns, n in ((65, 184), (64, 183), (62, 181)):
        x = least([lin(1, 256), off(512, 1), lin(0, 256), lambda x, g, U: U + 1 + A["batches"](ns, g) + x + p - LATTICE])
        show("Theorem 6.2 at 2^%d samples per trapdoor" % ns, x, "under 2^184" if ns == 64 else "2^%d" % n, int(round(x, 2)) == n)

print("D. aggregate-precomputation.md, Table 4: 2 m Q 2^-256 per key with quantum calls in Q, on all four targets")
floor("a list, least over U up to 2^28", min(A["qbears"](lambda m, qq, d, qc, U: 1 + m + add(qq, qc) + U - 256, U) for U in (1, 12, 17, 20, 28)), 96)

print("E. aggregate-quantum.md, sections 4, 6 and 8: depth 2^96")
Q = definitions("aggregate/quantum-terms.py")
T = definitions("aggregate/quantum-terms.py", ("min(W, cap) + twice", "d + D_P"))  # each layer takes exactly 2^12 ticks
Q["ROW"][96] = T["ROW"][96] = 86
db, BIG = Q["db"], log2(16128)
level = lambda f: Q["level"](f)[0]
j, a = db.ROWS[86]
show("row 2^86, first term of the error over M (Lemma 4 a)", db.error(86), "under -195", db.error(86) < -195, 1)
load = log2(1.01) - 12 - j * (a + 1) - db.lf(a + 1) + add(56, 12 + j + log2((a + 1) / a))
show("row 2^86, a part overfills the places, over M (Lemma 4 b)", load, "under -202", load < -202, 1)
show("layers at depth 2^96", 96 - Q["D_P"], "at most 86, and at least the 62 slots of 2^82 gates", 82 - Q["G_P"] <= 96 - Q["D_P"] <= 86, 0)
for form, y in (("flat ring", 82.4), ("ring", 82.7)):
    near("bits of the table of H_mat, %d blocks a stream" % Q["MAT"][form]["blocks"], 64 + log2(512 * Q["MAT"][form]["blocks"]), y)
for steps in (54, 56, None):
    text = "2^%d steps" % steps if steps else "no cap on steps"
    for form, U, y in (("flat", 10, 82.2), ("two layers", 10, 79.0), ("flat", BIG, 80.8), ("two layers", BIG, 77.7)):
        near("Theorem 9, %s, %d keys, %s" % (form, round(2 ** U), text), level(lambda w: Q["hidden"](w, 96, form, steps, U)[0]), y)
    for form in ("flat", "two layers"):
        x = Q["hidden"](82, 96, form, steps)[1]["size"][0]
        show("growth of the reduction at 2^82 gates, %s, %s" % (form, text), x, "65", round(x) == 65, 1)
for form, y in (("flat", 84.8), ("two layers", 81.6)):
    near("Theorem 9 with a pass in exactly 2^12 ticks, %s, 2^54 steps" % form, level(lambda w: T["hidden"](w, 96, form, 54)[0]), y)
memory = lambda form: level(lambda w: Q["shown"](w, 96, form, "memory")[0])
plain = lambda form: level(lambda w: min(Q["shown"](w, 96, form, m)[0] for m in ("planted", "table")))
for form in ("flat, digest, small", "registered, small"):
    near("Theorem 6, %s, read memory" % form, memory(form), 90.5)
    near("Theorem 6, %s, plain" % form, plain(form), 90.5)
for form in ("flat", "two layers", "two layers, ring"):
    near("Theorem 8, %s" % form, level(lambda w: Q["hidden"](w, 96, form, "free")[0]), 90.5)
for form in ("flat, digest, large; half", "registered, large"):
    near("Theorem 6, %s, read memory" % form, memory(form), 138.0)
    near("Theorem 6, %s, plain" % form, plain(form), 133.3)
near("Theorems 6 and 8, near category 3, read memory", memory("near category 3"), 137.8)
print("  key search: AES-128 157 - 96 = %d, serial 157 - 73 = %d; AES-192 221 - 96 = %d" % (157 - 96, 157 - 73, 221 - 96))
none = A["bears"]([shown(192)], 1, 67)
bad += none is not None
print("control: seeds of 192 bits bear no advice:", none is None)
sys.exit(1 if bad else 0)
