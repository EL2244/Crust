"""Figures in the files on the engine on seeds that the linked outputs do not print: seed-engine-dealt.md, -falls-quantum.md, -large.md and -large-adaptive.md in proofs/.

Run: python3 seed_engine_c.py      (seconds)
Terms are base-2 logarithms. Inputs are read from the outputs and rows named below. The bounds are those of falls_quantum_terms.py and large_adaptive_costs.py, with the count of keys put where the theorems have it.
As there, advantages are put to zero or priced as a search for 32 bytes, and the counts of batches, attempts under one key and classical calls stay as the number of keys grows.
"""
import re
import sys
from math import log2
from pathlib import Path

NOTE = Path(__file__).resolve().parents[3]
COSTS = next((NOTE / "code" / "calc").glob("*/falls_quantum_terms.py")).parent      # the folder of the scripts and outputs named here
bad = []


def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text)
    bad.extend([] if ok else [text])


def load(name, stop, changes, skip=()):
    """The definitions of a script up to a mark, less the spans to skip, with the listed changes of its text."""
    text = (COSTS / name).read_text().split(stop)[0]
    for start, end in skip:
        text = text[:text.index(start)] + text[text.index(end):]
    for old, new in changes:
        assert text.count(old) == 1, old
        text = text.replace(old, new)
    space = {"__file__": str(COSTS / name), "__name__": name}
    exec(text, space)
    return space


def cross(fn, search):
    """log2 of the count at which a bound reaches the search among challenges."""
    lo, hi = 0.0, 100.0
    for _ in range(40):
        lo, hi = (lo, (lo + hi) / 2) if fn((lo + hi) / 2) > search else ((lo + hi) / 2, hi)
    return lo


out = lambda name: (COSTS / name).read_text()

print("1. seed-engine-dealt.md, 12 corrupt among 25; inputs from seed_dealt_costs.out")
text = out("seed_dealt_costs.out")
sent, got = map(float, re.search(r"keys of 2 \|.*bits a gate: sent ([\d.]+), received ([\d.]+)", text).groups())
both, atlas, hyy = sent + got, 2 * 5 * 25, 18 * 25 + 60      # ATLAS: two elements of five bits per party; Hu, Yang and Yu: 18n + 60 bits
check("comparison, bits moved for a gate on pair keys: %.1f for a party, %.0f among 25, against %d and %d" % (both, 25 * both, atlas, hyy), ("%.1f %.0f" % (both, 25 * both), atlas, hyy) == ("4.6 115", 250, 510))
rows = [(int(a), int(b)) for a, b in re.findall(r"\| dealt [\d., ]*?, (\d+), (\d+) \| with inputs", text)]
batch, core = ([25 * f(r[i] for r in rows) / 1e3 for f in (min, max)] for i in (0, 1))
cells = [float(re.search(x, text)[1]) for x in (r"keys of 7: 198,.* \| \d+, ([\d.]+)\n", r"13 of 25, keys of 2, batches of 32: .* \| \d+/(\d+)")]      # the least and the largest received cell of Table 2
sig = [25 * f(cells) / 1e3 for f in (min, max)]
check("the coordinator sends, in MB: %.1f to %.1f for a batch, %.2f to %.2f for a core, %.1f to %.1f for a signature (25 times %.0f and %.0f kB, the ends of Table 2)" % (*batch, *core, *sig, *cells),
      len(rows) == 4 and 10 <= batch[0] < batch[1] <= 12 and 2.1 <= core[0] < 2.2 and 2.4 < core[1] <= 2.5 and "%.1f %.1f" % tuple(sig) == "1.2 19.2")

print("2. seed-engine-falls-quantum.md, limit 2: keys on one set-up, 8 of 25, Q = 2^128, D = 2^64, search 2^-33")
FQ = load("falls_quantum_terms.py", '\nprint("1. Controls', [
    ("own=True, guess=False):", "own=True, guess=False, keys=0):"),
    ("v + T / 2, (s + T + A - 384) / 2)\n    ep", "v + (T + keys) / 2, (s + T + A - 384) / 2)\n    ep"),
    ("add(n, s + T, 2 * T) - 256", "add(n, s + T + keys, 2 * (T + keys)) - 256"),
    ("log2(P) + root(add(xk, xp), add(ek, ep)), n0 + add(b0, cell))", "keys + log2(P) + root(add(xk, xp), add(ek, ep)), keys + n0 + add(b0, cell))")])
one = [FQ["up"](x) for x in (FQ["prf"]("Nunatak", 25, 8, 128, 64, 9), FQ["erasure"](25, 8, 128, 64))]
check("control: one key gives %s and %s, as falls_quantum_terms.out prints" % tuple(one), one == ["-44.8", "-45.9"] and "Nunatak, 8 of 25: -44.8;" in out("falls_quantum_terms.out") and "8 of 25, D 2^64: -45.9 " in out("falls_quantum_terms.out"))
three = [cross(lambda r: FQ["prf"](name, 25, 8, 128, 64, 9, keys=r), -33) for name in ("Nunatak", "plain")]
check("Theorem 3, one set of nine signers: the search is reached at 2^%.1f keys for Nunatak and 2^%.1f for the exact form" % tuple(three), all("%.1f" % x == "12.4" for x in three))
six = [cross(lambda r: FQ["erasure"](25, 8, 128, 64, a, b, P=2.0 ** r), -33) for a, b in ((False, False), (True, False), (False, True))]
check("Theorem 6: at 2^%.1f keys, 2^%.1f priced, 2^%.1f with named inputs" % tuple(six), "%.1f %.0f %.0f" % tuple(six) == "14.4 9 22")
void = (33 - FQ["QT"].THETA, 33 - log2(9))
check("the last term times the keys reaches 1 at 2^%.1f keys under Theorem 6 (factor 1.07) and 2^%.1f under Theorem 3 (P = 9)" % void, "%.0f %.0f" % void == "33 30")

print("3. seed-engine-large.md")
q = 8380417
rings = 2 * 2.0 ** -256 + q ** -11.0      # bits, one ring and residues
link = q ** -9.0 + (q + 1) * 2.0 ** 43 / (2 ** 256 - 1)      # Lemma 4 of seed-engine.md
large = 3 * 2.0 ** (256 - 512) + (2.0 ** 128 + 2.0 ** 80) * 2.0 ** -256 + 2.0 ** 128 * 14 * rings + 2.0 ** 64 * (link + 4 * rings)
check("Theorem 6 at 2^128 calls, 2^80 tests and 2^64 batches: a call %.2f, the link %.2f, the sum %.2f; the link at 2^128 names %.2f" % (log2(14 * rings), log2(link), log2(large), 128 + log2(link)),
      log2(14 * rings) < -248.8 and round(log2(link)) == -190 and -120.9 < log2(large) < -120.8 and round(128 + log2(link)) == -62)
check("own keys among 100 at 2^64 batches: 2^%.1f terms" % (64 + log2(67)), round(64 + log2(67)) == 70)
gate = [(1 + 65 / 67) * 8 / 68, 67 / 100 * 8 / 68]      # section 6: 1 + (M - f - 2) / (M - f) elements sent and (M - f) / M received, of eight bits, for 68 ANDs
check("an AND among 100: %.3f bit sent and %.3f received, as large_engine_costs.out prints; %.0f in and %.0f out at the coordinator" % (*gate, 100 * gate[0], 100 * gate[1]),
      "|| 100: %.3f; %.3f |" % tuple(gate) in out("large_engine_costs.out") and "%.0f %.0f" % (100 * gate[0], 100 * gate[1]) == "23 8")
page = (NOTE / "benchmarks" / "designs" / "seed-engine-large.md").read_text()
run = [8e3 * float(re.search(r'"%s-t67-n100-f33-slots17-rows4194240"></a>\S+ \| ([\d.]+) kB' % x, page)[1]) / 4194240 for x in ("bytes-batch", "in-bytes-batch")]
check("the measured batch of 4,194,240 ANDs (benchmarks/designs/seed-engine-large.md): %.2f bit sent and %.2f received for each" % tuple(run), "%.2f %.2f" % tuple(run) == "0.28 0.13")

print("4. seed-engine-large-adaptive.md, falls under (W), Q = 2^128")
LA = load("large_adaptive_costs.py", "\nx = quantum(25, 8", [
    ("three=False):", "three=False, keys=0):"),
    ("log2((1 + tie * 2 ** -13) / 0.98)", "keys + log2((1 + tie * 2 ** -13) / 0.98)"),
    ("add(nct, m + tie), add(runs + log2(comb(M, 3)), log2(comb(M, 2)), m)", "add(nct, keys + m + tie), add(runs + log2(comb(M, 3)), keys + log2(comb(M, 2)), keys + m)")],
    [("from _large import", "HERE, q, bad"), ("old, P = Large.batch", "link = lambda"), ('print("3. The engine', "root, col, theta")])      # the spans that price bytes
bound = lambda M, f, D, long, r=0, dealt=False: LA["quantum"](M, f, 8, 128, D, True, "W", long, keys=r, links=-1e9 if dealt else r)
small = {(M, D): bound(M, f, D, False) for M, f in ((100, 33), (200, 66)) for D in (40, 20, 0)}
check("short form, one run and one key, at depths 2^40, 2^20 and 1, where the search has -57, -77 and -97: among 100 %.2f, %.2f, %.2f; among 200 %.2f, %.2f, %.2f" % tuple(small.values()),
      (LA["up"](small[100, 40]), LA["up"](small[200, 40])) == ("-57.1", "-56.1") and all(abs(small[M, D] - small[M, 40]) < 0.1 for M, D in small))
for form, long, D, want in (("short", False, 64, 27), ("long", True, 64, 67), ("long", True, 40, 43)):
    first = [next(r for r in range(100) if bound(M, f, D, long, r, dealt) > D + 128 - 225) for M, f in ((25, 8), (100, 33), (200, 66)) for dealt in (False, True)]
    check("%s form, depth 2^%d: the first power of two of keys past the search, generated and dealt, among 25, 100 and 200: %s; among 100 the bound is %.1f at 2^%d keys and %.1f at 2^%d" % (form, D, first, bound(100, 33, D, long, want - 1), want - 1, bound(100, 33, D, long, want), want), set(first) == {want})
print("%d checks failed" % len(bad))
sys.exit(bool(bad))
