"""Figures on Serac: the far end and the work of honest parties (proofs/serac-keys.md), counts and streams for large groups
(proofs/serac-large.md, proofs/serac-large-keys.md), the bound beside key-only forgery (proofs/serac-quantum-as-specified.md)
and the chance that a loop does not sign (proofs/serac-resets-as-specified.md).

Run:  python3 serac_keys.py        (a few seconds)

Inputs are read from stored outputs of calc/, and the terms of part 5 from the rules of two scripts in calc/variants. Chances are base-2 logarithms.
"""
import contextlib
import io
import re
import sys
from math import ceil, comb, expm1, log, log2
from pathlib import Path

CALC, Q, bad = Path(__file__).resolve().parent.parent, 8380417, []
out = lambda name: (CALC / (name + ".out")).read_text()
add = lambda *x: max(x) + log2(sum(2.0 ** (y - max(x)) for y in x))
up = lambda x, n=1: ceil(x * 10 ** n - 1e-9) / 10 ** n


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    bad.extend([] if holds else [name])


def rules(name, mark):
    space = {"__file__": str(CALC / name), "__name__": "rules"}
    with contextlib.redirect_stdout(io.StringIO()):
        exec((CALC / name).read_text().split(mark)[0], space)
    return space


print("1. serac-keys.md, limits: the far end before the guess of the key (the term of serac-as-specified.md, section 6, at 2^68 attempts and kits, 2^128 calls, T = 25)")
far = lambda keys: 25 * 2.0 ** (68 - 89) / log(2) + add(keys - 217, 1 + 68 + add(128, 68) - 3072, 1 + 68 - 167)
check("for 1 to 2^62 runs the term passes 2^-98 by %.6f bit at most" % (far(62) + 98), -98 < far(0) <= far(62) < -97.9999)
check("control: at 2^119 runs it is 2^%.1f" % far(119), far(119) > -97.1)

print("2. serac-keys.md, section 3: the work of honest parties at 17 of 25 on streams from Keccak")
work = out("variants/streams_keccak_work")
one, four = map(float, re.search(r"Serac, 17 of 25: [\d.]+, ([\d.]+), ([\d.]+)", work).groups())
slow, fast = map(float, re.search(r"at ([\d.]+) and at ([\d.]+) GB/s", work).groups())
gb = (one - four) / (1 / slow - 1 / fast)
calls = log2(gb * 1e9 / 136)      # 136 bytes for a permutation
signs = float(re.search(r"for all keys 2\^([\d.]+)", out("variants/serac_as_specified"))[1])
price = float(re.search(r"\| gates \| ([\d.]+)", out("margins/tables"))[1])
gates = calls + log2(25) + signs + 18      # 2^18 gates for a call, the model Gates of security/margins.md
check("%.0f GB from %.0f and %.0f core-seconds at %.2f and %.2f GB/s, or 2^%.1f permutations" % (gb, one, four, slow, fast, calls), round(gb, -1) == 170 and round(calls) == 30)
check("25 parties and 2^%.1f signatures take 2^%.1f gates, and less the %.1f bits of ML-DSA-65 the plateau is 2^%.1f" % (signs, gates, price, gates - price), round(gates) == 118 and ceil(gates - price) == -85)
secs = lambda row: float(re.search(row + r" \|.*\n.*, (\S+) core-seconds", out("variants/moulin_cores_costs"))[1])
base = float(re.search(r"Serac, 17 of 25: ([\d.]+)", work)[1])
more = [log2(secs(row) / base) for row in ("25 sign, 12 corrupt", "13 of 25")]
check("with 12 corrupt the counts on AES are %.1f and %.1f bits above the %.0f core-seconds at 17 of 25" % (*more, base), all(round(x) == 2 for x in more))

print("3. serac-large.md, section 6: pair keys, from moulin_large_costs.out")
ROWS = {}
for T, M, k, a, cores, nonces, kits, parts in re.findall(r"(\d+) of (\d+), GF\S+ (\d+) slots, keys of 2 .*\n.*ahead 1; (\S+) attempts, (\S+) cores, (\S+) nonces, (\S+) kits;.*\n +parts: (.*)", out("variants/moulin_large_costs")):
    T, a, void = int(T), float(a), int(T) * 1536 / Q
    tries = (a + 1) / (1 - void)      # one attempt ahead; a void attempt drops its blocks
    ROWS[int(M)] = dict(T=T, k=int(k), a=a, void=void, tries=tries, cores=float(cores) + tries * void, nonces=float(nonces), kits=float(kits),
                        down={p.split()[0]: float(p.split("/")[1]) for p in parts.split(", ")})
x = ROWS[100]
check("67 of 100: an attempt is void with %.4f, so a signature takes %.2f attempts (%.2f, one ahead, void ones) and %.2f cores" % (x["void"], x["tries"], x["a"], x["cores"]), (round(x["tries"], 1), round(x["a"], 1), round(x["cores"], 1)) == (4.8, 3.7, 2.9))
for M, printed in ((25, 2.1), (100, 8.5)):
    x = ROWS[M]
    whole, ahead = sum(x["down"].values()), sum(v for p, v in x["down"].items() if p not in ("top", "low", "release", "z"))
    sent, room = (x["T"] * whole + (M - x["T"]) * ahead) / 1e3, 0.05 * (9 * x["T"] + 6 * (M - x["T"])) / 1e3      # each part is printed to 0.05 kB
    check("among %d the coordinator sends %d x %.1f kB to signers and %d x %.1f to helpers, %.2f MB, within %.2f" % (M, x["T"], whole, M - x["T"], ahead, sent, room), printed - 0.1 < sent and sent + room < printed)

print("4. serac-large-keys.md, size: streams from AES among 100, at 2^62 names, 2^128 calls and 2^20 blocks a stream: hidden keys, the search for one, the factor less 1")
got = {}
for g in (2, 3):
    for twice in (1, 2):
        keys = lambda n: 62 + log2(twice * comb(n, 2) + (g > 2) * comb(n, g) + n)
        got[g, twice] = up(keys(67)), up(add(128, keys(100)) + keys(67) - 256), up(log2(expm1(1.01 * 2.0 ** (keys(67) + 40 - 129))))
        print("     keys of %d, %s for a pair key and name: %.1f, %.1f, %.1f" % (g, ("one stream", "two streams")[twice - 1], *got[g, twice]))
said = {g: tuple(map(float, re.search(r"100 holders, keys of %d: (\S+), (\S+), \S+, (\S+)" % g, out("variants/serac_key_share")).groups())) for g in (2, 3)}
check("control: one stream returns the rows of serac_key_share.out", all(got[g, 1] == said[g] for g in (2, 3)))
check("two streams give 74.2, -53.8 and a factor between 1 + 2^-15 and 1 + 2^-14, and on keys of three -50.3 and under 1 + 2^-11", got[2, 2][:2] == (74.2, -53.8) and -15 < got[2, 2][2] < -14 and got[3, 2][1] == -50.3 and got[3, 2][2] < -11)
streams = out("variants/large_streams")
SERAC = {25: (24, 24, 30, 255), 34: (20, 20, 36, 270), 50: (14, 14, 36, 288), 64: (12, 12, 44, 264), 100: (8, 8, 68, 272)}      # moulin_large_costs.py: cores and attempts in units of the slots, nonces, kits
FRAZIL = {25: (30, 255), 34: (36, 270), 50: (36, 288), 64: (44, 264), 100: (68, 272), 128: (66, 264), 200: (70, 280)}      # tables_large_costs.py: attempts, kits; one kit for an attempt
built = {int(M): float(kb) for M, kb in re.findall(r"of (\d+), [\d.]+ attempts: (\d+),", streams)}
print("     signatures for a batch, the most for other batches and for kits | MB from a pair key on other batches, with all streams of these signatures put on one batch")
signs, most, kits = [], [], []
for M, (c, a, n, k) in SERAC.items():
    x, kb = ROWS[M], float(re.search(r"\n   %d: (\d+)," % M, streams)[1])
    signs.append((max(c * x["k"] / x["cores"], a * x["k"] / x["tries"], n / x["nonces"]), k / x["kits"]))
    most.append(signs[-1][0] * kb * 2 / (2 * M - 1) / 1e3)
    kits.append(signs[-1][1] * kb * 2 / (2 * M - 1) / 1e3)
    print("     Serac among %d, %.0f kB a signature: %.0f, %.0f | %.2f" % (M, kb, *signs[-1], up(most[-1], 2)))
for M, (n, k) in FRAZIL.items():
    a = float(re.search(r"of %d, GF.*keys of 2 .*\n.*; (\S+) attempts" % M, out("variants/tables_large_costs"))[1])
    kb = built[M] if M in built else 1.5 * max(v for m, v in built.items() if m < M)      # where no run counts the streams, half as much again as the most in a smaller group
    signs.append((n / a, k / a))
    most.append(n / a * kb * 2 / (2 * M - 1) / 1e3)
    kits.append(k / a * kb * 2 / (2 * M - 1) / 1e3)
    print("     Frazil among %d, %.0f kB a signature%s: %.0f, %.0f | %.2f" % (M, kb, "" if M in built else " (no run; taken high)", *signs[-1], up(most[-1], 2)))
check("a batch serves %.0f signatures at most, under 170, and a pair key gives %.1f MB at most, under the 4.2 MB of 2^18 blocks" % (max(map(max, signs)), up(max(most + kits))), max(map(max, signs)) < 170 and max(most + kits) * 1e6 < 2 ** 18 * 16)
check("on batches other than kits it gives %.2f MB at most, for Serac among 25, under the 0.79 MB of 2^18 strings of three bytes" % up(max(most), 2), max(most) == most[0] and up(most[0], 2) == 0.55 and 0.55e6 < 3 * 2 ** 18)

print("5. serac-quantum-as-specified.md: the whole bound at Adv_KO = 2^-33, Q = 2^128, D = 2^64, at the best order")
G, loss = rules("variants/serac_quantum_specified.py", '\nprint("1. Controls'), rules("variants/engine_adaptive_serac.py", '\nprint("1. Bits lost')["loss"]
FAR = G["FAR"]


def bound(form, row=(17, 25, 8), adv=-33, **k):
    """The term of key-only forgery joins the far end in Y'. With no guess it has the factor C(N, f)^(1/alpha) of serac-adaptive.md."""
    cells = comb(row[1], row[2]) if form == "late" else 1
    G["FAR"] = add(FAR, adv + loss(-adv, cells, keys=False)[0]) if adv else FAR
    return getattr(G["Game"](*row, **k), form)()


check("control: with no advantage the rule returns -54.4, -35.6 and -49.2 of Table 1", [up(bound(f, adv=None)) for f in ("static", "guess", "late")] == [-54.4, -35.6, -49.2])
print("     the power and the tests cost %.3f bit, at order %d" % loss(33, keys=False))
y = [bound("static"), bound("static", priced=True), bound("late"), bound("late", priced=True), bound("guess"), bound("guess", priced=True)]
check("17 of 25, static %.2f (priced %.2f), no guess %.2f (%.2f), by the guess %.2f (%.2f)" % tuple(y), [up(v) for v in y[:4]] == [-32.7, -32.7, -32.7, -32.6] and round(y[4]) == round(y[5]) == -12)
for row, kind in (((17, 25, 8), "second"), ((5, 9, 4), "first")):
    y = [bound("static", row, keys=n) for n in (30, 32, 33)]
    check("%d of %d, %s kind, static at 2^30, 2^32 and 2^33 keys: %.2f, %.2f, %.2f" % (*row[:2], kind, *y), up(y[0]) == -2.7 and y[1] < 0 < y[2])

print("6. serac-resets-as-specified.md: 2^-257 + 0.9371^L, with the rate of Lemma 4 in gyre-joins.md")
long = lambda L: add(-257, L * log2(0.9371))
first = next(L for L in range(1, 13108) if long(L) < -256)
check("a pass signs with 0.19535 x 0.322 = %.5f, over 0.0629" % (0.19535 * 0.322), 0.19535 * 0.322 > 0.0629 + 1e-6)
check("under 2^-256 from L = %d on, 2^%.1f at 2,750, and 2^%.1f at 814" % (first, long(2750), long(814)), first <= 2750 and ceil(long(814)) == -76)
sys.exit(1 if bad else 0)
