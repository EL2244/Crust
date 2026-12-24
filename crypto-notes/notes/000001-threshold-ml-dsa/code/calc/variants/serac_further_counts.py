"""Further counts for section 6 of proofs/serac.md, in the model of moulin_cores_costs.py: terms for AES, work that its Table 1 leaves out,
the part of the bytes that nonce, kit and test take, two changes that gain little, and the rates of test and format in the crate's tables and runs.

Run:  python3 serac_further_counts.py      (about a minute)

Terms for AES are given twice: by the rule of part 6 there (all bits at a seed as one stream), and by the streams of the built programs
(code/serac/runs/streams.txt). Work is rough. It is a count in the units of that script, and again at the times of _ring_piece_times.txt
for pieces of ring values. In batches values modulo 16 count at the rate of bits, and residues at the rate of their streams, as there. No built row
folds on slots, so the count for fewer preparers follows section 2 of proofs/seed-engine-packed.md alone. Parts 4 and 5 change the model and price no written form.
"""
import contextlib
import io
import re
import sys
from ast import literal_eval
from math import comb, log2
from pathlib import Path

from ring_piece_times import stored, units

HERE, bad = Path(__file__).resolve().parent, []
TEXT = (HERE / "moulin_cores_costs.py").read_text()


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def changed(text, changes):
    for old, new in changes:
        assert text.count(old) == 1, old
        text = text.replace(old, new)
    return text


def load(text, name, space=None):
    """Runs a part of a script, and gives its names and what it prints."""
    space, out = space or {"__file__": str(HERE / name), "__name__": name}, io.StringIO()
    with contextlib.redirect_stdout(out):
        exec(text, space)
    return space, out.getvalue()


model = lambda *changes: load(changed(TEXT.split('print("1. Controls")')[0], changes), "moulin_cores_costs.py")[0]
M0 = model()
AES, SE = M0["CO"].AES, M0["PK"]["SE"]
ROWS = [(f"{f + 1} of {2 * f + 1} alone", "Seeds", (2 * f + 1, f, f + 1), True, {}) for f in (2, 4, 8, 12)] + [(f"{2 * f + 1} sign", "Seeds", (2 * f + 1, f, 2 * f + 1), False, {}) for f in (8, 12)] + [
    ("9 of 13 on slots", "Slots", (13, 4, 9, 5), False, dict(nonces=35)), ("17 of 25 on slots", "Slots", (25, 8, 17, 9), False, dict(nonces=36)), ("nine of 25 alone on slots", "Slots", (25, 8, 9, 9), True, dict(nonces=36, tops=("binary",)))]
plans = lambda m, row: m["rows"](m[row[1]](*row[2]), row[3], **row[4])
two = lambda m, row: m["pick"](plans(m, row), 9.4 if row[3] else 8.2)      # the limits on rounds for two stages in Table 1
BASE = {row[0]: two(M0, row) for row in ROWS}
BIG = [row for row in ROWS if row[2][0] == 25]

print("1. The term for AES, log2")
six = 'print("\\n6. The term' + TEXT.split('print("\\n6. The term')[1].split('print("\\n7. Work')[0]
exact = [("term = lambda bits: ceil(log2(2 * (bits / 128) ** 2) - 129)", "term = lambda bits: round(log2(2 * (bits / 128) ** 2) - 129, 2)"), ("term(first) == -89", "ceil(term(first)) == -89")]
read = lambda out: {x[1]: [float(y) for y in x[2].split()[:3]] for x in (re.match(r" +(.*?) (-\d.*)", line) for line in out.splitlines()) if x}
small, large = (read(load(changed(six, exact + more), "", dict(M0))[1]) for more in ([], [("term(36 * 1280", "term(128 * 1280"), ("term(256 * (KIT", "term(1024 * (KIT")]))
KEYS = load((HERE / "moulin_cores_keys.py").read_text().split("window = [")[0], "moulin_cores_keys.py")[0]
one = lambda M, f, tags: log2(2 * (KEYS["row"](M, f, tags)[6] / comb(M - 1, f) / 128) ** 2) - 129
print("   as one stream: 36 and 128 nonces; 256 and 1,024 kits; a run of key generation")
for name, _, (M, f, *_), alone, _ in BIG:
    print("      %s: %.1f, %.1f; %.1f, %.1f; %.1f" % (name, small[name][1], large[name][1], small[name][2], large[name][2], one(M, f, alone)))
x = BASE["13 of 25 alone"]
said = lambda x, what: float(re.search(what.replace("#", r"([\d.]+)"), x["at"])[1])
void = 13 * 1536 / M0["Q"]
tries = (said(x, "# attempts") + 1) / (1 - void)
share = said(x, "# cores") / tries + void      # new cores for an attempt in the mean
mean = read(load(changed(six, exact + [('n * (core["stream"] + att["stream"])', f'n * ({share} * core["stream"] + att["stream"])')]), "", dict(M0))[1])
print("   over 2^64 signatures at 13 of 25 if no batch fails: %.1f with %.2f new cores for an attempt, as in the mean, and %.1f with new cores only" % tuple(
    y for t in (mean, small) for y in (64 + log2(sum(n * 2 ** b for n, b in zip((tries / 128, x["made"][0] / 36, x["made"][2] / 256), t["13 of 25 alone"]))), share))[:3])
BUILT = {(x[0], x[1]): [float(y) for y in x[2:]] for x in (line.split(" | ") for line in (HERE / "../../serac/runs/streams.txt").read_text().splitlines()[2:])}
rise = lambda a, b: [BUILT[row, b][4] - y[4] for (row, what), y in BUILT.items() if what == a]
print("   in the built programs 128 nonces add %.1f to %.1f bits, and 1,024 kits %.1f to %.1f" % tuple(g(x) for x in (rise("36 nonces", "128 nonces"), rise("256 kits", "1024 kits")) for g in (min, max)))


def key(N, f, tags, folds, masks=256 * 44):
    """Bytes of the three streams of key generation. A tag key has 256 elements of F and 24 of K at each seed without its owner, and its products one mask each."""
    source, mask, blind = BUILT[("5 of 5", "a key") if folds else ("17 of 25", "a key")][:3]
    return source + tags * (N - f) * (256 * 44 + 24 * 32), mask + tags * N * masks, blind * N / (5 if folds else 25)


streams = lambda x: log2(2 * sum((y / 16) ** 2 for y in x)) - 129
near = lambda **o: all(abs(a / b - 1) < 0.01 for t, N in ((2, 3), (3, 5), (5, 9)) for a, b in zip(key(N, t - 1, 1, True, **o), BUILT[f"{t} of {N}", "a key"]))
check("the count for keys with tags meets the three streams of the built rows 2 of 3, 3 of 5 and 5 of 9 within 1%", near())
check("control: it does not with no masks for the products", not near(masks=0))
print("   a run of key generation by streams:", "; ".join("%s %.1f" % (name, streams(key(M, f, alone, M <= 3 * f))) for name, _, (M, f, *_), alone, _ in BIG),
      "| on the built rows at most %.1f" % max(y[4] for (_, what), y in BUILT.items() if what == "a key"))

print("\n2. Core-seconds for ring values in a later signature: pieces as the model holds them | left out: words of 32 bits under folds; whole elements for nonces; for kits; pieces of kits on five coordinates; all | the model's total, and with these")
UNIT, TIMED = units(), stored()
UNIT[5, 64] = UNIT[8, 64] * 5 / 8
NARROW = 4      # lifted bits of a place modulo 2^16 or less


def elements(e, rows, products):
    """Elements of a check ring that a batch draws: masks and blinds. With no fold a target has one blind, held in all slots.
    With folds there are the masks of levels, a last mask in each slot, and for a target one blind more in each slot."""
    slots = round(1 / e.show)
    if e.opt.get("flat"):
        return 0, e.M
    levels = SE["values"](SE["batch"](e.M, e.f, int(rows / slots), 0, int(products / slots), l=260)["blocks"][1])
    return levels + slots, (slots + 1) * e.M


def whole(e, rows, products, n, t):
    """Nanoseconds at one seed for these elements, less what the model holds for them beside one stream each: n bits for each further slot of the
    first blind. With folds it draws no stream for further last masks and blinds, which are added here."""
    (masks, blinds), slots, bit = elements(e, rows, products), round(1 / e.show), n / AES * 1e9
    held = masks + blinds + (slots - 1) * min(blinds, e.M)      # products for each number of an element, over all slots
    further = 0 if e.opt.get("flat") else (slots - 1) * (e.M + 1)
    return (256 if e.opt.get("flat") else 260) * (held * t + (further - (slots - 1) * e.M) * bit)


def ring(e, x, t):
    (nonces, batches, kits), w, each = x["made"], 8 if e.show < 0.12 else 5, e.keys * 1e-9
    held, size = nonces * 1280 * ((4 * t[w, 16] + 2.2 * t[w, 32]) * each + 16e-6) + kits * 42 * t[8, 64] * each, nonces / batches
    return held, [(not e.opt.get("flat")) * nonces * 1280 * NARROW * (t[w, 32] - t[w, 16]) * each, batches * whole(e, 1280 * 91 * size, 1280 * (6 * size + 1), 17, t[w, 32]) * each,
                  kits / 256 * whole(e, M0["KIT"]["gates"] * 256, 41 * 256, 41, t[w, 64]) * each, kits * 42 * (t[w, 64] - t[8, 64]) * each]


made = {row[0]: (M0[row[1]](*row[2]), BASE[row[0]]) for row in BIG}
for label, t in (("in the units", UNIT), ("at the measured times", TIMED)):
    print("  ", label)
    for name, (e, x) in made.items():
        (held, out), total = ring(e, x, t), x["secs"] + ring(e, x, t)[0] - ring(e, x, UNIT)[0]
        print("      %s: %.1f | %s; %.1f | %.1f, %.1f" % (name, held, "; ".join("%.1f" % y for y in out), sum(out), total, total + sum(out)))
V = load((HERE / "moulin_variants_costs.py").read_text().split('\nprint("1. Controls")')[0], "moulin_variants_costs.py")[0]
print("   fewer preparers, 17 sign: the model's total; left out in the units, and its share; the same at the measured times")
for M, k in ((25, 9), (23, 7), (22, 6), (21, 5), (20, 4), (19, 3), (17, 1)):
    e = V["slots"](M, 8, 17, k) if k > 1 else V["Seeds"](17, 8, 17)
    x = V["pick"](V["rows"](e, False, nonces=4 * k if k > 1 else 32), 8.2)
    print("      %d prepare, %d slots: %.2g; %s" % (M, k, x["secs"], "; ".join("%.2g, %.0f%%" % (y, 100 * y / x["secs"]) for y in (sum(ring(e, x, t)[1]) for t in (UNIT, TIMED)))))
last = re.search(r"in kits (.*) s in a signature", (HERE / "moulin_cores_costs.out").read_text())[1]
check("the first column in the units is the " + last + " s of that script", ", ".join("%.0f" % ring(*y, UNIT)[0] for y in made.values()) == last)
small_rows = (("5 of 9", M0["Seeds"](9, 4, 5)), ("9 of 13", M0["Slots"](13, 4, 9, 5)), ("17 of 25", M0["Slots"](25, 8, 17, 9)))
sizes = (("36 nonces", 1280 * 91 * 36, 1280 * (6 * 36 + 1), 1024), ("256 kits", M0["KIT"]["gates"] * 256, 41 * 256, 2048))      # an element reads 256 numbers of 4 or 8 bytes
blinds = lambda more: all(BUILT[name, what][2] == (elements(e, a, b)[1] + more) * (size + 32) for name, e in small_rows for what, a, b, size in sizes)
check("the blinds are those of the built batches of nonces and kits at 5 of 9, 9 of 13 and 17 of 25, with one of 32 bytes beside each", blinds(0))
check("control: one more is not", not blinds(1))
masks = [(elements(small_rows[0][1], a, b)[0], (BUILT["5 of 9", what][1] - BUILT["7 of 10", what][1]) / size) for what, a, b, size in sizes]
check("masks of levels at 5 of 9 number %d and %d, and the built batches read as much as %.0f and %.0f more than with no fold, masks over K included" % tuple(y for x in zip(*masks) for y in x), all(0.85 < a / b < 1.05 for a, b in masks))
source = lambda narrow: 36 * (1280 * (65 / 8 + narrow * 2 + (6 - narrow) * 4) + 256 * 4)
check("four lifted bits of a place read two bytes and two read four: %d bytes of sources for 36 nonces, as built; control: %d with three and three" % (source(NARROW), source(3)), source(NARROW) == BUILT["5 of 9", "36 nonces"][0] != source(3))

print("\n3. A release of the second kind, after the message: bytes at a mean seed | seconds for streams, further slots and the label; for products on residues; for products on a ring top as words of 16 bits | for a signature with the first three terms, with all, and with products at the measured times")
K, F, P = 32, 44, 48      # bytes that an element reads (specs/seed-engine.md and specs/serac.md, section 1)


def release(M, f, share):
    """Elements for the first wire, over F, over P and for the last wire. Blinds come from all seeds, and the keys of a keeper from this share of them."""
    return (f + 1) * (1 + share)


read_by = lambda n, top=K: n * (top + F + P + K)
built = {name: (read_by(release(M, f, 1)), BUILT[name, "a release"][3]) for name, M, f in (("7 of 10", 10, 3), ("9 of 13", 13, 4), ("17 of 25", 25, 8))}
check("a seed that lacks no keeper reads %s bytes, as in the built release within 2%%" % ", ".join("%d (%d)" % x for x in built.values()), all(abs(a / b - 1) < 0.02 for a, b in built.values()))
check("control: with no keys it reads half", abs(read_by(release(25, 8, 0)) / built["17 of 25"][1] - 0.5) < 0.02)
for name, M, f, slots in (("17 of 25 on slots", 25, 8, 9), ("25 sign", 25, 12, 1)):
    x, seeds = BASE[name], comb(M - 1, f)
    n = release(M, f, (1 + f * (M - 1 - f) / (M - 1)) / (f + 1))      # the busiest party is a keeper, and all its seeds give its own keys
    for top in sorted({x["profile"][2], "binary"}):
        size = read_by(n, 130 if top == "ring" else K)
        parts = (8 * size * seeds / AES, 8 * (slots - 1) * (f + 1) * K * seeds / AES, SE["LABEL"] * seeds)
        more = [tuple(n * y * 1e-9 * seeds for y in (11 * t[1, 23] + 6 * t[1, 49], (top == "ring") * 260 * t[5, 16])) for t in (UNIT, TIMED)]
        print("   %s, %s top: %.0f | %.2f, %.2f, %.2f; %.2f; %.2f | %.1f, %.1f, %.1f" % (name, top, size, *parts, *more[0], *(sum(parts + y) * x["made"][0] for y in ((), *more))))

print("\n4. With no nonce, kit or test, and one attempt ahead: kB sent (by a helper)/received at the rounds, in two and in three stages | the model in two stages | kB and share of its bytes that nonce, kit and test take. Helpers send no noise here")
BARE = model(("test, fit = exp(-LEVEL * B) * (1 - exp(-circle / 64)) * 64 / circle,", "test, fit = 1.0,"), ("kn, nb = (0, 1e9) if box else (kn, nb)", "kn, nb, fresh = 0, 1e9, 0"),
             ("last * (e.check(top)[0] + 7) + calls * (70 + 70 * T + 3680)", "last * e.check(top)[0] + calls * 3680"), ("more + kn * 70 * (T + 1) * 8 * e.keys, 2", "more, 1"),
             ("(33 + 37 + 33 + (130", "(33 + (130"), ("+ last * 7 + calls * (keys + 3680)", "+ calls * (keys + 3680)"))
for row in ROWS:
    x, res = BASE[row[0]], plans(BARE, row)
    y = [M0["pick"]([z for z in res if z["plan"] == (s, 1)], 99) for s in (2, 3)]
    print("   %s | %s; %s | %s | %.1f, %.0f%%" % (row[0], *map(M0["show"], (*y, x)), x["kB"] - y[0]["kB"], 100 - 100 * y[0]["kB"] / x["kB"]), flush=True)
row = ROWS[4]
x = BASE[row[0]]
y = M0["pick"](BARE["rows"](BARE["Seeds"](*row[2]), False, only=x["profile"]), 99)
test, e, (nonces, batches, kits), KIT = said(x, "test #"), M0["Seeds"](*row[2]), x["made"], M0["KIT"]
fixed = batches * M0["batch"](e, 1280 * 91 * 32, 17, 1280 * (6 * 32 + 1))["sent"] + kits / 256 * M0["batch"](e, KIT["gates"] * 256, 41, 41 * 256)["sent"]
rest = x["kB"] - nonces * said(x, "a nonce #") - (nonces * 9 * (37 + 33) + kits * (KIT["gates"] + KIT["lifts"]) / 8 + fixed) / 1e3      # a release has two values toward each keeper that serve the test
check("17 sign, on the same cells: %.1f kB, within 2%% of the rest of the model's parts times the rate of the test (%.1f); control: %.1f with no such factor" % (y["kB"], rest * test, rest), abs(y["kB"] / (rest * test) - 1) < 0.02 < 0.05 < abs(y["kB"] / rest - 1))
RC, engines = M0["PK"]["RC"], (("5 of 9", SE["variant"](SE["Rounding"], 9, 4, 5)), ("13 of 25", SE["variant"](SE["Rounding"], 25, 12, 13)), ("17 of 25 on slots", M0["PK"]["SlotRounding"](25, 8, 17, 9)))
print("   the capped window in its own model, batches of 32, kB at rounds with no stages and with stages where they save bytes:",
      "; ".join("%s %s" % (name, ", ".join("%.0f at %.1f" % (x["kB"], x["rounds"]) for x in (RC.window(e, 196, lean=s) for s in (False, True)))) for name, e in engines))

print("\n5. kB sent in two stages: the model; with 58 and 56 compared bits; with a free and exact test on hints before Release, and the share of releases that it saves")
short = [model(("1.7, 9.05, 60,", f"1.7, 9.05, {t},")) for t in (58, 56)]
HINT = model(("1 / (test * fit), (a + ahead)", "hint / (test * fit), (a + ahead)"))
gain = []
for row in ROWS:
    x, y = BASE[row[0]], [two(m, row) for m in (*short, HINT)]
    same = M0["pick"](HINT["rows"](HINT[row[1]](*row[2]), row[3], only=x["profile"], **row[4]), 99)
    gain.append([x["kB"] - z["kB"] for z in y] + [100 * (1 - z["kB"] / x["kB"]) for z in y] + [100 * (1 - same["made"][0] / x["made"][0])])
    print("   %s: %.1f; %.1f, %.1f; %.1f, %.1f%%" % (row[0], x["kB"], *(z["kB"] for z in y), gain[-1][6]), flush=True)
gates = lambda n: BASE["17 sign"]["made"][0] * 1280 * n / 8e3
check("where 17 sign, two and four gates of a place take %.2f and %.2f kB, the first two gains within 5%%; control: three take %.2f" % (gates(2), gates(4), gates(3)), all(abs(gain[4][i] / gates(n) - 1) < 0.05 < abs(gain[4][i] / gates(3) - 1) for i, n in enumerate((2, 4))))
check("the test on hints saves no more releases than the format refuses", all(0 < g[6] <= 100.05 - 100 * said(BASE[row[0]], "format #") for g, row in zip(gain, ROWS)))
print("   saved at most: %.1f, %.1f and %.1f kB, or %.1f, %.1f and %.1f%%; %.1f%% of the releases" % tuple(max(c) for c in zip(*gain)))
lost = {int(x[1]): x[2] for x in re.finditer(r"^   (\d+), 1.7 \| [\d.]+ \(\d+\), ([\d.]+)", (HERE / "moulin_cores_table.out").read_text(), re.M)}
print("   bits lost at 2^-192 with 60, 58 and 56 compared bits, at k = 320 on five shifts (moulin_cores_table.out):", ", ".join(lost[t] for t in (60, 58, 56)))

print("\n6. The chance that the test passes on a shift of zero, summed over the tables of the coin and the cells in code/serac, at the scales 320, 384 and 480")
CRATE = HERE / "../../serac/src"
data = (CRATE / "tables/data.rs").read_text()
DIGITS, TOP = (literal_eval(re.search(name + r": .*? = (\[.*?\]);", data, re.S)[1]) for name in ("DIGITS", "TOP"))
under, level = map(int, re.search(r"\((\d+) \* 64 \* d as u128 \+ (\d+) \* P as u128\)", (CRATE / "kits.rs").read_text()).groups())


def passes(row, top=1, n=4096):
    mass = [[0.0] * 16 for _ in range(10)]
    for m, cells in zip(mass, DIGITS[row]):
        for j, (below, alias) in enumerate(cells):
            keep = 1 if alias == j else below / 2 ** 47
            m[j] += keep / 16
            m[alias] += (1 - keep) / 16
    total, high = 0, top * TOP[row] / 2 ** 47
    for i in range(n):      # D runs over one of the 64 cells, in units of 1 / 128 n, and the coin must reach the first cell that passes
        first = -(-(under * (2 * i + 1) + 2 * n * level) // (2 * n * under))
        y, tail, equal = (2 * n * first - 2 * i - 1) * 2 ** 41 // (128 * n), 0, 1
        for g in range(9, -1, -1):
            tail, equal = tail + equal * sum(mass[g][(y >> 4 * g & 15) + 1:]), equal * mass[g][y >> 4 * g & 15]
        total += high + (1 - high) * (tail + equal)
    return total / n


want = [float(x) for x in re.findall(r"\| (0\.\d+), 0\.\d+ \|", (HERE / "moulin_cores_table.out").read_text())]
check("%.4f, %.4f and %.4f, the means that moulin_cores_table.py gives" % tuple(map(passes, range(3))), [round(passes(r), 3) for r in range(3)] == want)
check("control: with no top bit %.2f, %.2f and %.2f" % tuple(passes(r, 0) for r in range(3)), all(abs(passes(r, 0) - x) > 0.1 for r, x in enumerate(want)))

print("\n7. The long runs of code/serac/runs/longer.txt on fresh keys, summed, beside the model on the cells and scales of the built rows: kB sent, received and attempts | the test; the format; the deviation of z")
runs = [x.split(" | ") for x in (HERE / "../../serac/runs/longer.txt").read_text().split("On the seeds")[0].splitlines() if x[:1].isdigit()]
far = []
for name, (T, h, r, r2, k) in {"3 of 5": (3, 1, 10, 9, 480), "5 of 9": (5, 1, 10, 10, 384), "5 of 5": (5, 3, 10, 10, 480), "5 of 7": (5, 3, 10, 10, 480), "7 of 10": (7, 4, 10, 10, 480), "9 of 13": (9, 5, 10, 10, 480)}.items():
    signed, passed, tested = (sum(c) for c in zip(*([int(x[1]), *map(int, re.search(r"(\d+) of (\d+)", x[5]).groups())] for x in runs if x[0] == name and len(x) == 7)))
    step = k * M0["Q"] / 2 ** 17
    width = (step ** 2 * (9 + T * M0["SD2"] / h) + T * 32 * 1183 ** 2 / h) ** 0.5
    fit = (1 - 2 * M0["ndtr"](-(2 ** 19 - 196) / width)) ** 1280 * M0["hints"]((T * 1200 ** 2 / h + M0["CO"].noise(T, r, r2) ** 2) ** 0.5, 200)[0]
    pairs = [(a / b, (a / b * (1 - a / b) / b) ** 0.5, c) for a, b, c in ((passed, tested, passes((320, 384, 480).index(k))), (signed, passed, fit))]
    far.append([abs(a - c) / b for a, b, c in pairs] + [abs(pairs[0][0] - passes(1 if k == 480 else 2)) / pairs[0][1]])
    means = [sum(int(x[1]) * float(x[i].split()[0]) for x in runs if x[0] == name and len(x) == 7) / signed for i in (2, 3, 4)]
    print("   %s, %d signatures: %.1f, %.1f, %.2f | %s; %s (%.0f)" % (name, signed, *means, "; ".join("%.4f +- %.4f (%.4f)" % x for x in pairs), ", ".join(x[2][2:] for x in runs if x[0] == name and len(x) == 3), width))
check("all shares lie within two binomial errors of the model", max(max(x[:2]) for x in far) < 2)
check("control: the test of each row lies over four errors from the chance at the other scale", min(x[2] for x in far) > 4)
sys.exit(1 if bad else 0)
