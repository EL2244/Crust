"""Prices of the signers on cores on the proved engines (proofs/cores-joined.md).

Run:  python3 cores_joined_costs.py              (about six minutes)
      python3 cores_joined_costs.py --controls   the top bits cost nothing; the second check must then fail

Each entry is kB sent by the busiest party / kB received for a later signature, core-seconds and rounds after the message, in batches
of 32 attempts. Engines and searches are those of the cost scripts of the engine and of the signers. The one new count is a schedule
in which an opener sends the top bits of its message first. Schedule 0 sends whole messages, 1 splits those of blocks, 2 those of the nonce too.
"""
import contextlib
import copy
import io
import re
import sys
from math import ceil, comb, log2, sqrt
from pathlib import Path

import numpy as np

import _cores as CO
import _plain_cores as PL

HERE, Q, FREE, bad = Path(__file__).resolve().parent, CO.Q, "--controls" in sys.argv, []
MISS = 1.005      # a place that fails but lies outside the band is found in the last message only


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def part(name, mark):
    space = {"__file__": str(HERE / name), "__name__": name}
    with contextlib.redirect_stdout(io.StringIO()):
        exec((HERE / name).read_text().split(mark)[0], space)
    return space


def split(T, lost, first, last):
    """Least bits for a place that opens first times and is finished last times. The band takes three deviations of the unsent parts on each side."""
    width = lambda r: min(1, (min(T, 6 * sqrt(T / 12)) * 2 ** (23 - r) + lost) / Q)
    return min(first * ((not FREE) * r + width(r) * (23 - r)) + last * (1 - width(r)) * (23 - r) for r in range(3, 23))


def online(T, plan, stages, tops, spent, nonces, ph, low, high, tags, release, rate=1.0):
    """Bytes after the message, nonces spent and rounds. In schedules 1 and 2 the count of hints is tested on the last message."""
    if not plan:
        return 192 * (tops * 4 + spent * 23) + 160 * 23 * nonces + nonces * tags + release, nonces, 2 + spent * stages + nonces
    n, last = MISS * nonces / ph, MISS * rate / ph
    if plan == 1:
        return 192 * (tops * 4 + split(T, low, spent, n)) + 160 * 23 * n + n * tags + release, n, 2 + 2 * spent * stages + n
    return 192 * (tops * 4 + split(T, low, spent, last)) + 160 * split(T, high, n, last) + last * tags + release, n, 2 + 2 * spent * stages + 2 * n + last


GC = part("nunatak_cores_costs.py", "show = lambda")


def nunatak(e, b, bp, r, r2, m, top, digit, stages, plan=0, size=32, among=None, first=0):
    T, (pre, low, masks) = e.T, e.digits(r2)[digit]
    c, y, a = e.core(bp, m, top, pre), e.nonce(b, m), e.attempt(r, r2, top, low, masks)
    lost, void = 32 * 196 + c["cut"] + 16, T * 1536 / Q
    pw, ph, pz = (1 - lost / Q) ** 1536, GC["hints"](CO.noise(T, r, r2), lost), (1 - (16 * 196 + y["cut"]) / Q) ** 1280
    A = 1.003 / (pw * ph * pz) * (MISS if plan else 1)
    made, spent = (A + 1) / (1 - void), A * CO.opened(pw, stages)
    on, nonces, rounds = online(T, plan, stages, A + 1, spent, 1.003 / pz, ph, lost, 16 * 196 + y["cut"], e.check(top)[0], 160 * ceil(log2(72 * T)), 1.003)
    cores = spent + made * void
    if first:
        size, signs = first, 1 - (1 - 1 / A) ** first
        made, cores, nonces = first / signs, first * (1 + (1 / signs - 1) * cores / A), first * (1 + (1 / signs - 1) * nonces / A)
    per = made / size
    fx = e.batch((1536 * (cores * c["rows"] + made * a["rows"]) + 1280 * nonces * y["rows"]) / per, (1536 * cores * c["leaves"] + 1280 * nonces * y["leaves"]) / per)
    fx["sent"] += size * e.tags_ahead(top)
    fx["stream"] += size * e.tags_ahead(top) * 8 * (e.elt if e.g else e.keys)
    if among:
        a, on, e = dict(a, signer=a["signer"] * T / among), on * T / among + 32 * T, copy.copy(e)
        e.T = among
    return (*e.total([(c, cores, 1536), (a, made, 1536), (y, nonces, 1280)], on, fx, per), rounds + bool(among), A, cores, nonces, on / 1e3, (b, bp, r, r2, m["k"]))


reader, source = GC["price"], (HERE / "_plain_cores.py").read_text()
GC["price"] = nunatak
OLD = """    on = 192 * (made * 4 + cores * 23) + 160 * 23 * nonces + (non if parts == 1 else 1) * e.check("binary")[0] + 160 * release\n    spent = cores\n"""
NEW = """    spent, R, R2 = cores, T * (W - 1) + W * (J - 1), T * (W2 - 1) + W2 * (J2 - 1)
    on, nonces, late = online(T, plan, stages, made, spent, nonces, ph, 32 * BETA + lost_low(c["cut"], Q / 2 ** b2, 16 * R2 + 15 * n + 1) + Q / 2 ** b2,
                              max(16 * BETA + y["cut"], Q - 16 * (G1 - BETA - 1) + 8 * R + 7 * T + 6), e.check("binary")[0], 160 * release)\n"""
text = source[source.index("def price("):source.index("def masks(")]
assert OLD in text
text = text.replace(OLD, NEW).replace("reuse=True):", "reuse=True, plan=0):").replace("A, non = 1 / (pw * ph * pz), 1 / pz", "A, non = (MISS if plan else 1) / (pw * ph * pz), 1 / pz")
text = text[:text.index("    rounds = ")] + "    rounds = late + bool(among)\n" + text[text.index("    return up"):]
PL.online, PL.MISS = online, MISS
exec(text, PL.__dict__)
SP = part("seed_plain_costs.py", "show = lambda")
PK = part("seed_packed_costs.py", "def table_row")
SE, DE, Slots = SP["SE"], PK["DE"], SP["PK"]["Slots"]
seeds = lambda f: SE["variant"](SE["Cores"], 2 * f + 1, f, f + 1)
show = lambda x: "%.0f/%.0f, %.2g s, %.1f" % x[:4]
PLANS = ((1, 0), (3, 0), (1, 2), (6, 0), (3, 2))
row = lambda best, e, plans=PLANS, **k: [best(e, s, plan=p, **k) for s, p in plans]
nun = lambda e, s, **k: GC["best"](e, "binary", s, **k)
pla = lambda e, s, **k: PL.best(e, s, 65.6, **k)

print("1. Controls")
e = seeds(8)
m = e.matrices()[0]
check("with whole messages this count is the signer's own", all(abs(u - v) < 1e-6 for s in (1, 3) for a in (None, 17) for u, v in zip(nunatak(e, 20, 18, 11, 9, m, "binary", 1, s, among=a)[:8], reader(e, 20, 18, 11, 9, m, "binary", 1, s, among=a)[:8])))
x = split(9, 6700, 1, 0), split(9, 6700, 1, 1)
check("a first opening among nine takes %.1f bits a place, and a finished one %.1f" % x, 7 < x[0] < 9 and abs(x[1] - 23) < 1e-9)
if FREE:
    sys.exit(1 if bad else 0)


def toy(T, r, lost, spread, runs=20000, seed=1):
    """Nine residues that sum to a uniform value open their top r bits. Gives the share of places in the band, and of failing openings that it misses."""
    rng, low, band, failed, missed = np.random.default_rng(seed), 2 ** (23 - r), 0, 0, 0
    for _ in range(runs):
        terms = rng.integers(0, Q, (T, 512))
        value, guess = terms.sum(0) % Q, ((terms // low).sum(0) * low + T * low // 2) % Q
        near, out = (np.minimum(v, Q - v) < w for v, w in ((guess, lost / 2 + spread * low * sqrt(T / 12)), (value, lost / 2)))
        band, failed, missed = band + near.mean(), failed + out.any(), missed + (out.any() and not (out & near).any())
    return band / runs, missed / failed


x, y = toy(9, 6, 6700, 3), toy(9, 6, 6700, 1)
check("on a toy six top bits put %.3f of the places into the band, where the count takes 0.082, and it misses %.4f of the failing blocks" % x, 0.9 < x[0] / ((6 * sqrt(9 / 12) * 2 ** 17 + 6700) / Q) <= 1 and x[1] < MISS - 1)
check("control: a band of one deviation misses %.2f of them" % y[1], y[1] > 0.2)

print("\n2. Nunatak on cores. One stage | three stages | one stage, schedule 2 | six stages | three stages, schedule 2 | first signature (batches of 4 to 8)")
got = {}
first = lambda e: min(nun(e, 3, first=K)[0] for K in (4, 6, 8))
for f in (2, 3, 4, 6, 8, 10, 12):
    got[f] = row(nun, seeds(f))
    print(f"   {f + 1} of {2 * f + 1}, all seeds |", " | ".join(map(show, got[f])), "| %.0f" % first(seeds(f)), flush=True)
check("three stages return the rows of the engine: 96, 120, 132, 158, 184, 207, 231", [round(got[f][1][0]) for f in (2, 3, 4, 6, 8, 10, 12)] == [96, 120, 132, 158, 184, 207, 231])
for M, f, g in ((25, 12, 7), (25, 12, 5), (25, 12, 3), (25, 12, 2), (17, 8, 3), (9, 4, 2)):
    got[g, f] = row(nun, DE["Dealt"](M, f, f + 1, g))
    print(f"   {f + 1} of {M}, keys of {g} |", " | ".join("%.0f, %.1f" % (x[0], x[3]) for x in got[g, f]), "| %.0f" % first(DE["Dealt"](M, f, f + 1, g)), flush=True)
check("and on dealt values: 299, 344, 477, 742", [round(got[g, 12][1][0]) for g in (7, 5, 3, 2)] == [299, 344, 477, 742])
SPARE = ((7, 2, 3), (10, 3, 4), (13, 4, 5), (25, 8, 9))
for M, f, k in SPARE:
    for among in (None, 2 * f + 1):
        got[M, among] = row(nun, Slots(M, f, f + 1, k), among=among)
        print(f"   {f} corrupt among {M}, {k} slots,", f"{f + 1} in turns among {among} |" if among else f"{f + 1} sign |", " | ".join(map(show, got[M, among])),
              "| %.0f" % first(Slots(M, f, f + 1, k)) if not among else "", flush=True)
check("and with slots: 64 and 46", (round(got[25, None][1][0]), round(got[25, 17][1][0])) == (64, 46))
SECOND = {}      # cores_joined_recount.py counts the rows of Tables 3 and 4 by roles
for f, M, kind, turns, roles, cells in re.findall(r"(\d+) corrupt among (\d+), (all seeds|\d+ slots), (\w+)(?:, (\w+) roles)? \| (.*)", (HERE / "cores_joined_recount.out").read_text()):
    SECOND[int(f) if kind == "all seeds" else (int(M), 2 * int(f) + 1 if turns == "turns" else None), roles] = [[float(v) for v in c.split("/")] for c in cells.split(" | ")]


def beside(roles, columns):
    """The largest gap in kB sent, and in percent of the bytes received."""
    pairs = [(got[k][i], x) for (k, r), cells in SECOND.items() if r == roles for i, x in zip(columns, cells)]
    return max(abs(a[0] - x[0]) for a, x in pairs), max(100 * abs(x[1] / a[1] - 1) for a, x in pairs if len(x) > 1)


x, y = beside("even", (0, 1, 3, 4)), beside("even", (0, 1, 4, 3))
check("the count by roles lies within %.1f kB sent and %.0f%% received" % x, x[0] < 2 and x[1] < 11)
check("control: with two columns exchanged the gap is %.0f kB" % y[0], y[0] > 5)
saved = lambda k: max(a[0] - b[0] for a, b in zip(SECOND[k, "even"], SECOND[k, "best"]))
print("   in that count, with the best roles 3 of 5 sends up to %.1f kB less, larger groups on all seeds %.1f, fixed signers on slots %.1f, and signers in turns %.1f"
      % (saved(2), max(map(saved, (4, 6, 8, 12))), max(saved((M, None)) for M, _, _ in SPARE), max(saved((M, 2 * f + 1)) for M, f, _ in SPARE)))


def owned(engine):
    """The engine on dealt values, where a signer deals its own three bits of a nonce. The rows above let helpers take a share of these dealings."""
    class Owned(engine):
        def nonce(s, b, m):
            y, u = super().nonce(b, m), 3 * (s.f + 1) * s.rnd * (s._fill(m, 1280) if hasattr(s, "_fill") else 1)
            return dict(y, deal=y["deal"] - u, signer=u / (s.f + 1))
    return Owned


rise = lambda pairs: "%s, at most %.1f%% more" % (", ".join("%.0f" % a for a, _ in pairs), max(100 * (a / b - 1) for a, b in pairs))
print("   where signers alone deal their bits of nonces, keys of 7, 5, 3 and 2 send", rise([(nun(owned(DE["Dealt"])(25, 12, 13, g), 3)[0], got[g, 12][1][0]) for g in (7, 5, 3, 2)]) + ";",
      "packed keys of 5, 3 and 2", rise([[nun(x(25, 8, 9, g, 5), 3)[0] for x in (owned(PK["Packed"]), PK["Packed"])] for g in (5, 3, 2)]), flush=True)
print("   schedule 1, three stages, 3 of 5 and nine fixed among 25:", show(nun(seeds(2), 3, plan=1)), "|", show(nun(Slots(25, 8, 9, 9), 3, plan=1)), "; turns among all 25:", show(nun(Slots(25, 8, 9, 9), 3, among=25)))
for g in (5, 3, 2):
    print(f"   8 corrupt among 25, packed, keys of {g} |", " ; ".join(" | ".join(map(show, row(nun, PK["Packed"](25, 8, 9, g, 5), ((3, 0), (3, 2)), among=a))) for a in (None, 17)), flush=True)
x = got[25, 17][4]
print("   nine in turns, schedule 2: %.1f attempts, %.2f cores, %.2f nonces, %.1f kB after the message;" % x[4:8], x[8])
x = nun(Slots(25, 8, 9, 9), 3, first=32)
print("   a first batch of 32 with nine slots, and its first signature: %.0f kB sent, %.0f received, %.0f s; 17 of them %.1f MB, %.0f MB, %.1f hours; seeds at a party %d" % (*x[:3], 17 * x[0] / 1e3, 17 * x[1] / 1e3, 17 * x[2] / 3600, comb(24, 8)))

print("\n3. The hash left alone. One stage | three stages | three stages, schedule 2 | six stages (on all seeds)")
few = ((1, 0), (3, 0), (3, 2))
for f in (2, 4, 6, 8, 12):
    got[f] = row(pla, seeds(f), few + ((6, 0),))
    print(f"   {f + 1} of {2 * f + 1}, all seeds |", " | ".join(map(show, got[f])), flush=True)
check("three stages return the rows of the engine: 139, 207, 277, 333, 434", [round(got[f][1][0]) for f in (2, 4, 6, 8, 12)] == [139, 207, 277, 333, 434])
groups = PL.groups
PL.groups = lambda e, n: groups(CO.Engine(e.M, e.f, e.T) if isinstance(e, DE["Dealt"]) else e, n)      # on dealt wires a public factor costs nothing
old = [pla(CO.Engine(25, 12, 13, g), 3) for g in (7, 5, 3, 2)]
check("the signer's own rows on keys return: 543, 618, 842, 1273", [round(x[0]) for x in old] == [543, 618, 842, 1273])
for g in (7, 5, 3, 2):
    got[g, 12] = row(pla, DE["Dealt"](25, 12, 13, g), few[1:])
    print(f"   13 of 25, keys of {g} |", " | ".join("%.0f, %.1f" % (x[0], x[3]) for x in got[g, 12]), flush=True)
for M, f, k in SPARE:
    for among in (None, 2 * f + 1):
        got[M, among] = row(pla, Slots(M, f, f + 1, k), few, among=among)
        print(f"   {f} corrupt among {M}, {k} slots,", f"{f + 1} in turns among {among} |" if among else f"{f + 1} sign |", " | ".join(map(show, got[M, among])), flush=True)
check("and with slots: 109, 78 and 77", [round(got[x][1][0]) for x in ((25, None), (25, 17), (10, 7))] == [109, 78, 77])
x, y = beside("", (1, 2)), beside("", (2, 1))
check("the count by roles lies within %.1f kB sent and %.0f%% received" % x, x[0] < 2 and x[1] < 11)
check("control: with the two columns exchanged the gap is %.0f kB" % y[0], y[0] > 5)
print("   where signers alone deal their bits of nonces, keys of 7, 5, 3 and 2 send", rise([(pla(owned(DE["Dealt"])(25, 12, 13, g), 3)[0], got[g, 12][0][0]) for g in (7, 5, 3, 2)]), flush=True)

print("\n4. A rival on the same transport: Moulin on lines on all seeds, 8 corrupt among 25, one block a slot; 17 sign, nine sign")
HL = part("helped_lines.py", "def controls")
print("   five slots on packed wires, batches of 1,200:", [round(HL["packed"](35, 99, False, T) / 1e3) for T in (0, 9)])
less = 5.5 * ((3 * 2816 + 508) / 9 + 256) / HL["PROFILE"][35]["p"]      # replies are public, so three openings a coordinate and the unpacking go
print("   nine slots as transport, batches of 2,160:", [round((HL["packed"](35, 99, False, T, kappa=9) - less) / 1e3) for T in (0, 9)])
check("five slots return the printed 101 and 112", [round(HL["packed"](35, 99, False, T) / 1e3) for T in (0, 9)] == [101, 112])

print("\n5. Terms of the bound, in bits, at 2^67 attempts, 2^62 batches and 2^128 calls, 13 signers among 25")
a, n, h, T, M = 2.0 ** 67, 2.0 ** 62, 2.0 ** 128, 13, 25
lg = lambda v: round(log2(v), 1)
for l in (260, 256):
    print(f"   fields of {l} bits: names {lg(3 * h * h * 2.0 ** -512)}, tests {lg(2 * M * n * (2.0 ** -256 + Q ** -11.0))}, calls {lg(h * 14 * (2.0 ** -l + Q ** -11.0))},",
          f"links {lg(n * (Q ** -9.0 + 2.0 ** (66 - l)))}, tags {lg(a * T * (Q ** -11.0 + 2.0 ** -l))}, seeds of masks {lg(T * a * h * 2.0 ** -384)},",
          f"fresh notes {lg(h * 2.0 ** -256)}, points {lg(h * (Q ** -11.0 + 2.0 ** -l))}, blinds among 25 {lg(a * M * Q ** -11.0)}, MACs of step 8 in three rounds among 25 {lg(3 * a * M * (M - 1) * 2.0 ** -256)}")
sys.exit(1 if bad else 0)
