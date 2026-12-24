"""Why the build of robust Frazil sends more than Table 2 of proofs/frazil-robust.md, with its work and pass rates at the computed numbers (section 7, the paragraph on a build).

Run:  python3 names_tables_build.py              (under a minute)

Table 2 takes the best profile and mix of schedules at 3.2 rounds, spreads Commit evenly over the preparers, and folds a check in the blocks that send least, from 2f + 1 preparers.
The specification fixes other choices, and the columns add them in turn to the count of names_tables_costs.py:
- the profile of specs/frazil-robust.md, section 1, with three positions a step and masks ahead, as in the runs;
- panels of Commit that start at rank y for attempt y in each batch (section 5 there), which load the preparers unevenly unless their number divides the batch;
- folds in blocks of eight (specs/seed-engine.md, section 5), sent by all preparers (specs/exact-robust.md, section 3), on elements of 32 and 704 bytes.
The runs are the stored rows on full batches (benchmarks/rows/frazil-robust.jsonl). A cell rests on one to 24 batches, so its costs for a signature carry the luck of its pass rate.
What comes before the message is taken for one attempt of a batch, times the attempts that the count makes for a signature, audited ones included. What comes after it is scaled by bodies.
Section 6 of names_tables_costs.py scales the rows to the attempts of Table 2's profiles, and this file to those of the crate's, so five cells differ by 0.1 to 0.5 kB.
"""
import json
from math import sqrt
from pathlib import Path

import names_tables_costs as C

FIRST = {1: 2, 2: 3, 3: 5, 4: 6, 5: 7, 6: 9, 7: 10, 8: 12}      # T_1 by f; T_2 is 2f + 1, and w has 12 digits (11 at f = 1)
cells, hashed, bad = {}, {}, []
for r in map(json.loads, (Path(__file__).resolve().parents[3] / "benchmarks/rows/frazil-robust.jsonl").read_text().splitlines()):
    s = r["setting"]
    if [s.get(k) for k in ("circuits", "audited", "width", "ahead")] == ["deep", 1, 3, 3]:
        (cells if s["streams"] == "aes" else hashed).setdefault((s["n"], s["f"], s["out"], s["batch"]), {})[r["what"]] = r["value"], r["runs"]


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    bad.extend([] if holds else [name])


def uneven(M, f, size):
    """Bytes of salts and Commits for an attempt at the busiest preparer, over the mean."""
    wide, narrow = 3680, 32 + 192 * (11 if f == 1 else 12)
    load = [sum(wide * ((j - y) % M < FIRST[f]) + narrow * ((j - y) % M < 2 * f + 1) for y in range(size)) for j in range(M)]
    return (max(load) - sum(load) / M) / size


def eights(n):
    """Values that the levels keep on n products of a slot, in blocks of eight."""
    return 0 if n <= 1 else 2 * min(8, n) - 2 + eights(-(-n // 8))


def folds(x, N, M, f):
    """Bytes of the levels of a batch as specified, less those in the count. With over 3f preparers no check folds."""
    if M > 3 * f:
        return 0
    assert not x["apart"]      # one check on bits and on the ring of 22 bits
    slots, kits, values = M - 2 * f, x["kits"] / x["a"], C.SE["values"]
    bits, ring = int(x["size"] * (x["products"] + kits * x["kp"]) / slots), int(x["size"] * (2816 * 6 + kits * 40) / slots)
    least = C.SE["blocks"](bits)
    return 32 * eights(bits) + 704 * eights(ring) - (values(least) + 22 * values(C.SE["blocks"](ring, len(least)))) * C.unit(N, f) * (2 * f + 1) / M


def counted(N, f, out):
    """The count on the crate's profile and schedule, with the kB that panels and folds add to a signature."""
    M, profile = N - out, ("3", None, FIRST[f], 2 * f + 1, 11 if f == 1 else 12)
    x, = (y for y in C.B["rows"](M, f, 2 * f + 1, M - 2 * f, 0, N=N, layer=True) if y["profile"] == profile and "; 3 a step, masks ahead;" in y["at"])
    x = C.robust(x, N, M, f, 1)
    panels, levels = x["a"] * uneven(M, f, x["size"]) / 1e3, x["made"] / x["size"] * folds(x, N, M, f) / 1e3
    return dict(x, table=C.row(N, f, M)["any"], panels=panels, levels=levels, whole=x["any"] + panels + levels)


def scaled(v, made, bodies):
    """kB sent and core-seconds for a signature that makes this many attempts and sends this many bodies."""
    a, b = made * v["bytes-later"][1] / v["bytes-attempt"][1], bodies / v["bodies"][0]
    return (made * v["bytes-attempt"][0] + b * v["bytes-online"][0]) / 1e3, (a * v["cpu-party-offline"][0] + b * v["cpu-party-online"][0]) / 1e3


gap = max(abs(scaled(v, v["bytes-attempt"][1] / v["bytes-later"][1], v["bodies"][0])[0] * 1e3 / v["bytes-later"][0] - 1) for v in cells.values())
check("the rows are read as meant: at its own numbers each of %d cells returns its bytes for a signature" % len(cells), gap < 1e-3)
print("N, f, left out; batch | kB sent: Table 2; on the crate's profile and schedule; what panels add; what folds add; the sum | attempts made and bodies, as run and counted"
      " | the run: signatures; kB sent, as run and at the counted numbers; over the sum | core-seconds, as run and at the counted numbers")
got = []
for k, v in sorted(cells.items()):
    x = counted(*k[:3])
    assert x["size"] == k[3]
    x["run"], work = scaled(v, x["made"], x["bodies"])
    got.append((k, v, x))
    print("  %d, %d, %d; %d | %.1f; %.1f; %.1f; %.1f; %.1f | %.2f, %.2f; %.2f, %.2f | %d; %.1f, %.1f; %+.1f%% | %.3g, %.3g" % (
        *k, x["table"], x["any"], x["panels"], x["levels"], x["whole"], v["bytes-attempt"][1] / v["bytes-later"][1], v["bodies"][0], x["made"], x["bodies"],
        v["bytes-later"][1], v["bytes-later"][0] / 1e3, x["run"], round(100 * (x["run"] / x["whole"] - 1), 1) + 0.0, v["cpu-party"][0] / 1e3, work))
span = lambda g, keep=lambda N, f, out: True: tuple(m(g(x) for k, _, x in got if keep(*k[:3])) for m in (min, max))
print("profile and schedule add %.1f to %.1f%% to Table 2, and panels %.1f to %.1f%%; folds add %.2f to %.2f kB with f left out and %.2f to %.2f with one, from seven holders on" % (
    *span(lambda x: 100 * (x["any"] / x["table"] - 1)), *span(lambda x: 100 * x["panels"] / x["table"]), *span(lambda x: x["levels"], lambda N, f, out: out == f), *span(lambda x: x["levels"], lambda N, f, out: out == 1 < f)))
over = lambda less: span(lambda x: 100 * (x["run"] / (x["whole"] - x.get(less, 0)) - 1))
check("the runs lie %+.1f to %+.1f%% over the sum, within 1%%" % over(None), max(map(abs, over(None))) < 1)
check("controls: with even panels they lie up to %.1f%% over, and with the folds of the count up to %.1f%%" % (over("panels")[1], over("levels")[1]), min(over("panels")[1], over("levels")[1]) > 3)
SET = ((4, 1), (7, 2), (10, 3), (13, 4), (16, 5), (19, 6), (25, 8))
for name, out in (("calm", lambda f: 0), ("one left out", lambda f: 1), ("f left out", lambda f: f)):
    print("the specified form by this count, %s, among 4 to 25:" % name, ", ".join("%.1f" % counted(N, f, out(f))["whole"] for N, f in SET))
print("among 25 with none to eight left out:", ", ".join("%.1f" % counted(25, 8, s)["whole"] for s in range(9)))
for what, model in (("test-rate", lambda x: x["test"]), ("format-rate", lambda x: 1 / (x["a"] * x["test"]))):
    n = sum(v[what][1] for _, v, _ in got)
    p, q = sum(v[what][0] * v[what][1] for _, v, _ in got) / n, sum(model(x) * v[what][1] for _, v, x in got) / n
    e = sqrt(p * (1 - p) / n)
    check("%s over all cells: %.3f of %d, error %.3f, and %.3f by the count, within three errors" % (what, p, n, e, q), abs(p - q) < 3 * e)
print("On streams from Keccak, first 2f + 1 signing: N, f, left out; batch | signatures; kB sent and core-seconds of the busiest party, as run and at the counted numbers | these core-seconds over those on AES")
whole = lambda v, x: scaled({**v, "cpu-party-offline": (v["cpu-party"][0] - v["cpu-party-online"][0],)}, x["made"], x["bodies"])      # a signer's part ahead is its total less the part after
for k, v in sorted(hashed.items()):
    x = counted(*k[:3])
    (sent, work), (_, aes) = whole(v, x), whole(cells[k], x)
    print("  %d, %d, %d; %d | %d; %.1f, %.1f; %.3g, %.3g | %.1f" % (*k, v["bytes-later"][1], v["bytes-later"][0] / 1e3, sent, v["cpu-party"][0] / 1e3, work, work / aes))
raise SystemExit(bool(bad))
