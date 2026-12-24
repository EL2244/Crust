"""Figures in the text of proofs/cores-joined.md beside its tables: the term for AES (section 4), the late count of hints (section 5), own shares, fewer
signer sets, one rival and the runs beside the count (section 6).

Run:  python3 cores_joined_parts.py              (about two minutes)

All prices are counts on the model of cores_joined_costs.py, in three stages and batches of 32 attempts, in kB for a later signature at the busiest party.
The plain form chooses its masks among the pairs of widths that nunatak_plain_costs.out lists for its rows. Runs of Nunatak are read from benchmarks/rows,
and the profiles of the build from specs/nunatak-cores.md. Pingo with helpers is priced by _wider_check.py, which picks widths for five rounds unless said.
"""
import contextlib
import io
import json
import re
import sys
from functools import lru_cache
from itertools import combinations
from math import ceil, comb, inf, log2
from pathlib import Path

import numpy as np

import _wider_check as WC

HERE, bad = Path(__file__).resolve().parent, []
J = {"__file__": str(HERE / "cores_joined_costs.py"), "__name__": "part"}
with contextlib.redirect_stdout(io.StringIO()):
    exec((HERE / "cores_joined_costs.py").read_text().split('print("1. Controls")')[0], J)
CO, PL, GC, SP, DE, SE, nun, pla = (J[x] for x in "CO PL GC SP DE SE nun pla".split())


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


NEED = {}      # values of the low mask -> least values of the high mask among the stored rows
for line in (HERE / "nunatak_plain_costs.out").read_text().split("\n2. ")[1].split("\n3. ")[0].splitlines()[1:]:
    W, I, W2, I2 = map(int, re.findall(r"\d+", line)[-4:])
    NEED[W2 * I2] = min(W * I, NEED.get(W2 * I2, inf))
PL.gap = lambda values, values2: inf if values >= NEED.get(values2, inf) else 0
groups = PL.groups
PL.groups = lambda e, n: groups(CO.Engine(e.M, e.f, e.T) if isinstance(e, DE["Dealt"]) else e, n)      # as in cores_joined_costs.py

SEEN = {}      # what the last price read: the chance that the hints pass, a signer's own bytes, and the mean load before the message
RUN = []      # if set: cores, attempts and nonces of a run, which take the place of the counted ones
online = J["online"]


def noted(T, plan, stages, tops, spent, nonces, ph, low, *rest):
    SEEN.update(T=T, hints=ph, lost=low)
    spent, tops, nonces = RUN or (spent, tops, nonces)
    return online(T, plan, stages, tops, spent, nonces, ph, low, *rest)


def watched(cls):
    class Watched(cls):
        def total(s, items, online=0.0, batch=None, per=1.0):
            if RUN:
                items, per = [(l, c, n) for (l, _, n), c in zip(items, RUN)], RUN[1] / 32
            part = lambda key: sum(l[key] * c * n for l, c, n in items) / 8
            SEEN.update(own=part("signer") + online, after=online, per=per,
                        mean=part("every") + part("masks") * s.mask + (batch["sent"] * per if batch else 0) + (s.win * s.show * part("show") + part("deal") + s.T * part("signer")) / s.M)
            return super().total(items, online, batch, per)
    return Watched


class Note(tuple):
    """What a price read and its arguments. It rides at the end of the price and takes no part in the choice of the cheapest."""
    __lt__ = lambda s, other: False
    __eq__ = lambda s, other: True


keep = lambda price: lambda *a, **k: price(*a, **k) + (Note((dict(SEEN), a[1:])),)
J["online"] = PL.online = noted
nunatak, plain = J["nunatak"], PL.price
best = lambda pick, e, **k: pick(e, 3, **k)
GC["price"], PL.price = keep(nunatak), keep(plain)
Slots, Dealt, Cores = watched(J["Slots"]), watched(DE["Dealt"]), watched(SE["Cores"])
seeds = lambda f: SE["variant"](Cores, 2 * f + 1, f, f + 1)

print("1. The rows of Tables 3 to 5 in three stages, with whole messages and with top bits first")
ROWS = [(f"{f + 1} of {2 * f + 1}", lambda f=f: seeds(f), None) for f in (2, 4, 6, 8, 12)]
ROWS += [(f"{f} corrupt among {M}, " + ("turns" if among else "fixed"), lambda M=M, f=f, k=k: Slots(M, f, f + 1, k), among) for M, f, k in ((7, 2, 3), (10, 3, 4), (13, 4, 5), (25, 8, 9)) for among in (None, 2 * f + 1)]
got = {(who, name, plan): best(pick, e(), among=among, plan=plan) for who, pick in (("Nunatak", nun), ("plain", pla)) for name, e, among in ROWS for plan in (0, 2)}
pair = {"Nunatak": best(nun, Dealt(25, 12, 13, 2)), "plain": best(pla, Dealt(25, 12, 13, 2))}
column = lambda who, plan: [round(got[who, name, plan][0]) for name, _, _ in ROWS]
check("pairs of mask widths from the stored rows: " + ", ".join(f"{v} and {u}" for u, v in sorted(NEED.items())), len(NEED) == 3)
check("Nunatak returns its printed rows", column("Nunatak", 0) == [96, 132, 158, 184, 231, 62, 45, 62, 47, 63, 47, 64, 46] and column("Nunatak", 2) == [86, 122, 148, 175, 222, 52, 41, 52, 43, 53, 42, 54, 40])
check("the plain form, which the tables leave out, returns the values pinned here", column("plain", 0) == [139, 207, 277, 333, 434, 97, 68, 109, 77, 110, 77, 109, 78] and column("plain", 2) == [128, 194, 264, 322, 422, 86, 62, 97, 70, 99, 71, 99, 72])
check("and on pair keys 742 and 1,248", [round(x[0]) for x in pair.values()] == [742, 1248])
short = dict(NEED)
NEED = {u: v for u, v in short.items() if u != 36}
check("control: without the pair with 36 values the plain row at 13 of 25 does not return", round(best(pla, seeds(12))[0]) != 434)
NEED = short

print("\n2. The term for AES in one batch of new items among 25 with 12 corrupt, log2: on all seeds | on pair keys | difference")
print("   On seeds: Nunatak and local tests as stored by seed_engine_costs.py, in tenths rounded up; the plain form with all work read as stream, as in seed_plain_costs.py")
source = (HERE / "seed_dealt_costs.py").read_text()
exec(next(x for x in source.splitlines() if x.startswith("aes = lambda")))      # the count of that script: aes(size of a group, bits from one dealer)
dealer = lambda kb: kb * 8000 / 11 * 25 / 13      # as there: all bytes are read as listed values, eleven to a dealt one, and 13 dealers carry the load of 25
stored = re.search(r"Nunatak, batches of 32 and 128: \((\S+),.*ring \((\S+),.*binary \((\S+),", (HERE / "seed_engine_costs.out").read_text())
row = DE["table_row"](DE["make"](25, 12, 25, 2))
args = got["plain", "13 of 25", 0][-1][1]
fresh = SP["price"](seeds(12), *args, reuse=False, ahead=0)
on_seeds = {"Nunatak": float(stored[1]), "plain": log2(2 * (fresh[2] * 32 / fresh[4] * CO.AES / comb(24, 12) / 128) ** 2) - 129, "local tests": max(float(stored[2]), float(stored[3]))}
check("the term of the plain form on seeds is the one of seed_plain_costs.py, under 2^%d" % ceil(on_seeds["plain"]), "2^%d for a batch of new items" % ceil(on_seeds["plain"]) in (HERE / "seed_plain_costs.out").read_text())
table = {"Nunatak": 32 * (row[0] + row[2] + row[3]) + row[4], "local tests": 128 * (row[0] + row[2]) + row[4]}
for who in ("Nunatak", "local tests"):
    t = aes(2, dealer(table[who]))
    print(f"   {who}, {32 if who == 'Nunatak' else 128} attempts, on the loads on cores: {on_seeds[who]:.1f} | {t:.1f} | {t - on_seeds[who]:.1f}")
term = {}
for who, price, new in (("Nunatak", nunatak, dict(first=32)), ("plain", plain, dict(reuse=False, ahead=0))):
    price(Dealt(25, 12, 13, 2), *pair[who][-1][1], **new)
    kb = SEEN["mean"] / SEEN["per"] / 1e3
    term[who] = aes(2, dealer(kb))
    print(f"   {who}, 32 attempts, on the loads of its row on pair keys ({kb:,.0f} kB in the mean): {on_seeds[who]:.1f} | {term[who]:.1f} | {term[who] - on_seeds[who]:.1f}; keys of 3, 5 and 7:", ", ".join(f"{aes(g, dealer(kb)):.1f}" for g in (3, 5, 7)))
check("the two counts for Nunatak on pair keys agree within 0.3 bit", abs(term["Nunatak"] - aes(2, dealer(table["Nunatak"]))) < 0.3)

print("\n3. Top bits first: nonces added in % by the late count of hints")
G2, DRAWS, rng = 261888, 4000, np.random.default_rng(1)
ct0 = np.zeros((DRAWS, 6, 256))
for row_ in ct0:      # a fresh t0 and a fresh challenge for each draw
    t0 = rng.integers(-4095, 4097, (6, 256))
    for place, sign in zip(rng.choice(256, 49, replace=False), rng.choice([-1, 1], 49)):
        row_ += sign * np.concatenate((-t0[:, 256 - place:], t0[:, :256 - place]), axis=1)
ct0 = np.abs(ct0.reshape(DRAWS, -1))


@lru_cache(None)
def refused(edge, most=55):
    """The chance of more than this many hints for each draw of c t0, exactly, if low parts are uniform and keep this far from their ends. Gives the mean and its standard error."""
    law = np.zeros((DRAWS, most + 1))
    law[:, 0] = 1
    for p in (np.maximum(ct0 - edge, 0) / (2 * (G2 - edge))).T:
        law[:, 1:] = law[:, 1:] * (1 - p[:, None]) + law[:, :-1] * p[:, None]
        law[:, 0] *= 1 - p
    out = 1 - law.sum(1)
    return out.mean(), out.std() / DRAWS ** 0.5


def edge(who, x):
    """How far the low part that the test reads keeps from its ends, as each signer's script has it."""
    seen, args = x[-1]
    if who == "Nunatak":
        return seen["lost"] / 32
    T, b2, W2, I2 = seen["T"], args[2], args[7], args[8]
    return (seen["lost"] - CO.Q / 2 ** b2) / 32 - (T * (W2 - 1) + W2 * (I2 - 1)) / 2


def late(x, e, among):
    """The price with whole messages, if only the test of the specification stands before the nonce."""
    seen = x[-1][0]
    more = (1 - refused(round(seen["lost"] / 32))[0]) / seen["hints"]
    J["online"] = lambda T, plan, stages, tops, spent, nonces, *rest: noted(T, plan, stages, tops, spent, more * nonces, *rest)
    out = nunatak(e, *x[-1][1], among=among)[0]
    J["online"] = noted
    return out


for who in ("Nunatak", "plain"):
    ph, ends = ([f(got[who, name, 2]) for name, _, _ in ROWS] for f in (lambda x: x[-1][0]["hints"], lambda x: edge(who, x)))
    test = [refused(round(x)) for x in (max(ends), min(ends))]
    print(f"   {who}: the test of specs/nunatak-cores.md on {DRAWS:,} draws of c t0, with ends of {max(ends):.0f} and {min(ends):.0f}:", " and ".join(f"{100 * m / (1 - m):.3f} (standard error {100 * s:.3f})" for m, s in test),
          f"| charged by the count: {100 * (1 / max(ph) - 1):.2f} to {100 * (1 / min(ph) - 1):.2f}, and {100 * (J['MISS'] - 1):.1f} more for misses of the band")
print("   For Nunatak the tables put each failing count at this test, also those that only the error of the cells takes over 55, which fail at the release.")
gap = lambda e, s, among=None: (lambda x: late(x, e(), among) - x[0])(nun(e(), s, among=among))
print("   So its rows with whole messages spend too few nonces. With these added, kB sent rise by at most %.2f on all seeds, %.2f on slots (one, three and six stages) and %.2f on keys (three stages)" % (
    *(max(gap(e, s, a) for name, e, a in ROWS if ("among" in name) == slots for s in (1, 3, 6)) for slots in (False, True)), max(gap(lambda: Dealt(25, 12, 13, g), 3) for g in (7, 5, 3, 2))))
check("control: at a bound of 45 hints the test refuses %.0f%% of the draws" % (100 * refused(210, 45)[0]), refused(210, 45)[0] > 0.1)

print("\n4. Sent; attempts with the one that starts ahead; saving by top bits first in %; on slots, the share of a signer's own terms and openings (with the inputs of its masks; the openings alone)")
shares = {}
for who in ("Nunatak", "plain"):
    for name, _, among in ROWS:
        x, y = got[who, name, 0], got[who, name, 2]
        seen, line = x[-1][0], f"   {who}, {name}: {x[0]:.2f}; {x[4] + 1:.2f}; {100 * (1 - y[0] / x[0]):.1f}"
        if "among" in name:
            terms = seen["own"] if who == "Nunatak" else seen["after"] + 23 * 192 * (x[4] + 1) * seen["T"] / (among or seen["T"])
            shares.setdefault((who, bool(among)), []).append(terms / 1e3 / x[0])
            line += f"; {terms / 1e3 / x[0]:.2f} ({seen['own'] / 1e3 / x[0]:.2f}; {seen['after'] / 1e3 / x[0]:.2f})"
        print(line)
print("   own terms and openings:", "; ".join(f"{who}, {'turns' if turns else 'fixed'} {min(v):.2f} to {max(v):.2f}" for (who, turns), v in shares.items()))

print("\n5. Runs beside the count. Signatures; attempts used, of the table's row, and of the count on the profile that is built (gap in standard errors)")
print("   | kB sent/received, core-seconds: run; scaled by attempts to the built profile; scaled by cores, attempts and nonces; table; count on the built profile | rounds: run, table, built profile")
cells = [[c.strip() for c in x.split("|")[1:-1]] for x in (HERE / "../../../specs/nunatak-cores.md").read_text().splitlines() if re.match(r"\| \d+ \|", x)]
numbers = lambda c: [int(v) for v in c.split(", ")]
dealers = {int(c[0]): int(c[1]) for c in cells if len(c) == 4}
BUILT = {(int(c[0]), False): (int(c[1]), dealers.get(int(c[0])), *map(numbers, c[2:5]), numbers(c[5])[0]) for c in cells if len(c) == 6}      # Table 1 there, and the table of section 8
BUILT.update({(int(c[0]), True): (c[7].count("("), int(c[5]), *map(numbers, c[1:4]), int(c[4])) for c in cells if len(c) == 8})


def built(who, e, slots, among):
    k, D, exact, masks, coarse, r = BUILT[e.f, slots]
    k, D = (1, None) if among and e.f <= 4 else (k, D)      # with approvers these profiles take the one line (section 8 there)
    ms = [m for m in e.matrices() if m["k"] == k and D in (None, m["dealers"]) and m["weight"] == e.f + 1]
    if who == "Nunatak":
        return min(nunatak(e, *coarse[:2], r, coarse[2] + 4, m, "binary", i, 3, among=among)[:5] for m in ms for i in range(len(e.digits(coarse[2] + 4))))
    return min(plain(e, *exact, d, m, *masks, 3, among=among)[:5] for m in ms for d in PL.groups(e, exact[2]))


error = lambda made, n: ((made - 1) * (made - 2) / n) ** 0.5      # one attempt ahead, and a geometric number until one passes
ratio, same = {}, []
for who in ("Nunatak",):
    rows = [json.loads(x) for x in (HERE / "../../../benchmarks/rows/nunatak-cores.jsonl").read_text().splitlines()]
    for name, e, among in ROWS:
        e, x, slots = e(), got[who, name, 0], "among" in name
        want = dict(t=e.T, n=e.M, f=e.f, stages=3, batch=32, streams="aes", keygen="run", ahead="yes", **(dict(slots=round(1 / e.show)) if slots else {}), **(dict(approve=among) if among else {}))
        run = {r["what"]: r for r in rows if r["setting"] == want}
        if not run:
            continue
        y, used, n = built(who, e, slots, among), run["attempts-used"]["value"], run["attempts-used"]["runs"]
        raw = [run[k]["value"] / 1e3 for k in ("bytes-later", "in-bytes-later", "cpu-party")]
        RUN[:] = run["cores-used"]["value"], used, run["nonces-used"]["value"]
        at_run = built(who, e, slots, among)
        RUN.clear()
        one, three = [v * (y[4] + 1) / used for v in raw], [v * a / b for v, a, b in zip(raw, y, at_run)]
        ratio[who, name] = dict(raw=[a / b for a, b in zip(raw, x)], one=[a / b for a, b in zip(one, x)], three=[a / b for a, b in zip(three, x)], built=[a / b for a, b in zip(three, y)])
        same += [abs(x[4] - y[4])] * (not slots)
        print(f"   {who}, {name}: {n}; {used:.2f}, {x[4] + 1:.2f}, {y[4] + 1:.2f} ({(used - y[4] - 1) / error(y[4] + 1, n):+.1f}) |", "; ".join("%.1f/%.0f, %.3g" % tuple(v[:3]) for v in (raw, one, three, x, y)),
              "| %.1f, %.1f, %.1f" % (run["rounds-online"]["value"], x[3], y[3]))
check("on all seeds the built profiles use the attempts of Table 3, within %.2f" % max(same), max(same) < 0.1)
span = lambda how, i, test: "%.3f to %.3f" % tuple(f(r[how][i] for key, r in ratio.items() if test(*key)) for f in (min, max))
three_of = lambda how, test: "sent %s, received %s, core-seconds %s" % tuple(span(how, i, test) for i in range(3))
for name, test in (("Table 3", lambda w, n: "among" not in n), ("Table 4", lambda w, n: "among" in n)):
    print(f"   runs over {name}: not scaled, {three_of('raw', test)}; by attempts, {three_of('one', test)}; by all three, {three_of('three', test)}")
print("   Table 4, sent and scaled by all three, over the table, and over the count on the built profile:", "; ".join(
    f"{who}, {kind}{size} {span('three', 0, t)}, {span('built', 0, t)}" for who in ("Nunatak",) for kind in ("fixed", "turns") for size in (" up to 13", " among 25")
    for t in [lambda w, n: w == who and n.endswith(kind) and ("among 25" in n) == ("25" in size)]))
print("   masks W, I, W', I' of the plain form among 25: the count picks", " and ".join(str(got["plain", name, 0][8][5:]) for name, _, _ in ROWS[-2:]), "and the build has", tuple(BUILT[8, True][3]))
W2, I2 = BUILT[8, True][3][2:]
most = (1 - (32 * 196 + 16 * (9 * (W2 - 1) + W2 * (I2 - 1)) + 15 * 9 + 2) / CO.Q) ** 1536 * (1 - 16 * 196 / CO.Q) ** 1280      # the tests on r+ and r- and the margin of the nonce alone
print(f"   by the tests in specs/nunatak-cores.md nine signers on these masks pass with chance {most:.3f} at most, so they use {1 + 1 / most:.2f} attempts or more in the mean")

print("\n6. Fewer signer sets among 25 with 8 corrupt, on nine slots")
seats = list(combinations(range(5), 3)) + [tuple((i + d) % 5 for d in range(3)) for i in range(5)]      # for each of 15 parties, the three of five sets in which it signs
check("five sets of nine among 15 parties, each party in three", len(seats) == 15 and all(sum(s in x for x in seats) == 9 for s in range(5)))
print("   share of the busiest signer for 2 to 17 sets of nine among 17:", ", ".join(f"{n}: {ceil(9 * n / 17) / n:.2f}" for n in (2, 3, 5, 7, 9, 17)))
print("   sent/received at shares of 1, 3/5 and 9/17:", ", ".join("%.2f/%.0f" % best(nun, Slots(25, 8, 9, 9), among=a)[:2] for a in (None, 15, 17)))

ROUNDS = (5, 8, 10, 15, 16)
print("\n7. Pingo with helpers on stock pieces, 17 check beside 8 cheaters: sent | received at", ", ".join(map(str, ROUNDS)), "rounds | sent at 8 and 15 rounds, at widths picked for these")


def pingo(load, checks, rounds=5):
    """The schedules for nine teams, at the widths that send least in this many rounds. The busiest party draws nonces and checks in these shares of the pools."""
    at = WC.at_rounds
    WC.at_rounds = lambda points, _: at(points, rounds)
    points = WC.fit_row(WC.Design(17, 8, 9, load, checks, kappas=1, wide_at=9), 9, 1.0, WC.STOCK)["points"]
    WC.at_rounds = at
    return points


for name, shares in (("nine pairs, in the mean over pools", (1 / 2, 17 / 18)), ("nine teams among 25, in the mean over pools, each with its own 17", (1 / 2, 3 / 4)), ("one fixed set of 17, where some team has one member", (1, 1))):
    pts = pingo(*shares)
    print(f"   {name}:", ", ".join(f"{WC.at_rounds(pts, r):.1f}" for r in ROUNDS), "|", ", ".join(f"{WC.other(pts, r, 3):.0f}" for r in ROUNDS), "|", ", ".join(f"{WC.at_rounds(pingo(*shares, r), r):.1f}" for r in (8, 15)))
    if "pairs" in name:
        check("nine pairs return the row of wider_check_costs.py", "%.1f; %.1f; %.1f |" % tuple(WC.at_rounds(pts, r) for r in (5, 6, 8)) in (HERE / "wider_check_costs.out").read_text())
sys.exit(1 if bad else 0)
