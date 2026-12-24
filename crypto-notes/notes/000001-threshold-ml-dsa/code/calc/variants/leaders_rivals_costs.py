"""Rivals and first batches of Nunatak with leaders (proofs/leaders-joined.md).

Run:  python3 leaders_rivals_costs.py              (about eight minutes on four cores)

Prices are kB sent by the busiest party for a later signature, in batches of 32 attempts, with rounds after the message. The counts and
searches are those of seed_leaders_costs.py for leaders, with lasting tag keys unless said, and of cores_joined_costs.py for cores with
the hash left alone, on its matrices and on the codes of _circulant.py. Widths of masks come from _plain_widths.py. Schedule 0 sends
whole messages, 1 sends the top bits of blocks first, and 2 those of the nonce too. Leaders take schedule 0 alone. Both signers may open
the top of one attempt ahead, and neither runs several attempts at once. Rounds before the message follow the rule of part 4 of
seed_engine_costs.py, and with no fold the tags take a round before Verdict. All are counts by formulas, as exact as those of these scripts.
"""
import contextlib
import io
import re
import sys
from itertools import product
from multiprocessing import get_context
from pathlib import Path

import _circulant as CI
import _plain_cores as PL
import _plain_widths  # noqa: F401, it sets the widths that the searches admit

HERE, bad = Path(__file__).resolve().parent, []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def part(name, mark, edits=()):
    text = (HERE / name).read_text().split(mark)[0]
    for old, new in edits:
        assert text.count(old) == 1, old
        text = text.replace(old, new)
    space = {"__file__": str(HERE / name), "__name__": name}
    with contextlib.redirect_stdout(io.StringIO()):
        exec(text, space)
    return space


J = part("cores_joined_costs.py", 'print("1. Controls")')
CI.patch(J)
# With ahead, leaders prepare one more attempt for a signature and open its top beside the attempt before. With roles, their price counts a batch
# alone, at a given split of the duties. A row also gives its split, the mean over the parties and the levels of the check.
L = part("seed_leaders_costs.py", 'print("1. Controls', (
    ("fresh=False):", "fresh=False, roles=None, ahead=0):"),
    ("    per, word, part = A / size,", "    ran, A = A, A + ahead\n    per, word, part = A / size,"),
    ("on = A * (768 + 32 * f + 4416 * part)", "on = A * (768 + 32 * f) + ran * 4416 * part"),
    ("A * (1 + stages * part) + non + 1 + bool(among)", "(2 if ahead else ran + 1) + ran * stages * part + non + bool(among)"),
    ("for x in range(41):", "for x in [roles[0]] if roles else range(41):"),
    ("sign, helps = on * T / S", "sign, helps = (not roles) * on * T / S"),
    ("        up = every +", "        y = floor + roles[1] * (cap - floor) if roles else y\n        up = every +"),
    ("\n        best = min(", " + ((x, (y - floor) / (cap - floor)), (every + each * per + (S * sign + H * helps + pool) / M) / 1e3, fx['levels'])\n        best = min(")))
PK, add = J["SP"]["PK"], L["SE"]["add"]
PK["FAM"][4, 1, 2] = PK["family"](4, 1, 2)
engine = lambda M, f, k: J["Slots"](M, f, f + 1, k) if k > 1 else J["seeds"](f)
name = lambda M, f, k: f"{f + 1} of {M}" + f", {k} slots" * (k > 1)


def cores(M, f, k, stages=3, plan=0, ahead=1, among=None, code=None):
    """kB and rounds. With no attempt ahead each attempt opens its top in a round of its own, so A + 1 rounds stand for 2."""
    work = lambda: J["pla"](engine(M, f, k), stages, plan=plan, ahead=ahead, among=among)
    x = CI.under(CI.MATRIX[code], work, stages=stages) if code else work()
    return float(x[0]), float(x[3] + (not ahead) * (x[4] - 1))


def leaders(M, f, k, stages=1, ahead=0, among=None):
    x = L["best"](M, f, lasting=True, slots=k, stages=stages, among=among, ahead=ahead)
    return float(x[0]), float(x[2])


SEEDS, SPARE = [(2 * f + 1, f, 1) for f in (2, 3, 4, 6, 8)], [(7, 2, 3), (10, 3, 4), (13, 4, 5), (25, 8, 9)]
SMALL, STAGES = SEEDS[:3] + [(4, 1, 2)] + SPARE[:3], (1, 2, 3, 6)
turns = lambda s: 2 * s[1] + 1
FULL = [(s, None) for s in SMALL] + [(s, turns(s)) for s in SPARE[:3]]      # settings in which all schedules are priced
jobs = {(cores, *s, n, p, a, among, c) for s, among in FULL for n, p, a in product(STAGES, (0, 1, 2), (1, 0)) for c in [None] + [m["name"] for m in CI.usable(engine(*s))]}
jobs |= {(cores, *s, 3, 0, a, among, None) for s, among in [(s, None) for s in SEEDS + SPARE] + [(s, turns(s)) for s in SPARE] for a in (1, 0)}
jobs |= {(leaders, *s, n, a, among) for s, among in FULL for n in STAGES for a in (1, 0)} | {(leaders, *s, n, 0, among) for s in SPARE for n in (1, 3) for among in (None, turns(s))}
jobs = sorted(jobs, key=lambda j: (j[0].__name__, repr(j[1:])))


def run(i):
    return jobs[i][0](*jobs[i][1:])


with get_context("fork").Pool(4) as pool:
    got = dict(zip(jobs, pool.map(run, range(len(jobs)), 1)))

print("1. Controls: on these widths the rows of the other scripts return")
stored = lambda script, n: (HERE / (script + ".out")).read_text().split("\n%d. " % n)[1].split("\n%d. " % (n + 1))[0].splitlines()[1:]
pairs = lambda line: [(int(a), float(b)) for a, b in re.findall(r"(\d+)/\d+, (?:\S+ s, )?([\d.]+)", line)]
rounded = lambda x, places=0: (round(x[0]), round(x[1], places))
core = lambda s, stages=3, plan=0, ahead=1, among=None, code=None: got[(cores, *s, stages, plan, ahead, among, code)]
lead = lambda s, stages=1, ahead=0, among=None: got[(leaders, *s, stages, ahead, among)]
check("cores in three stages, nine rows of seed_leaders_costs.out", [pairs(r)[0] for r in stored("seed_leaders_costs", 4)] == [rounded(core(s)) for s in SEEDS + SPARE])
rows = {r.split("|")[0].strip(): pairs(r) for r in stored("seed_leaders_costs", 2) + stored("seed_leaders_costs", 3)}
check("leaders whole and in three stages, seven rows there", all(rows[name(*s)][1:] == [rounded(lead(s, n)) for n in (1, 3)] for s in SMALL))
rows = {r.split("|")[0].strip(): pairs(r) for r in stored("cores_joined_costs", 3) if "/" in r}
label = lambda M, f, k, among=None: f"{f + 1} of {M}, all seeds" if k == 1 else f"{f} corrupt among {M}, {k} slots, {f + 1} " + (f"in turns among {among}" if among else "sign")
both = [(s, among) for s, among in FULL if label(*s, among) in rows]
check("cores in one stage and with top bits first, %d rows of cores_joined_costs.out" % len(both),
      len(both) == 8 and all([rows[label(*s, among)][i] for i in (0, 2)] == [rounded(core(s, n, p, 1, among), 1) for n, p in ((1, 0), (3, 2))] for s, among in both))
rows = re.findall(r"turns among 2f \+ 1 (\d+); \d+; (\d+)", (HERE / "exact_slots_rivals.out").read_text())
check("cores in turns with no attempt ahead, four rows of exact_slots_rivals.out", [(int(a), int(b)) for a, b in rows] == [rounded(core(s, 3, 0, 0, turns(s))) for s in SPARE])
row = next(r for r in stored("cores_circulant_reuse", 2) if "P 5 of 9" in r)
check("cores on a code at 5 of 9, the row of cores_circulant_reuse.out", [int(x) for x in re.findall(r"-> (\d+)/", row)] == [round(core((9, 4, 1), n, code=row.split("|")[1].strip())[0]) for n in (1, 3)])
keep, PL.gap = PL.gap, lambda *a: float("inf")
narrow, PL.gap = cores(9, 4, 1)[0], keep
check("control: masks of any width miss the row at 5 of 9, with %.0f kB" % narrow, narrow < 0.9 * core((9, 4, 1))[0])

print("\n2. Cores in three stages, one attempt ahead -> none: kB, rounds")
for title, turning, settings in (("f + 1 fixed signers", False, SEEDS + SPARE), ("in turns among 2f + 1", True, SPARE)):
    moves = []
    for s in settings:
        x, y = (core(s, 3, 0, a, turns(s) if turning else None) for a in (1, 0))
        moves.append((x[0] - y[0], y[1] - x[1]))
        print(f"   {name(*s)}" + f", in turns among {turns(s)}" * turning, "| %.1f, %.1f -> %.1f, %.1f" % (*x, *y))
    print(f"   {title}: %.1f to %.1f kB less, in %.1f to %.1f more rounds" % tuple(g(m[i] for m in moves) for i in (0, 1) for g in (min, max)))

print("\n3. Leaders on slots, fixed signers -> in turns among 2f + 1: kB whole; in three stages")
saved = []
for s in SPARE:
    x = [lead(s, n, 0, among)[0] for n in (1, 3) for among in (None, turns(s))]
    saved += [x[0] - x[1], x[2] - x[3]]
    print(f"   {name(*s)} | %.1f -> %.1f; %.1f -> %.1f" % tuple(x))
print("   turns save %.1f to %.1f kB" % (min(saved), max(saved)))


def front(found):
    """The forms (rounds, kB, digits) that send over half a kB less than all shorter ones. Of two within a quarter of a round the cheaper stays."""
    out = []
    for x in sorted(found):
        if not out or x[1] < out[-1][1] - 0.5:
            out[len(out) - bool(out and x[0] < out[-1][0] + 0.25):] = [x]
    return out


print("\n4. Leaders against cores over all schedules: kB in rounds, for each form that sends less than all shorter ones. Digits give stages, schedule and")
print("   attempts ahead. The signed number is the excess of cores over leaders in as many rounds, within half a round.")
for s, among in FULL:
    best = front((x[1], x[0], "%d0%d" % k[4:6]) for k, x in got.items() if k[0] is leaders and k[1:4] == s and k[6] == among)
    print(f"   {name(*s)}" + f", in turns among {among}" * bool(among), "| leaders |", ", ".join("%.1f in %.1f (%s)" % (x, r, d) for r, x, d in best))
    for title, codes in (("matrices", False), ("codes too", True)):
        found = front((x[1], x[0], "%d%d%d" % k[4:7]) for k, x in got.items() if k[0] is cores and k[1:4] == s and k[7] == among and (codes or not k[8]))
        over = lambda r, x: next((" %+.1f" % (x - y) for n, y, _ in best[::-1] if n <= r + 0.5), "")
        print(f"      cores, {title} |", ", ".join("%.1f in %.1f (%s)%s" % (x, r, d, over(r, x)) for r, x, d in found))


def program(f, b, bp, new=True):
    """The last round of the program. Inputs of leaders come in round 1, summand 0 of an attempt reads the reply that gives g, and the link ends in round 5."""
    g = max(add([[1] * (b + 3)] * f + [[0] * (b + 3)])) + 1 if new else 0
    return max(*add([[1] * (bp + 4)] * f + [[g] * (bp + 4)]), 5)


def batch(M, f, k, stages=1, lasting=True):
    """A batch of new nonces at the widths, digits and split of duties of the row for a later signature: digits, program, levels, rounds, kB in the mean and at the busiest."""
    x = L["best"](M, f, lasting=lasting, slots=k, stages=stages)
    y = L["price"](M, f, *x[5], lasting=lasting, slots=k, fresh=True, roles=x[8])
    r = program(f, *x[5][2:])
    return (*x[5][2:], r, y[10], r + max(y[10], 0) + 4, y[9] * L["K"] / y[3], y[0] * L["K"] / y[3], x[8])


print("\n5. A first batch, 32 attempts on 32 new nonces, at the widths, digits and split of duties of a row for later signatures")
print("   b, b'; salt and Join + program + levels + Open (or tags) and Verdict; kB in the mean over the preparers, at the busiest: whole messages | three stages | whole, with tag keys for the batch")
first, cell = {}, lambda x: "%d, %d; 2 + %d + %d + 2 = %d; %.0f, %.0f" % (*x[:3], max(x[3], 0), *x[4:7])
SPARE4 = [(4, 1, 2)] + SPARE
for title, settings in (("f + 1 of 2f + 1", [(3, 1, 1)] + SEEDS), ("spare parties, panels and no fold", [(M, f, 1) for M, f, _ in SPARE4]), ("spare parties, slots and no fold", SPARE4)):
    for s in settings:
        first[s] = [batch(*s), batch(*s, 3), batch(*s, 1, False)]
        print(f"   {name(*s)} |", " | ".join(map(cell, first[s])), flush=True)
    print(f"   {title}, lasting keys: %d to %d rounds, %.0f to %.0f kB in the mean, %.0f to %.0f at the busiest" % tuple(g(x[i] for s in settings for x in first[s][:2]) for i in (4, 5, 6) for g in (min, max)))
print("   with no new nonce the program takes %d to %d rounds" % tuple(g(program(s[1], *x[:2], False) for s, v in first.items() for x in v) for g in (min, max)))
check("with one leader the program is two ripples and the opening of g, b + b' + 7 rounds", all(program(1, b, bp) == b + bp + 7 for b in range(16, 22) for bp in range(13, 18)))
# By hand at 3 of 5, with W = 288, W' = 18, b = 18 and b' = 15. A leader enters 25 bits for a place of a nonce, and 54 and 4 for places of an attempt.
# The adders take 38 and 34 Shows, each party sends 64 bytes for the tags of each signer, and three parties send the three digits of g.
hand = lambda leads, opens: 32 * (leads * (160 * 25 + 192 * 54 + 160 * 4) + 160 * 38 + 192 * 34 + 3 * 64 + opens * 480) / 1e3
*digits, _, _, _, mean, most, (steps, opens) = first[5, 2, 1][0]
check("by hand the places at 3 of 5 take %.0f kB in the mean, and %.0f at a helper that leads %.3f of the nonces; link and check add %.0f and %.0f" % (hand(2 / 5, 3 / 5), hand(steps / 40, opens), steps / 40, mean - hand(2 / 5, 3 / 5), most - hand(steps / 40, opens)),
      digits == [18, 15] and 15 < mean - hand(2 / 5, 3 / 5) < 22 and 15 < most - hand(steps / 40, opens) < 22)
even = L["price"](5, 2, 288, 18, 18, 15, lasting=True, fresh=True, roles=(16, 3 / 5))
even = even[0] * L["K"] / even[3]
check("control: with duties split evenly the busiest sends %.0f kB, the mean, and misses the count for the helper" % even, abs(even - mean) < 3 and even < hand(steps / 40, opens))
sys.exit(1 if bad else 0)
