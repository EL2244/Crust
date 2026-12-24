"""Prices of Serac on ML-DSA-44 and ML-DSA-87 beside ML-DSA-65 (proofs/other-sets-serac.md).

Run:  python3 sets_serac_costs.py              (about six minutes)
      python3 sets_serac_costs.py --controls   doubles the gates and streams of a nonce; the checks of section 1 must then fail

An entry gives kB sent by the busiest party; kB received by a signer, for a later signature, at a mean number of rounds after the message.
Batches hold 128 attempts, 32 to 36 nonces and 256 kits. Work is an estimate, on streams from AES and at a tenth of their rate.
"""
import copy
import json
import sys
from math import exp, factorial

WRONG, sys.argv = "--controls" in sys.argv, sys.argv[:1]      # the scripts that the model reads have controls of their own under this flag

import _sets_serac as M
import _sets_serac_top as TOP
from _sets_profile import BY_SET, FIVE_RUNS, TODAY
from _sets_serac import PARS, SE, Group, configs, keccak, price, show, sweep, tell

bad = []
if WRONG:
    old = Group.place
    Group.place = lambda s, *a: (lambda x: dict(x, show=x["show"] + x["rows"], stream=2 * x["stream"]))(old(s, *a))


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


SLOTS, ALL = ((4, 1, 3, 2), (10, 3, 7, 4), (13, 4, 9, 5), (25, 8, 17, 9)), ((3, 1, 3, 1), (5, 2, 5, 1), (9, 4, 9, 1), (17, 8, 17, 1), (25, 12, 25, 1))
ALONE, SIZES = ((5, 2, 3, 1), (9, 4, 5, 1), (17, 8, 9, 1), (25, 12, 13, 1), (25, 8, 9, 9)), ((4, 1), (7, 2), (10, 3), (13, 4), (25, 8))
INDICES, tail = {44: 10, 65: 8, 87: 10}, lambda mean, n: 1 - sum(exp(-mean) * mean ** i / factorial(i) for i in range(n))
opts = lambda M_, f, T, k: dict(alone=True, tops=("binary",) if k > 1 else ("binary", "ring")) if T == f + 1 else {}
two = lambda p, z, row, **k: sweep(Group(p, z, *row), ((2, 1),), **opts(*row), **k)[0]
robust = lambda p, z, N, s, f: Group(p, z, N - s, f, 2 * f + 1, min(N - s - 2 * f, f + 1), N, f + 1, True)


def ladder(p, z, N, f, outs, plan=(2, 1)):      # a key has one profile, the best one in calm
    x = sweep(robust(p, z, N, 0, f), (plan,), names=True, masks=INDICES[p.name])[0]
    return [x] + [sweep(robust(p, z, N, s, f), (plan,), names=True, masks=INDICES[p.name], only=x["c"]["form"])[0] for s in outs]


print("1. Controls: on 65 at current sizes the printed rows return")
pair = lambda x: (round(x["kB"]), round(x["down"]))
got = [pair(two(PARS[65], TODAY, r)) for r in SLOTS + ALL[1:] + ALONE]
check(f"Serac in two stages: {got}", got == [(50, 91), (45, 144), (42, 151), (38, 188), (94, 120), (107, 148), (134, 188), (156, 237), (96, 119), (118, 152), (152, 197), (182, 253), (49, 199)])
got = [tuple(map(pair, ladder(PARS[65], TODAY, N, f, (f,)))) for N, f in SIZES]
check(f"robust Serac, calm and f out: {got}", all(abs(a - b) <= 1 for x, y in zip(got, (((53, 96), (88, 98)), ((47, 125), (100, 126)), ((47, 151), (109, 152)), ((44, 160), (114, 160)), ((40, 202), (142, 203)))) for u, v in zip(x, y) for a, b in zip(u, v)))
got = [round(x["secs"]) for x in ladder(PARS[65], TODAY, 25, 8, (8,))]
check(f"robust Serac among 25, core-seconds in calm and with eight out: {got}", all(abs(a - b) <= 1 for a, b in zip(got, (50, 52))))
if WRONG:
    print(len(bad), "of 3 checks fail")
    sys.exit(len(bad) != 3)

print("\n2. Rows at the sizes for the set: M prepare, f, T sign, slots | one, two, three stages with one ahead, three with none | two stages: at current sizes; seconds on AES and Keccak; the busiest helper; a first batch, kB sent; received")
best = {}
for name in (44, 65, 87):
    p, z = PARS[name], BY_SET[name]
    print(f"   ML-DSA-{name}, sizes {z.name}")
    for row in SLOTS + ALL + ALONE:
        e, o = Group(p, z, *row), opts(*row)
        r = sweep(e, **o)
        x = best[name, row] = r[1]
        k = {key: v for key, v in o.items() if key != "tops"}
        today, slow, first = price(Group(p, TODAY, *row), next(c for c in configs(Group(p, TODAY, *row), (x["c"]["top"],)) if c["form"] == x["c"]["form"]), 2, 1, **k), keccak(lambda: two(p, z, row, only=x["c"]["form"])), price(e, x["c"], 2, 1, first=True, **k)
        print("  ", row, "|", " | ".join(map(show, r)), "| %.1f for %.1f; %.2g, %.2g s; %.0f; %.0f; %.0f" % (today["kB"], x["kB"], x["secs"], slow["secs"], x["helper"], first["kB"], first["down"]))
        print("      ", tell(x), x["c"]["core"].get("name", ""), x["dither"], flush=True)

print("\n3. Robust Serac among N = 3f + 1: calm | f out | seconds on AES, calm and f out; on Keccak, calm | one stage and three stages with none ahead, calm | profile | calm batches in which eight indices and those of the set (10, 8, 10) run out; releases that one cheater spoils; disputes per release")
for name in (44, 65, 87):
    p, z = PARS[name], BY_SET[name]
    for N, f in SIZES:
        x, y = ladder(p, z, N, f, (f,))
        print(f"   {name}, N {N}:", show(x), "|", show(y), "| %.2g, %.2g; %.2g |" % (x["secs"], y["secs"], keccak(lambda: sweep(robust(p, z, N, 0, f), ((2, 1),), names=True, masks=INDICES[name], only=x["c"]["form"])[0])["secs"]),
              ", ".join(show(v) for v in sweep(robust(p, z, N, 0, f), ((1, 1), (3, 0)), names=True, masks=INDICES[name])), "|", x["c"]["form"], "| %.3f, %.3f; %.0f; %.3f" % (tail(x["opens"], 8), tail(x["opens"], INDICES[name]), 63 * x["reach"], 1 - x["c"]["hint"] * x["c"]["norm"]), flush=True)
    print("      among 25 with none to eight left out, kB sent:", [round(v["kB"]) for v in ladder(p, z, 25, 8, range(1, 9))])

print("\n4. Levers, two stages, on the rows with 2f + 1 signers: kB sent; received at rounds")
line = lambda name, p, z, rows=SLOTS + ALL, **k: print(f"   {name}:", " | ".join(show(two(p, z, r, **k)) for r in rows), flush=True)
other = lambda name, tables, **k: (lambda p: (p.__dict__.update(tables=tables, **k), p)[1])(copy.copy(PARS[name]))
line("44, the first dither rides on the core", PARS[44], BY_SET[44], merged=True)
Group.chains = False
line("44, plain dithers only", PARS[44], BY_SET[44])
Group.chains = True
line("44, the long table only", other(44, PARS[44].tables[:1]), BY_SET[44])
line("87, the long table only", other(87, PARS[87].tables[1:]), BY_SET[87])
line("87, the long table at k = 320, 384, 480, rows with f + 1 signers", other(87, [PARS[87].tables[1][:6] + ((320, 384, 480),)]), BY_SET[87], ALONE)
line("87, chances per run under 2^-251", PARS[87], FIVE_RUNS)
short65 = other(65, PARS[65].tables + [(4, 17, 3.2, 2.4, 52, 9.05, (640, 660))])
line("65, with the short table in a ring of 17 bits", short65, TODAY)
print("      it saves, kB sent; rounds more:", " | ".join("%.1f; %.2f" % (best[65, r]["kB"] - y["kB"], y["rounds"] - best[65, r]["rounds"]) for r in SLOTS + ALL for y in [two(short65, TODAY, r)]), flush=True)
print("   87 as the trial on the crate runs it (long table, k = 480, binary top, b 18, cells 6, 6, current sizes):",
      " | ".join(show(two(other(87, PARS[87].tables[1:]), TODAY, r, only=("binary", 18, 6, 6, 3, 5, 17, 480))) for r in SLOTS[:3] + ALL[:2]))

print("   the same with the short table, k = 320:", " | ".join(show(two(PARS[87], TODAY, r, only=("binary", 18, 6, 6, 3, 4, 16, 320))) for r in SLOTS[:3] + ALL[:2]))
for name in (44, 65, 87):
    print(f"   {name}, four stages with none ahead:", " | ".join(show(sweep(Group(PARS[name], BY_SET[name], *r), ((4, 0),))[0]) for r in SLOTS + ALL), flush=True)

print("\n5. Blocks of attempts: kB sent; received at 3.2, 4 and 5 rounds, with one or two releases at a time and a mix under one profile")
text = (M.HERE / "serac_blocks_costs.py").read_text()
for name in (44, 65, 87):
    p, z, space = PARS[name], BY_SET[name], {}
    exec("from functools import lru_cache\nfrom math import comb\nWRONG = False\n@lru_cache(None)\ndef schedule" + text.split("def schedule")[1].split("def configs")[0].replace("0.985", str(p.admit)).replace("0.015", str(1 - p.admit)), space)
    exec("plans = " + text.split("plans = ")[1].split("\n")[0] + "\nPLANS = plans(2)\ndef at" + text.split("def at")[1].split("def row")[0].replace(', "tops", "cores", "kits", "calls"', ""), space)
    out = []
    for row in SLOTS:
        e = Group(p, z, *row)
        plan = lambda c, x: space["schedule"](round(c["window"], 5), round(c["test"] * c["hint"] * c["norm"], 5), *x[:4], 1, 0)
        cs = list(configs(e, ("binary", "ring")))
        keep = {c["form"]: c for x in ((1, 1, 1, 1), (2, 1, 1, 1), (1, 8, 2, 2), (1, 12, 3, 2)) for c in sorted(cs, key=lambda c: price(e, c, x[0], 1, plan=plan(c, x))["kB"])[:3]}
        res = [dict(price(e, c, x[0], 1, plan=plan(c, x)), at=c["form"]) for c in keep.values() for x in space["PLANS"] if not x[4]]
        out.append(", ".join("%.0f; %.0f" % (y["kB"], y["down"]) for y in (space["at"](res, r) for r in (3.2, 4, 5))))
    print(f"   {name}:", " | ".join(out), flush=True)
    if name == 65:
        check("control: the printed 103; 210, 100; 338, 95; 358 and 87; 481 return within 1%", all(abs(int(a) / b - 1) < 0.01 for x, y in zip(out, ((103, 210), (100, 338), (95, 358), (87, 481))) for a, b in zip(x.split(",")[0].split(";"), y)))

print("\n6. Rounds of the program of a batch of attempts on new blocks, at the profiles of section 2: 16 cells with the binary top; 44 cells with plain dithers, and through a chain where the row takes one")
for row in SLOTS + ALL:
    c = best[44, row]["c"]
    m, b, groups = c["core"]["matrix"], c["b"], SE["sizes"](c["j2"] + 4, c["low"])
    mode, plans = M.core44(json.dumps(m), b, c["core"]["keep"])[4]
    worst, via, other_m = 0, 0, best[44, row]["chain"]
    for (ops, _, _), (_, _, low), moves in zip(M.grown(json.dumps(m), 4, mode)[2], M.grown(json.dumps(m), b)[2], plans):
        w = SE["word"](m, len(low))
        ready = [[8 * bool(mode) + 1] * n for n in TOP.columns(*ops)]
        for i, t in enumerate(w[b:]):
            ready[i % 5].append(t)
        left, carry, at = TOP.rounds(ready, moves, False), 1, b - sum(groups)
        for i, s in enumerate(groups):      # the loop of core_rounds
            carry, at = max(carry, max(w[at:at + s]) + (s - 1).bit_length()) + (i > 0), at + s
        cols = [x + [carry] * (i == 0) + [1] * (row[1] + 1) * (i < 4) for i, x in enumerate(left)]      # plain dithers
        worst = max(worst, TOP.rounds(cols, TOP.plan(tuple(map(len, cols)))[1]))
        if other_m:
            part = M.through(json.dumps(other_m), c["core"]["left"])[2]
            for more, _, _ in M.grown(json.dumps(other_m), 4, part)[2]:
                cols = [x + [carry] * (i == 0) + [8 * bool(part) + 1] * n for i, (x, n) in enumerate(zip(left, TOP.columns(*more)))]
                via = max(via, TOP.rounds(cols, TOP.plan(tuple(map(len, cols)))[1]))
    print("  ", row, SE["core_rounds"](row[1], m, b, groups, "binary"), ";", worst, via or "-")
sys.exit(1 if bad else 0)
