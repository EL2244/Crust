"""The random search over chains (proofs/cores-circulant.md: Table 1 and limit 6).

Run:  python3 cores_circulant_search.py              (about five minutes on four cores)
      python3 cores_circulant_search.py --long       writes _circulant_search.txt (sixteen runs on one core each, about 90 minutes in all)
Part 1 gives the search the plan of each chain in _circulant_codes.txt (vectors, inner steps of each output, factors 2 or none) and its weights as caps, and asks for a chain of its own. Part 2 reads the long runs for 12 corrupt among 25 and repeats their first draws.
Each chain that is reported is tested again on all classes of sets by _circulant_rank.c. Prices are those of Serac at 13 of 25 in cores_circulant_costs.py (two stages, one attempt ahead),
with widths b up to 21 in place of 19, which heavier chains need. A run that finds nothing shows only that its draws hold no chain.
"""
import json
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import _circulant as CI
from _cores import Q, column_shows

HERE, LONG = Path(__file__).resolve().parent, "--long" in sys.argv
sys.argv = sys.argv[:1]
# vectors, inner steps of each output, cap on the sum of weights, steps with a factor 2 in percent, millions of draws, draws for a later output
RUNS = ((5, "5,2", 80, 0, 300, 5000), (5, "5,2", 80, 15, 300, 5000), (5, "4,3", 80, 0, 300, 5000), (5, "4,3", 80, 15, 300, 5000), (4, "5,2", 80, 0, 60, 5000), (4, "5,2", 80, 15, 300, 5000),
        (7, "5,2,3", 120, 0, 30, 3000), (7, "5,2,3", 120, 15, 100, 3000), (7, "5,3,2", 120, 0, 15, 3000), (7, "4,3,3", 120, 15, 100, 3000), (6, "5,2,3", 120, 15, 20, 3000),
        (9, "5,2,3,3", 160, 15, 15, 1000), (8, "5,2,3,3", 160, 15, 10, 1000), (5, "4,2", 84, 25, 100, 5000), (7, "5,2,2", 126, 20, 25, 3000), (9, "5,2,3,2", 168, 20, 10, 1000))


def part(name, mark):
    space = {"__file__": str(HERE / name), "__name__": name}
    exec((HERE / name).read_text().split(mark)[0], space)
    return space


R = part("cores_circulant.py", 'print("1. Codes')
check, failures, EXE = R["check"], R["failures"], R["tmp"].name + "/search"
subprocess.run(["cc", "-O3", "-march=native", "-w", "-ffp-contract=off", "-fno-math-errno", "-fno-trapping-math", "-o", EXE, str(HERE / "_circulant_search.c"), "-lm"], check=True)
search = lambda *a: subprocess.run([EXE, *map(str, a)], capture_output=True, text=True, check=True).stdout.splitlines()
long_run = lambda r, draws: search(25, 12, r[0], r[1], 42, r[2], r[3], 0, draws, r[5], 1)
if LONG:
    with ThreadPoolExecutor(16) as pool: out = list(pool.map(lambda r: long_run(r, r[4] * 10**6), RUNS))
    (HERE / "_circulant_search.txt").write_text("# python3 cores_circulant_search.py --long\n" + "".join("run %s\n" % json.dumps(r) + "\n".join(x) + "\n" for r, x in zip(RUNS, out)))
    sys.exit(0)

name = lambda c: "%d,%d:%d,%d,%d" % (c["M"], c["f"], c["k"], c["t"], len(c["steps"])) + "b" * c["binary"]
weights = lambda c: CI.shape(c)["weight"]
twos = lambda c: sum(x[4] for x in c["steps"])
shows = lambda c: sum(map(column_shows, CI.columns(CI.matrix(dict(c, name="")), 22))) / c["k"]
bears = lambda c, ms: all(failures(c, m)[1] == 0 for m in ms)


def form(c):
    """Section 1: output a adds x_a to another vector, no earlier step reads x_a, no step reads an output, and each vector is read."""
    t, st = c["t"], c["steps"]
    return all(st[o - t][0] == a != st[o - t][1] and not any(a in x[:2] for x in st[:o - t]) and not any(o in x[:2] for x in st) for a, o in enumerate(c["outs"])) and set(range(t)) <= {i for x in st for i in x[:2]}


def again(c):
    ends = [c["t"] - 1] + c["outs"]; w = weights(c)
    out = search(c["M"], c["f"], c["t"], ",".join(str(b - a - 1) for a, b in zip(ends, ends[1:])), max(w), sum(w), 15 * bool(twos(c)), c["binary"], 3 * 10**7, 10**4, -1)
    return json.loads(out[0]) if len(out) > 1 else None


with ThreadPoolExecutor(4) as pool:
    print("0. The verdicts of the search against ranks on all sets")
    for a in ((9, 3, 4, "2,1", 0), (11, 4, 4, "2,2", 0), (13, 4, 5, "2,2", 1), (13, 5, 6, "3,2,2", 0)):
        seen = [json.loads(x) for x in search(*a[:4], 12, 40, 10 * (not a[4]), a[4], 6000, 40, 1, "all")[:-1]][:400]
        agree = sum(pool.map(lambda c: c["bears"] == bears(c, (Q, 2)[:1 + c["binary"]]), seen))
        check("%d dealers, f = %d, plan %s: %d of %d verdicts agree, of which %d say that the chain bears f" % (a[0], a[1], a[3], agree, len(seen), sum(c["bears"] for c in seen)), agree == len(seen) and 0 < sum(c["bears"] for c in seen) < len(seen))
    print("1. A chain on the plan of each chain of the file, from seed 1 and up to 30 million draws: weights and Shows on 22 digits in the file | found at draw, with weights and Shows")
    new = list(pool.map(again, CI.CODES))
    for c, x in zip(CI.CODES, new): print("   %-15s %s, %.1f | %s" % (c["name"], weights(c), shows(c), "%d, %s, %.1f" % (x["draw"], weights(x), shows(x)) if x else "none"))
    print("   lighter than in the file:", [c["name"] for c, x in zip(CI.CODES, new) if x and sum(weights(x)) < sum(weights(c))], "; equal to the chain of the file:", sum(bool(x) and x["steps"] == c["steps"] for c, x in zip(CI.CODES, new)))
    check("each plan gives a chain with the same k, t and A, in the form of section 1 and with a sum of weights that is no larger", all(x and name(x) == c["name"] and form(x) and sum(weights(x)) <= sum(weights(c)) for c, x in zip(CI.CODES, new)))
    check("each of these chains keeps its rank on all sets modulo q, and the binary ones also modulo 2", all(pool.map(lambda x: bears(x, (Q, 2)[:1 + x["binary"]]), new)))
    check("control: at f = 2 two outputs on one inner step give no chain in a million draws", all(search(M, 2, 4, "1,0", 9, 18, 20, 0, 10**6, 100, 1)[-1].endswith(" 0 0") for M in (5, 7, 9)))
    print("2. 12 corrupt among 25, weights up to 42 for a line, seed 1. After each chain a run asks for a lighter one")
    stored = [x.split("\n")[1:-1] for x in (HERE / "_circulant_search.txt").read_text().split("run ")[1:]]
    first = lambda r: 10**6 if r[1].count(",") == 1 else 750000
    when = lambda x: json.loads(x)["draw"] if x[0] == "{" else int(x.split()[1])
    check("the first million draws of each run, or 750,000 from three outputs on, give the stored chains and counts", all(pool.map(lambda r, s: long_run(r, first(r))[:-1] == [x for x in s[:-1] if when(x) <= first(r)], RUNS, stored)))
    last = [json.loads(([None] + [x for x in s if x[0] == "{"])[-1] or "null") for s in stored]
    check("the lightest chain of each run has the form of section 1 and keeps its rank on all 208,012 classes modulo q", all(pool.map(lambda c: not c or form(c) and failures(c, Q)[:2] == (208012, 0), last)))
    small = list(pool.map(lambda c: c and failures(c, 1021)[1], last))
    broken = lambda c: dict(c, steps=[x if i != 1 else [x[0], x[1], (x[2] + 1) % 25, *x[3:]] for i, x in enumerate(c["steps"])])
    check("control: with one turn changed the lightest chains of the first and the eighth run lose rank", not any(pool.map(lambda c: bears(broken(c), (Q,)), (last[0], last[7]))))

C = part("cores_circulant_costs.py", 'print("1. Serac'); V = C["V"]
text = V["src"][V["src"].index("def rows("):].split("\n\n\n")[0]; assert text.count("(18, 19):") == 1
keep = V["rows"]; exec(text.replace("(18, 19):", "(18, 19, 20, 21):"), V); wide, V["rows"] = V["rows"], keep
price = lambda c: C["pick"](CI.under(CI.matrix(dict(c, name=name(c))), lambda: wide(C["S"](25, 12, 13), True, only=(2, 1)), wide=True, new=100), 99)
cell = lambda c, p: "%s: %.2f additions, %.2f numbers, weights %s, %d steps with a factor 2, %.1f Shows | %.1f; %.0f at b = %d, %.3f rounds" % (name(c), len(c["steps"]) / c["k"], c["t"] / c["k"], weights(c), twos(c), shows(c), p["kB"], p["down"], p["profile"][3], p["rounds"])
base = next(c for c in CI.CODES if c["name"] == "25,12:2,5,9"); p = price(base)
row = next(x for x in (HERE / "cores_circulant_costs.out").read_text().splitlines() if "13 of 25 alone" in x).split(", ")[1].split("-> ")[1]
check("on the chain of Table 1 Serac has the row of cores_circulant_costs.out, %s" % row, "%.0f/%.0f" % (p["kB"], p["down"]) == row)
print("   Table 1 |", cell(base, p))
print("   vectors, plan, percent of factors 2, millions of draws: draws of the last output, draws tested on all sets, chains | the lightest | Serac at 13 of 25, kB sent; received | classes that lose rank modulo 1021")
for r, s, c, z in zip(RUNS, stored, last, small):
    n = s[-1].split(); assert int(n[1]) == r[4] * 10**6
    print("  ", r[0], r[1], r[3], r[4], ":", n[-3], n[2], n[-1], "|", cell(c, price(c)) + " | %d" % z if c else "none with %.2f additions" % (sum(map(int, r[1].split(","))) / (r[1].count(",") + 1) + 1))
print("   steps (i, j, e, sign, h) of the lightest chains in the first and the eighth run:", last[0]["steps"], last[7]["steps"])
sys.exit(1 if R["bad"] else 0)
