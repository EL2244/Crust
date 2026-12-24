"""Families of seeds at 17 of 25 under the solver _call_price_seeds_solver.cpp (proofs/lower-bounds/few-vectors.md, Table 1 and section 3).

Run:  python3 call_price_families.py                        reads _call_price_families.txt, checks it and repeats three of its runs (needs g++; five minutes)
      python3 call_price_families.py --write CORES MINUTES  makes the runs that the file lacks and starts none after MINUTES (about 13 core-hours, 1 GB a run)

A family is a union of orbits of a group on the 25 points. Group gam has the 1,200 maps ax + b and ax^5 + b of F_25, with seeds of three and four points.
Group pm1 has the 6,000 affine maps of determinant 1 or -1 over F_5, with seeds of three to six points. A family gives a party at most 276 seeds beside pair
keys and has no room for a further orbit of these sizes. A further seed only adds draws, so each smaller family has a factor as large. An orbit s:o is orbit o
of the solver's list for size s. The solver fits the variances to one of three products. Mode mean takes the factor F, the largest mean variance over a signer
set times the largest energy. Mode max takes the largest rest in place of this mean. Mode avg takes the mean over all rests times the mean energy over all
coalitions, and its least value lies under the other two.
  Step 1: each family, mode avg, 40 turns.
  Step 2: in each group the 16 least of step 1 and each 25th of the others, and the printed family, mode avg, 150 turns.
  Step 3: the 8 least of step 2, in mode mean with 200 turns and in mode max with 240, and the printed family in mode mean.
The values are those at which the solver ends, in floating point in the linear Gaussian model. They are upper values and no bounds from below.
"""
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from group_keys_bound import solve as solve_triples

HERE, CAP = Path(__file__).resolve().parent, 276
DATA = HERE / "_call_price_families.txt"
HEAD = "python3 call_price_families.py --write 16 100   (again until no run is left); group, mode, turns, orbits | largest rest, largest mean over a set, mean over all"
PRINTED, SETS = "3:0 3:2 4:0 4:7 4:9 4:13", {}
work = tempfile.TemporaryDirectory()
FLOW = work.name + "/flow"
subprocess.run(["g++", "-O3", "-ffp-contract=off", "-o", FLOW, str(HERE / "_call_price_seeds_solver.cpp")], check=True)


def orbits(group, sizes):
    """Seeds at a party for each orbit that fits."""
    out = {}
    for line in subprocess.run([FLOW, group, "list"], capture_output=True, text=True, check=True).stdout.splitlines():
        if line.startswith("size") and int(line[5]) in sizes:
            out.update({line[5] + ":" + w.split("=")[0]: round(float(w.split("=")[1])) for w in line.split()[2:]})
    return {k: v for k, v in out.items() if v <= CAP}


def families(seeds):
    names, out = list(seeds), []

    def grow(i, left, taken):
        if i == len(names):
            if all(seeds[n] > left for n in names if n not in taken):
                out.append(" ".join(taken))
            return
        if seeds[names[i]] <= left:
            grow(i + 1, left - seeds[names[i]], taken + [names[i]])
        grow(i + 1, left, taken)
    grow(0, CAP, [])
    return out


def solve(run):
    group, mode, turns, family = run
    said = subprocess.run([FLOW, group, mode, str(turns), "3", *family.split()], capture_output=True, text=True, check=True).stdout
    SETS[family] = ", ".join("{" + line.split("{ ")[1].split(" }")[0].replace(" ", ", ") + "}" for line in said.splitlines() if line.startswith("seed orbit"))
    return tuple(float(w.strip(",")) for w in said.split("final")[1].splitlines()[0].split("):")[1].split() if w[0].isdigit())


SEEDS = {"gam": orbits("gam", (3, 4)), "pm1": orbits("pm1", (3, 4, 5, 6))}
ALL = {g: families(s) for g, s in SEEDS.items()}


def steps(done):
    """The runs of the three steps, as far as the earlier steps fix them."""
    one = [(g, "avg", 40, f) for g in ALL for f in ALL[g]]
    if any(r not in done for r in one):
        return [one]
    two = [("gam", "avg", 150, PRINTED)]
    for g in ALL:
        order = sorted(ALL[g], key=lambda f: (done[g, "avg", 40, f][2], f))
        two += [(g, "avg", 150, f) for f in order[:16] + order[16 + 24::25]]
    if any(r not in done for r in two):
        return [one, two]
    low = [(g, f) for g, _, _, f in sorted(two, key=lambda r: (done[r][2], r))[:8]]
    return [one, two, [(g, "mean", 200, f) for g, f in low + [("gam", PRINTED)]] + [(g, "max", 240, f) for g, f in low]]


def read():
    done = {}
    for line in DATA.read_text().splitlines()[1:] if DATA.exists() else []:
        run, values = line.split(" | ")
        g, mode, turns, family = run.split(" ", 3)
        done[g, mode, int(turns), family] = tuple(map(float, values.split()))
    return done


if "--write" in sys.argv:
    cores, end, done, lock = int(sys.argv[2]), time.time() + 60 * float(sys.argv[3]), read(), threading.Lock()

    def one(run):
        if time.time() < end:
            values = solve(run)
            with lock:
                done[run] = values
                DATA.write_text("\n".join([HEAD] + ["%s %s %d %s | %.4f %.4f %.4f" % (*r, *v) for r, v in sorted(done.items())]) + "\n")
    while time.time() < end and (left := [r for r in steps(done)[-1] if r not in done]):
        with ThreadPoolExecutor(cores) as pool:
            list(pool.map(one, left))
    print(len(done), "runs stored,", len([r for r in steps(done)[-1] if r not in done]), "left in this step")
    sys.exit()

failed, count = [], 0


def check(name, holds, shown):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name + ": " + shown, flush=True)
    if not holds:
        failed.append(name)


def sizes(g, family):
    """Seeds at a party by the number of holders."""
    return " + ".join("%d of %s" % (sum(SEEDS[g][o] for o in family.split() if o[0] == s), s) for s in sorted({o[0] for o in family.split()}))


done = read()
one, two, three = steps(done)
assert set(done) == set(one + two + three)  # the file holds each run of the three steps and no other
mean = lambda r: (done[r][2], r)
first = lambda r: done[r[0], "avg", 40, r[3]][2]
group, _, _, best = min((r for r in three if r[1] == "max"), key=lambda r: done[r][0])
AGAIN = [(group, "mean", 200, best), ("gam", "avg", 150, PRINTED), min((r for r in two if r[0] == "pm1"), key=mean)]
with ThreadPoolExecutor(4) as pool:
    *again, fours = pool.map(solve, AGAIN + [("gl", "avg", 60, "all4")])

print("Step 1. Group | families | mean over all after 40 turns: least, median, largest")
for g in ALL:
    v = sorted(done[r][2] for r in one if r[0] == g)
    print("  %s | %d | %.2f, %.2f, %.2f" % (g, len(v), v[0], v[len(v) // 2], v[-1]))
print("Step 2. The runs that end under 3.47 | seeds at a party, by holders | mean over all after 40 and after 150 turns")
for r in sorted(two, key=mean):
    if done[r][2] < 3.47:
        print("  %s %s | %s | %.3f, %.3f" % (r[0], r[3], sizes(r[0], r[3]), first(r), done[r][2]))
print("Step 3. Family | seeds at a party, by holders | F, in mode mean | largest rest, in mode max")
for g, _, _, f in sorted((r for r in three if r[1] == "mean"), key=lambda r: (done[r][1], r)):
    print("  %s %s | %s | %.3f | %s" % (g, f, sizes(g, f), done[g, "mean", 200, f][1], "%.3f" % done[g, "max", 240, f][0] if f != PRINTED else "see _call_price_seeds_solver.txt"))
print("The family %s %s takes the orbits of %s" % (group, best, SETS[best]))
least, printed = min(done[r][2] for r in two), done["gam", "avg", 150, PRINTED][2]
fall, rest = max(first(r) - done[r][2] for r in two), min(done[r][2] for r in one if (r[0], "avg", 150, r[3]) not in done)
factor, top, triples = done[AGAIN[0]][1], done[group, "max", 240, best][0], done["pm1", "avg", 150, "3:0 3:1 3:2"][2]
check("533 and 79 families", [len(f) for f in ALL.values()] == [533, 79], ", ".join(str(len(f)) for f in ALL.values()))
check("the least mean over all after 150 turns is 3.43, and the printed family has 3.46", [round(least, 2), round(printed, 2)] == [3.43, 3.46], "%.3f, %.3f" % (least, printed))
check("each other family, less the largest fall from 40 to 150 turns, stays over the least", rest - fall > least, "%.3f less %.3f" % (rest, fall))
check("F is at most 3.44 on the family named, and at most 3.47 on the printed one", 3.43 < factor < 3.44 and 3.46 < done["gam", "mean", 200, PRINTED][1] < 3.47,
      "%.3f, %.3f" % (factor, done["gam", "mean", 200, PRINTED][1]))
check("the family named has the least largest rest of step 3, at most 3.54", 3.53 < top < 3.54, "%.3f" % top)
gain = lambda x: 100 * (1 - (x / solve_triples(17, 25, 3)[0]) ** .5)
check("the root of F lies 2.0% and 1.6% under that of the least on all triples", [round(gain(x), 1) for x in (factor, done["gam", "mean", 200, PRINTED][1])] == [2.0, 1.6],
      "%.1f, %.1f" % (gain(factor), gain(done["gam", "mean", 200, PRINTED][1])))
check("three stored runs come out again", all(abs(x - y) < 1e-3 for r, v in zip(AGAIN, again) for x, y in zip(v, done[r])), "%.2f, %.2f, %.2f" % (again[0][1], again[1][2], again[2][2]))
check("control, all triples give the 3.60 of the printed key, and all fours, on 2,024 seeds, pass under 3.43", round(triples, 2) == 3.6 and fours[2] < 3.1, "%.2f, %.2f" % (triples, fours[2]))
print(f"{count - len(failed)} of {count} checks hold")
sys.exit(1 if failed else 0)
