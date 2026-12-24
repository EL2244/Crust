#!/usr/bin/env python3
"""aggregate.py results/NAME...: one row per measurement over all processes, in results/NAME/summary.csv.

The unit is the process.  In the warm and cold scenarios a process gives the lower quartile of its calls,
or, for calls over 0.6 ms, which cannot escape the timer ticks, the median less the stolen share.  In the
other scenarios it gives the median.  cycles is the median of these over the processes; low and high are
the extremes; error is the standard error of their mean; at_scalar_clock is the same time in cycles of the
clock of scalar code, if the clock after these calls was over 2.5% below the control's in most processes
(in all of them, if the control's own clock was unsteady; by 10% in all of them, where it was so in this row and in two thirds of the host's rows).

A process is left out of a row if it kept fewer than 10 calls (5 totals) or less than a fifth of them (a
twentieth for calls under 0.3 ms, during which another tenant can hardly come and go unseen); of a whole
operation and scenario if the control's calls were off by more than 1% (after a sleep, off their median over the
processes, if that is 3% high); and altogether if its value for
the window probe is 5% over the least on this machine.  Of the set "go", only Go's rows are taken.  A total is
left out if the control's total misses 60000 by more than 5% of it.  Rows left with no process stay, empty.

Where the processes read counters (header line "counters"), these replace the probes, the control's 1% is not asked,
and column probed keeps what the probes gave.  A call costs all cycles, if they are counted, or those in user mode, plus its time in the kernel for
the operations in DRAWS.  Its time is these cycles at the counted clock: relative to the control's clock in the warm and
cold scenarios (taken if it is 2% lower; processes in which the host left the control its full clock go first, and on
Intel's cores, whose clock has fixed steps, a lower one is read against the full clock), and to that of the loop without calls in the others.  A total is the
difference of counted cycles, and what a lower clock in the rounds with calls costs (column slowdown, the clock
without calls over the clock with them).  Where the host's clock drifts (the control's slowdown is off by 0.1% in
a twentieth of the rows of a process) and fewer than three processes are free of that, the second part is added only if the slowdown is 3 + 24/n standard errors over 1, for n processes; if it is not,
slowdown_error times the length of a round says how much could be hidden.

Where the clock's steps are too small or too short for the probes and no counters are read, a file TIMED in the folder makes at_scalar_clock the time
of the calls whenever that is 1% above their cycles and the control kept the scalar clock.

A folder without raw files keeps its summary.csv.  headline.csv, beside the folders, has one line per library, operation and machine, in cycles.
"""
import collections, csv, glob, gzip, os, re, statistics as st, sys

PLAIN = ("warm", "cold-l2", "cold-mem")
DRAWS = ("sign", "keygen", "ecdhe")  # these may ask the kernel for random bytes
KEY = "library variant curve op batch chain scenario work_us what".split()


def read(path):
    lines = (gzip.open if path.endswith(".gz") else open)(path, "rt").read().splitlines()
    head = dict(l[2:].split(": ", 1) for l in lines if l.startswith("# ") and ": " in l)
    head["set"] = os.path.basename(path)
    return head, list(csv.DictReader(l for l in lines if not l.startswith("#")))


def estimate(r):
    return r["core"] if "core" in r else probed(r)


def probed(r):
    if r["scenario"] not in PLAIN:
        return float(r["cycles"])
    return float(r["cycles"]) * (1 - float(r["stolen"])) if length(r) > 600e3 else float(r["q1"])


def length(r):
    return float(r["ns"]) * int(r["batch"]) * int(r["chain"])


def time(r):
    """Nanoseconds, by the rule of probed().  Where the clock moves between visits, the quartile of cycles is not that of time."""
    if length(r) > 600e3:
        return float(r["ns"]) * (1 - float(r["stolen"]))
    return float(r.get("ns_q1") or float(r["ns"]) * float(r["q1"]) / float(r["cycles"]))  # some files lack the column


def use_counters(counters, rows, where):
    """Sets r["core"], the estimate by the counters, r["ratio"], the clock against its reference, and r["timed"]."""
    num = lambda r, k: float(r[k])
    user, everything = "user" in counters, "all" in counters
    calls = {tuple(r[k] for k in KEY[:8]): r for r in rows if r["what"] == "call" and num(r, "counted_ghz")}
    control = {where(r): num(r, "counted_ghz") for r in calls.values() if r["library"] == "control"}
    steady, draw = collections.defaultdict(list), lambda r: (r["curve"], r["scenario"], r["work_us"], r["batch"])
    for r in calls.values():
        plain, long = r["scenario"] in PLAIN, length(r) > 600e3
        r["ratio"] = num(r, "counted_ghz") / ((control.get(where(r)) if plain else num(r, "ghz")) or st.median(control.values()))
        r["kernel"] = 0
        if r["op"] in DRAWS and r["library"] != "control" and user:
            whole = num(r, "all_q1") if everything else num(r, "q1") * num(r, "counted_ghz") / (num(r, "ghz") or 1)
            r["kernel"] = max(0, whole - num(r, "counted_q1"))
            if long:  # medians here, less the timer's share; a small rest is noise
                whole = num(r, "all") if everything else num(r, "ns") * num(r, "counted_ghz")
                r["kernel"] = whole * (1 - num(r, "stolen")) - num(r, "counted")
                r["kernel"] *= r["kernel"] > 0.015 * whole
            if r["library"].startswith("small") and abs(r["ratio"] - 1) < 0.004 and r["op"] != "ecdhe" and num(r, "q1"):
                steady[draw(r)].append(r["kernel"])
    for r in calls.values():
        plain, long = r["scenario"] in PLAIN, length(r) > 600e3
        if not everything and r["library"].startswith("small") and r["op"] in DRAWS and steady[draw(r)]:
            r["kernel"] = st.median(steady[draw(r)])  # the same system call, read beside short code that keeps the clock
        if not user:
            core = num(r, "all") * (1 - num(r, "stolen")) if plain and long else num(r, "all_q1" if plain else "all")
        elif everything and not long:
            core = num(r, "all_q1" if plain else "all")
        else:
            core = num(r, "counted_q1" if plain and not long else "counted") + r["kernel"]
        r["timed"] = core / r["ratio"]
        r["core"] = core if plain else r["timed"]
    drift = sorted(abs(num(r, "slowdown") - 1) for r in rows if r["library"] == "control" and r["what"] == "total")
    for r in rows:
        r["firm"] = drift and drift[len(drift) * 19 // 20] < 0.001
        r["base"] = control.get(where(r), 0)
        call = calls.get(tuple(r[k] for k in KEY[:8]))
        if r["what"] == "total" and call and num(r, "slowdown"):
            r["core"] = num(r, "counted") + call["kernel"] if user else num(r, "all")
            r["timed"] = num(r, "counted_timed") + call["kernel"]


COLUMNS = {"warm": ("warm", "0", "call"), "cold_l2": ("cold-l2", "0", "call"), "cold_mem": ("cold-mem", "0", "call")}
COLUMNS |= {name + "_at_scalar_clock": key + ("time",) for name, key in COLUMNS.items()}
COLUMNS |= {f"{work}_{us}us": (work, us, "call" if work == "sleep" else "total")
            for work in ("scalar", "copy", "walk", "sleep") for us in ("30", "300", "3000")}
headline = collections.defaultdict(dict)

for folder in sys.argv[1:]:
    files = [read(p) for p in sorted(glob.glob(folder + "/*-[0-9]*.csv*")) if not os.path.basename(p).startswith("beside-")]  # those are for beside_rows.py
    files = [f for f in files if "scalar_ghz" in f[0]]  # results/tuning has tables of another kind
    if not files and not os.path.exists(folder + "/summary.csv"):
        continue
    if not files:
        for r in csv.DictReader(open(folder + "/summary.csv")):
            key = tuple(r[k] for k in KEY)
            line = headline[(os.path.basename(folder.rstrip("/")),) + key[:5]]
            if r["processes"] != "0":
                line[key[6:]], line[key[6:] + ("time",)] = r["cycles"], r["at_scalar_clock"]
        continue
    scalar = st.median(float(h["scalar_ghz"]) for h, _ in files)
    best = min(float(h["window_best"]) for h, _ in files)
    groups, seen = collections.defaultdict(list), collections.Counter()
    woken = collections.defaultdict(list)  # after a sleep some hosts run all code at a lower clock, the control too
    for _, rows in files:
        for r in rows:
            if r["library"] == "control" and r["scenario"] == "sleep" and int(r["n"]):
                woken[r["curve"], r["op"], "sleep", r["work_us"]].append(float(r["cycles"]))
    expected = {k: st.median(v) for k, v in woken.items() if st.median(v) > 1.03 * 60000}
    for head, rows in files:
        for check, verdict in head.items():
            if check.startswith("check") and not verdict.startswith(("0 wrong", "the reference")):
                print(folder, check, verdict)
        where = lambda r: (r["curve"], r["op"], r["scenario"], r["work_us"])
        if head.get("counters"):
            use_counters(head["counters"].split(), rows, where)
        off = {where(r) for r in rows if r["library"] == "control" and r["what"] == "call"
               and abs(float(r["cycles"]) / expected.get(where(r), 60000) - 1) > 0.01 and "core" not in r}
        clock = {where(r): float(r["ghz"]) for r in rows if r["library"] == "control" and r["what"] == "call"}
        rate = {where(r): 60000 / (time(r) or 1e9) for r in rows if r["library"] == "control" and r["what"] == "call" and float(r["cycles"])}
        for r in rows:
            r["control_ghz"], r["control_rate"] = clock[where(r)], rate.get(where(r), 0)
            if re.match("[a-z]?go-", head["set"]) and r["library"] != "go":
                continue
            key = tuple(r[k] for k in KEY)
            seen[key] += 1
            short = length(r) < 300e3 and r["what"] == "call"
            if "core" in r and float(r["quiet"]):  # calls at an unsteady clock count here
                r["quiet"], r["n"] = min(1, float(r["quiet"]) * int(r["n_counted"]) / int(r["n"])), r["n_counted"]
            if (float(head["window_best"]) < 1.05 * best and where(r) not in off
                    and int(r["n"]) >= (5 if r["what"] == "total" else 10) and float(r["quiet"]) >= (0.05 if short else 0.2)):
                groups[key].append(r)
    clocks = [float(r["ghz"]) for k, rows in groups.items() if k[0] == "control" and k[6] == "warm" for r in rows]
    top = sorted(float(r.get("counted_ghz") or 0) for k, rows in groups.items() if k[0] == "control" and k[8] == "call" for r in rows)
    top = top[len(top) * 9 // 10]
    levels = any("Intel" in h.get("model name", "") for h, _ in files)  # fixed steps of the clock, whatever the control's
    firm = sum(c > 0.99 * scalar for c in clocks) > len(clocks) / 3
    small_steps = os.path.exists(folder + "/TIMED")
    control = {}
    with open(os.path.join(folder, "summary.csv"), "w") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(KEY + "processes cycles low high error at_scalar_clock median ns ghz gap_us quiet stolen counted probed slowdown slowdown_error".split())
        first = [k for k in seen if k[0] == "control" and k[8] == "total"]  # once ahead, since the others are judged by them
        for n, key in enumerate(first + list(seen)):
            rows = groups.get(key, [])
            full = [r for r in rows if key[6] in PLAIN and "core" in r and float(r["counted_ghz"]) / r["ratio"] > 0.99 * top]
            if key[6] not in PLAIN:
                full = [r for r in rows if "core" in r and (r["firm"] or key[8] == "call") and (not levels or r["base"] > 0.99 * top)]
            rows = full if len(full) > 2 else rows  # those where the host left the control its full clock, or a steady one
            c = [estimate(r) for r in rows]
            counted = [r for r in rows if "core" in r]
            slow = [float(r["slowdown"]) if key[8] == "total" else 1 / r["ratio"] for r in counted]
            slow_error = st.stdev(slow) / len(slow) ** 0.5 if len(slow) > 1 else float("nan")
            if key[8] == "total" and slow:
                shown = st.mean(slow) - 1 > (3 + 24 / len(slow)) * slow_error
                c = [r["timed"] if "core" in r and (shown or r["firm"]) else estimate(r) for r in rows]
            if rows and key[8] == "total" and key[0] == "control":
                control[key[2:4] + key[6:8]] = st.median(c)
            if n < len(first):
                continue
            if rows and key[8] == "total" and key[0] != "control":
                miss = abs(control.get(key[2:4] + key[6:8], 0) - 60000)
                rows = rows if miss < 0.05 * st.median(c) * int(key[4]) * int(key[5]) else []
            line = headline[(os.path.basename(folder.rstrip("/")),) + key[:5]]
            if not rows:
                out.writerow(list(key) + [0])
                continue
            col = lambda name: [float(r[name]) for r in rows]
            steady = [r for r in rows if r["control_ghz"] > 0.99 * scalar]
            ratios = [float(r["ghz"]) / (r["control_ghz"] or scalar) for r in steady or rows]
            lowered = key[6] in PLAIN and ((firm or len(steady) > max(2, 0.75 * len(rows))) and (st.median(ratios) if len(steady) > 2 else max(ratios)) < 0.975
                                           or len(rows) > 2 and max(float(r["ghz"]) / (r["control_ghz"] or scalar) for r in rows) < 0.9)
            if small_steps and key[6] in PLAIN and not counted and all(r["control_rate"] > 0.99 * scalar for r in rows):
                lowered = st.median(time(r) * scalar for r in rows) > 1.01 * st.median(c)
            timed = st.median(time(r) * scalar for r in rows) if lowered and not counted else st.median(c)
            if counted and key[6] in PLAIN:
                if levels and st.median(slow) > 1.005 and not st.mean(slow) - 1 < 4 * slow_error:
                    slow = [top / float(r["counted_ghz"]) for r in counted]
                    slow_error = st.stdev(slow) / len(slow) ** 0.5 if len(slow) > 1 else float("nan")
                timed = st.median(r["core"] * x for r, x in zip(counted, slow)) if st.median(slow) > 1.02 else st.median(c)
            ghz = st.median(float(r["counted_ghz"]) for r in counted) if counted and key[8] == "call" else st.median(col("ghz"))
            error = st.stdev(c) / len(c) ** 0.5 if len(c) > 1 else float("nan")
            digits = 1 if st.median(c) < 1000 else 0
            line[key[6:]], line[key[6:] + ("time",)] = f"{st.median(c):.{digits}f}", f"{timed:.{digits}f}"
            out.writerow(list(key) + [len(c)]
                         + [f"{x:.{digits}f}" for x in (st.median(c), min(c), max(c), error, timed, st.median(col("cycles")))]
                         + [f"{st.median(col('ns')):.1f}", f"{ghz:.3f}", f"{st.median(col('gap_us')):.0f}",
                            f"{st.mean(col('quiet')):.2f}", f"{st.mean(col('stolen')):.3f}", f"{st.median(col('counted')):.1f}"]
                         + ([f"{st.median(map(probed, rows)):.{digits}f}", f"{st.median(slow):.4f}", f"{slow_error:.4f}"] if counted else []))
    kept = sum(map(len, groups.values()))
    print(f"{folder}: {len(files)} processes, {kept} of {sum(seen.values())} rows kept, {len(seen) - len(groups)} measurements lost")

with open(os.path.join(os.path.dirname(sys.argv[1].rstrip("/")), "headline.csv"), "w") as f:
    out = csv.writer(f, lineterminator="\n")
    out.writerow(["machine"] + KEY[:5] + list(COLUMNS))
    for key, values in headline.items():
        out.writerow(list(key) + [values.get(c, "") for c in COLUMNS.values()])
