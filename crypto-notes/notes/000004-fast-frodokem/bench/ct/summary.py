#!/usr/bin/env python3
"""summary.py --collect NAME=OUT...   results/cells.csv and results/flags.csv from runs of time.sh; NAME is a run's group
summary.py --write | --check         RESULTS.md from these two files
The check also fails if a run lacks an operation or a control, a control misbehaves, a limit or the finer test is missing, a difference
is not in DIFFER or exceeds MOST, or a record of taint.sh, forms.py or plant.py is short or does not pass."""
import csv, gzip, os, re, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CORES = ["Cascade Lake", "Ice Lake", "Sapphire Rapids", "Emerald Rapids", "Granite Rapids", "Zen 2", "Zen 3", "Zen 4", "Zen 5", "N1", "V1", "V2"]
GROUPS = "codec routines small middle large".split()
# Operations of a run on a processor
WANTED = {(c, g): n for c in CORES for g, n in dict(codec=15, routines={"N1": 15, "V1": 16, "V2": 16}.get(c, 14), small=10, middle=8, large=8, planted=2).items()}
WANTED |= {(c, "repeat"): 3 for c in ("Ice Lake", "Granite Rapids", "Zen 4")} | {("Granite Rapids", "copy"): 8, ("Zen 5", "cycles"): 14, ("Zen 3", "keccak"): 4}
WANTED |= {(c, g): 4 for c in CORES for g in ("padded", "bare")}
FAULTS = "planted", "bare"  # runs on changed copies, without controls
# Where blocks without unused ends have to differ
BARE = dict(before_key="Zen 2,Zen 4,V1,V2", before_secret="Sapphire Rapids,Granite Rapids,Zen 2,Zen 5,N1,V1", after_secret="Zen 2,V1",
            before_buffer="Sapphire Rapids,Emerald Rapids,Granite Rapids,Zen 2,Zen 3,Zen 4,Zen 5,V1,V2")
OWN_CONTROLS = "unread", "rows_as_without_mxcsr"
TAINT = {"steptaint": 1344, "scan": 1188, "planted": 0, "forms": 0}  # operations
MOST = {"Granite Rapids": 0.0006, "Zen 5": 0.0016}  # a shift, as a share of the call
KEPT = ("processor lib set op switch counter verdict cycles limit_shift limit_late limit_scatter limit_single finer finer_limit finer_z "
        "finer_flag classes figures flags processes calls step null_sd null_max welch_max").split()
# The differences that README.md explains: processor, clock, switch, operations
DIFFER = {("Granite Rapids", "constant rate", "none"): "excess add_noise difference_long unread",
          ("Granite Rapids", "constant rate", "SSBD"): "excess add_noise difference_long unread",
          ("Zen 5", "constant rate", "none"): "excess rows_as rows_as_without_mxcsr rows_sa aes_as aes_sa"}
read = lambda name: list(csv.DictReader(open(f"{HERE}/results/{name}.csv")))


def collect(runs):
    with open(HERE + "/results/cells.csv", "w") as f, open(HERE + "/results/flags.csv", "w") as g:
        cells, flags = csv.writer(f, lineterminator="\n"), csv.writer(g, lineterminator="\n")
        cells.writerow(["run"] + KEPT)
        flags.writerow("run processor cell class history figure estimate error z flag repeat repeat_error".split())
        for name, out in (r.split("=") for r in runs):
            rows = list(csv.DictReader(open(out + "/cells.csv")))
            cells.writerows([name] + [r[k] for k in KEPT] for r in rows)
            flags.writerows([name, rows[0]["processor"]] + [r[k] for k in "cell cls history figure estimate error z flag repeat repeat_error".split()]
                            for r in csv.DictReader(gzip.open(out + "/figures.csv.gz", "rt")) if r["flag"] and not r["cell"].startswith("control"))


def table(rows):
    with tempfile.NamedTemporaryFile("w") as f:
        w = csv.DictWriter(f, rows[0])
        w.writeheader(), w.writerows(rows), f.flush()
        text = subprocess.run([sys.executable, HERE + "/../../../../tools/ct/table.py", f.name], check=True, capture_output=True, text=True).stdout
    return text.replace("| parts ", "| ").replace("| whole ", "| ").replace("| padded ", "| ")


def page():
    cells, flags = read("cells"), read("flags")
    cells.sort(key=lambda r: CORES.index(r["processor"]))
    ours = [r for r in cells if r["lib"] != "control"]
    main = [r for r in ours if r["run"] in GROUPS and r["op"] not in OWN_CONTROLS]
    text = "# Results of the timing test\n\nWritten by [summary.py](summary.py) from [results/](results/). The tables give detection limits in cycles.\n"
    for title, runs in ("Short calls and routines", "codec routines"), ("Whole operations", "small middle large"), ("Repeated decapsulations, longer run", "repeat"), \
                       ("Granite Rapids, long inputs", "copy"), ("Zen 5, in core cycles", "cycles"), \
                       ("Zen 3, Keccak, by the constant-rate counter / in core cycles", "keccak"), ("Beside the allocator", "padded"):
        text += f"\n## {title}\n\n" + table([r for r in ours if r["run"] in runs.split()])
    text += "\n## Ranges\n\n| processor | short calls | x86-64 AES products | loads | other operations, AES | other operations, SHAKE | largest share of a whole operation |\n|---|--:|--:|--:|--:|--:|--:|\n"
    kind = lambda r: 1 if r["op"].startswith("aes_") else 0 if r["lib"] == "parts" else 2 if r["op"] == "load" else 3 if "AES" in r["set"] else 4
    short = lambda v: f"{v:.2g}" if v < 10 else f"{v:,.0f}"
    signed = lambda v: "+-"[float(v) < 0] + short(abs(float(v)))
    for core in CORES + ["all"]:
        of = [[r for r in main if core in (r["processor"], "all") and kind(r) == k] for k in range(5)]
        spans = [f"{short(min(v))} to {short(max(v))}" if (v := [float(r["limit_shift"]) for r in x]) else "" for x in of]
        text += f"| {core} | " + " | ".join(spans) + f" | {max(100 * float(r['limit_shift']) / float(r['cycles']) for x in of[2:] for r in x):.2g}% |\n"
    text += f"\nOperations by processor: {len(main)}, of which {sum(r['verdict'].startswith('pass') for r in main)} pass. Figures compared: {sum(int(r['figures']) for r in main):,}. "
    text += "Flags cleared in new processes: %d.\n" % sum(r["flag"] == "cleared" and r["run"] in GROUPS for r in flags)
    for title, planted in ("Differences", ""), ("The planted early exit", "planted"), ("Blocks without unused ends", "bare"):
        text += f"\n## {title}\n\nThe largest figure whose flag stands.\n\n| run | processor | operation | class | history | figure | cycles | in new processes |\n|---|---|---|---|---|---|--:|--:|\n"
        for r in (r for r in ours if r["run"] * (r["run"] in FAULTS) == planted):
            key = r["run"], r["processor"], f"{r['lib']}.{r['set']}.{r['op']}.{r['switch']}", "stands"
            of = [x for x in flags if (x["run"], x["processor"], x["cell"], x["flag"]) == key]
            for x in sorted(of, key=lambda x: (x["figure"] != "mean90", -abs(float(x["estimate"]))))[:1]:
                text += f"| {r['run']} | {r['processor']} | {r['set']} {r['op']} | {x['class']} | {x['history']} | {x['figure']} | {signed(x['estimate'])} | {signed(x['repeat'])} |\n"
    count = lambda rows, c, g: len({(r["set"], r["op"], r["switch"], r["counter"]) for r in rows if (r["processor"], r["run"]) == (c, g)})
    controls = [r for r in cells if r["lib"] == "control"]
    wrong = [f"{c} {g}: rows" for (c, g), n in WANTED.items() if count(ours, c, g) != n or g not in FAULTS and count(controls, c, g) != 4]
    wrong += ["rows that are not wanted"] * (len(ours) != sum(WANTED.values()))
    for r in cells:
        name = f"{r['processor']} {r['run']} {r['set']} {r['op']}"
        leak = r["run"] in FAULTS or (r["processor"], r["op"]) == ("Ice Lake", "rows_as_without_mxcsr")
        if r["run"] == "bare":
            good = (r["verdict"] == "differs") == (r["processor"] in BARE[r["op"]].split(","))
        elif r["lib"] == "padded":
            good = r["verdict"] == "pass" and float(r["limit_shift"]) < (4 if r["op"] == "before_key" else 0.5)
        elif r["lib"] == "control" and r["op"] != "clean" or leak and r["set"] != "1344-SHAKE":
            good = r["verdict"] == "differs"
        elif r["verdict"] == "differs":
            good = leak or r["op"] in DIFFER.get((r["processor"], r["counter"], r["switch"]), "").split() and r["finer_flag"] in ("", "cleared")
        else:
            good = r["verdict"] in ("pass", "pass, no late limit", "pass, shift only") and float(r["limit_shift"]) < max(3, 0.005 * float(r["cycles"]))
        wrong += [f"{name}: {r['verdict']}"] * (not good)
        wrong += [f"{name}: {x['class']} {x['estimate']}" for x in flags if not leak and x["flag"] == "stands" and x["figure"] in ("mean90", "median")
                  and (x["run"], x["processor"], x["cell"]) == (r["run"], r["processor"], f"{r['lib']}.{r['set']}.{r['op']}.{r['switch']}")
                  and abs(float(x["estimate"])) > MOST.get(r["processor"], 0) * float(r["cycles"])]
    for tool, n in TAINT.items():
        record = open(f"{HERE}/results/taint-{tool}.txt").read()
        wrong += [f"taint-{tool}.txt"] * (len(re.findall("^ok ", record, re.M)) != n or "FAIL" in record or "NOT" in record or not record.endswith("PASS\n"))
    return text, wrong


if sys.argv[1] == "--collect":
    collect(sys.argv[2:])
else:
    text, wrong = page()
    if sys.argv[1] == "--write":
        open(HERE + "/RESULTS.md", "w").write(text)
    wrong += ["README.md has other ranges"] * (text.split("## Ranges\n\n")[1].split("\n\n")[0] not in open(HERE + "/README.md").read())
    wrong += ["RESULTS.md differs"] * (open(HERE + "/RESULTS.md").read() != text)
    sys.exit("\n".join(wrong) or 0)
