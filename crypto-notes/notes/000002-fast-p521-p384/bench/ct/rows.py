#!/usr/bin/env python3
"""rows.py LAYOUT [COLUMN=VALUE]... SOURCE...: the rows of a file of results/ from the outputs of runs, on standard output.

COLUMN=VALUE sets a column that a run does not record (processor, host, run, level, records) or names it otherwise.
head=no leaves out the line of column names, so that several calls fill one file.

  layout                                        sources
  small, go, controls, whole-machines, clocks   folders of narrow.sh
  flags                                         the same
  stale                                         the files NAME.txt of many.sh; wide counts the processes whose deviation among inputs is over twice the median
  trained                                       outputs of sweep.sh; keeps offset 0 and the rows with a difference over 0.1 and 3 errors
"""
import csv, gzip, os, re, sys
import classes

COLUMNS = {
    "small": "processor host compiler setting field routine curve operation switch processes cycles verdict limit_shift limit_scatter finer finer_limit note",
    "go": "processor host field level curve operation switch cycles verdict limit_shift finer finer_limit note",
    "controls": "processor host control run verdict cycles processes limit_shift largest",
    "whole-machines": "processor backend curve operation switch run verdict limit_shift limit_scatter finer finer_limit cycles note",
    "clocks": "processor backend curve operation switch run verdict limit_shift limit_scatter finer finer_limit cycles processes calls note",
    "flags": "machine switch cell cls history state figure estimate error z processes flag repeat repeat_error note",
    "stale": "processor build backend curve op switch processes differ limit z median_process largest_process wide follow smallest median largest",
    "trained": "backend curve operation ssbd offset random runs8 runs8_error runs13 runs13_error sparse sparse_error",
}
LINE = re.compile(r"(\S+) (P-\d+) (\w+) ([^:\n]*): (\d+) processes; inputs differ by (\S+) cycles \(limit (\S+); z (\S+)\); deviation by process (.*)")
short = lambda v: "" if v in ("inf", "nan", "") else f"{float(v):.2g}" if float(v) < 100 else f"{float(v):.0f}"


def series(path):
    for adapter, curve, op, options, processes, differ, limit, z, each in LINE.findall(open(path).read()):
        options, each = options.split(), sorted(map(float, each.split()))
        yield dict(backend=adapter.replace(".so:", "-") if ":" in adapter else "go-" + adapter.replace("go", "portable"), curve=curve, op=op, processes=processes,
                   differ=differ, limit=limit, z=z, switch="SSBD" if "-b" in options else "SSBD by AroundSecrets" if "-h" in options else "none",
                   median_process=each[len(each) // 2], largest_process=each[-1], wide=sum(e > 2 * each[len(each) // 2] for e in each))


def cells(folder, layout):
    finer = {(s["curve"], s["op"]): s for s in series(folder + "/finer.txt")} if os.path.exists(folder + "/finer.txt") else {}
    for c in csv.DictReader(open(folder + "/cells.csv")):
        part, go = c["lib"].split("-"), "cpu" in c  # run.py of this folder names the columns otherwise than the shared one
        if go:
            f = finer.get((c["set"], c["op"]))
            c.update(processor=c["cpu"], switch="SSBD" if c["ssbd"] == "1" else "none", limit_shift=c["limit_shift_quiet"], limit_scatter=c["limit_scatter_quiet"],
                     finer=f["differ"] if f else "", finer_limit=f["limit"] if f else "", finer_flag="once" if f and float(f["z"]) > 4.5 else "")
        three = lambda v: "" if v in ("", "nan") else f"{float(v):.3f}"
        row = dict(c, backend=c["lib"].replace("go-go", "go-portable"), curve=c["set"], operation=c["op"], control=c["op"], run=1, level="default",
                   verdict=c["verdict"].replace(", no finer test", ""), cycles=round(float(c["cycles"])), limit_shift=short(c["limit_shift"]), limit_scatter=short(c["limit_scatter"]),
                   finer=three(c["finer"]), finer_limit=three(c["finer_limit"]), field=part[-1].replace("go", "portable"), compiler=part[0],
                   note="; ".join(x for x in (c["largest"], c["finer_flag"] and "finer test flagged, " + c["finer_flag"]) if x))
        if layout == "small":
            laid = classes.read(open(folder + "/layout").read())
            row.update(setting=part[1], field=laid[c["set"]][6], routine=classes.routine(c["set"], c["op"], laid).strip("-"))
        yield dict(row, limit_shift=f"{float(c['limit_shift']):.3g}") if layout == "controls" else row


def flags(folder, level):
    for r in csv.DictReader(gzip.open(folder + "/figures.csv.gz", "rt")):
        if r["flag"] and not r["cell"].startswith(("control", "go-control")):
            yield dict(r, cell=r["cell"].replace(".", level + ".", 1), switch="SSBD" if r["cell"].lower().endswith(".ssbd") else "none")


def stale(path):
    name = os.path.basename(path).removesuffix(".txt") + ".npy"
    _, _, follow, *steps = next(l.split() for l in open(os.path.dirname(path) + "/stale.txt") if l.split()[0] == name)
    steps = sorted(steps, key=float)
    for s in series(path):
        yield dict(s, build="without the 64 stores" if name.startswith("no-drain") else "key first" if name.startswith("key-first") else "without the rule" if name.startswith("no-rule") else "unchanged", follow=follow, **dict(zip(("smallest", "median", "largest"), (steps[0], steps[len(steps) // 2], steps[-1]) if steps else ())))


def trained(path):
    for r in csv.reader(open(path)):
        if r[4] != "offset" and (r[4] in ("0", "-1") or any(abs(float(r[i])) > max(0.1, 3 * max(float(r[i + 1]), 0.02)) for i in (6, 8, 10))):
            yield dict(zip(COLUMNS["trained"].split(), r))


if __name__ == "__main__":
    layout = sys.argv[1]
    given = dict(a.split("=", 1) for a in sys.argv[2:] if re.match(r"[a-z_]+=", a))
    read = {"flags": lambda s: flags(s, "-v3" * (given.get("level") == "v3")), "stale": stale, "trained": trained}.get(layout, lambda s: cells(s, layout))
    out = csv.DictWriter(sys.stdout, COLUMNS[layout].split(), extrasaction="ignore", lineterminator="\n")
    if given.get("head") != "no":
        out.writeheader()
    rows = [{**r, **given} for s in sys.argv[2:] if not re.match(r"[a-z_]+=", s) for r in read(s)]
    if layout == "trained":
        rows.sort(key=lambda r: (r["ssbd"], r["backend"], r["curve"], r["operation"], int(r["offset"])))
    out.writerows(rows)
