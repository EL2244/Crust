#!/usr/bin/env python3
"""summary.py [--check]: writes RESULTS.md from the files in raw/, or compares it with them."""
import collections
import pathlib
import re
import statistics
import sys

HERE = pathlib.Path(__file__).resolve().parent
CORES = {"zen3": "Zen 3", "zen4": "Zen 4"}
INTEL = "cascade-lake ice-lake sapphire-rapids emerald-rapids granite-rapids".split()
OPERATIONS = "keygen", "encaps", "decaps"


def raw(name):
    return (HERE / "raw" / f"{name}.txt").read_text()


def span(values, form="{}"):
    low, high = form.format(min(values)), form.format(max(values))
    return low if low == high else f"{low} to {high}"


def table(head, rows):
    return "\n".join("| " + " | ".join(map(str, row)) + " |" for row in [head, ["---"] * len(head), *rows])


def forms():
    rows = []
    for core, name in CORES.items():
        groups = collections.defaultdict(list)
        for line in raw(f"{core}-forms").splitlines()[1:]:
            form, use, numbers = line[6:26].strip(), line[27:42].strip(), line[42:].split()
            ticks, t = list(map(float, numbers[:8])), float(numbers[-1])
            if line.startswith("apart"):
                group = "all forms"
            elif use in ("jump", "return", "call"):
                group = "all forms, used by a jump, return or call"
            else:
                group = form.upper() if form in ("mov", "add") else "fence" if "lfence" in form else "vector register"
            groups[line[:5], group].append(([b - a for a, b in zip(ticks, ticks[4:])], t))
        for group, cases in groups.items():
            rows.append([name, *group, len(cases), span([d for c in cases for d in c[0]], "{:.2f}"), span([c[1] for c in cases])])
    return table(["", "mode", "pointer loaded by", "cases", "ticks added by a word at which an access crosses a line", "t"], rows)


def sweeps(name):
    """For each operation: hits, placements tested and tried, errors, and the spread and median at each hit."""
    found = collections.defaultdict(lambda: [0, 0, 0, [], []])
    again = []
    for line in [*raw(name).splitlines(), ""]:
        window = re.search(r"z +(\S+) median (\d+) error (\d+) means (.*)", line)
        if again and not line.startswith("again"):
            z, median, _, means = min(again, key=lambda w: int(w[2]))
            means, again = list(map(int, means.split())), []
            now[4] += [(max(means) - min(means), int(median))] * (float(z) > 4.5)
        if start := re.match(r"FrodoKEM-\S+ (\w+) \w+: stack", line):
            now = found[start[1]]
        elif end := re.search(r"(\d+) hits in (\d+) tested of (\d+)", line):
            now[:3] = [a + int(b) for a, b in zip(now, end.groups())]
        elif window and line.startswith("again"):
            again.append(window.groups())
        elif window and not line.startswith("apart"):
            now[3].append(int(window[3]))
    assert all(s[0] == len(s[4]) for s in found.values()), name
    return found


def placed():
    rows, sums, widest = [], collections.defaultdict(lambda: [0, 0]), []
    for path in sorted((HERE / "raw").glob("zen?-*-640-*.txt")):
        core, build, _, _, *mode = path.stem.split("-")
        found = sweeps(path.stem)
        cells = [f"{found[o][0]} of {found[o][1]} ({found[o][2]})" if o in found else "" for o in OPERATIONS]
        errors = [statistics.median_high(s[3]) for s in found.values() if s[3]]
        rows.append([f"[{path.stem}](raw/{path.name})", *cells, span(errors)])
        key = f"{build}, {mode[0] if mode else 'stack'}"
        sums[key] = [total + sum(s[i] for s in found.values()) for i, total in enumerate(sums[key])]
        widest += [(*hit, CORES[core], o) for o, s in found.items() for hit in s[4]]
    head = ["file", *OPERATIONS, "median error of a mean, ticks"]
    spread, median, core, operation = max(widest)
    return "\n\n".join([
        "Hits of placements tested (placements tried).", table(head, rows),
        table(["build, mode", "hits, both cores"], [[key, f"{a} of {b}"] for key, (a, b) in sums.items()]),
        f"Widest spread of the means at a hit, in the longer run: {spread} ticks in {median} ({core}, {operation}).",
    ])  # fmt: skip


def counts():
    rows = []
    for run in re.split(r"^# (?=AMD)", raw("count"), flags=re.M)[1:]:
        core = "Zen 3" if run.startswith(("AMD EPYC 7R13", "AMD EPYC 7R43")) else "Zen 4"
        flags = run.splitlines()[1].partition("fastfrodo_bench")[2].strip()
        lines = re.findall(r"^(\w+), \S+ (\w+): (\d+), (\d+);", run, re.M)
        for hidden in dict.fromkeys(line[0] for line in lines):
            mine = [line for line in lines if line[0] == hidden]
            rows.append([
                core + ", AVX-512 hidden" * (hidden != "none"), f"`{flags}`" if flags else "release",
                span([int(n) for _, o, n, _ in mine if o in OPERATIONS]),
                span([int(n) for _, o, n, _ in mine if o not in OPERATIONS]), max(int(line[3]) for line in mine),
            ])  # fmt: skip
    return table(["", "build", "keygen, encaps, decaps", "loading a key", "most for one load"], rows)


def cost():
    def runs(name):
        for run in re.split(r"^# (?=AMD|Intel)", raw(f"cost-{name}"), flags=re.M)[1:]:
            yield {
                line[:28].strip(): {form: float(x) for form, x in re.findall(r"(\w+) +([-+\d.]+)", line[28:])}
                for line in run.splitlines() if " plain " in line[28:36]
            }  # fmt: skip

    zen5 = list(runs("zen5"))
    columns = {"Zen 3": list(runs("zen3")), "Zen 4": list(runs("zen4")), "Zen 5": zen5[:1], "Zen 5, second run": zen5[1:]}
    columns["Intel, five cores"] = [run for name in INTEL for run in runs(name)]
    rows = [
        [form, *(span([x[form] for run in c for o, x in run.items() if "Frodo" in o], "{:.1f}") for c in columns.values())]
        for form in ("rule", "fenced", "lvi")
    ]
    rows.append(["fenced, scalar permutation alone",
                 *(span([x["fenced"] for run in c for o, x in run.items() if "scalar" in o], "{:.0f}") for c in columns.values())])  # fmt: skip
    decaps = [run["FrodoKEM-976-AES decaps"] for run in zen5]
    times = [x["plain"] * (1 + x["rule"] / 100) for x in decaps]
    copies = collections.defaultdict(list)
    for form, time in re.findall(r"^ +\d+ (plain|rule) (\d+)$", raw("cost-zen5"), re.M):
        copies[form].append(int(time))
    return "\n\n".join([
        "Difference from `plain` in percent, least and greatest over the 18 operations.", table(["", *columns], rows),
        f"Decapsulation at 976-AES on Zen 5, `rule`: {decaps[0]['rule']:.1f}% over `plain` in the first run and"
        f" {decaps[1]['rule']:.1f}% in the second, or {times[0]:.1f} and {times[1]:.1f} thousand cycles,"
        f" {100 * (times[1] / times[0] - 1):.1f}% apart. Over 150 copies of each file: `plain` {span(copies['plain'])},"
        f" `rule` {span(copies['rule'])}.",
    ])  # fmt: skip


text = "\n\n".join([
    "# Results", "Written by [summary.py](summary.py) from [raw/](raw/). [README.md](README.md) explains the tests.",
    "## Single loads", forms(), "## Whole operations at chosen placements", placed(),
    "## Executions of listed loads in the compiled Rust", counts(), "## Cost", cost(),
]) + "\n"  # fmt: skip
if sys.argv[1:] == ["--check"]:
    sys.exit(0 if (HERE / "RESULTS.md").read_text() == text else "RESULTS.md differs from raw/")
(HERE / "RESULTS.md").write_text(text)
