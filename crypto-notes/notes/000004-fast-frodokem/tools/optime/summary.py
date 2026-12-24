#!/usr/bin/env python3
"""summary.py [--forms] raw/*.txt: the spreads in cycles, for each processor and class of form (or each form).
summary.py --write | --check: writes RESULTS.md from raw/, or compares it.

A cell is one loop. It repeats in a setting if the two halves of the rounds correlate by more than 0.5.
"""
import collections
import pathlib
import statistics
import sys

HERE = pathlib.Path(__file__).parent
CONTROLS = ("div", "vdivpd", "fdiv", "planted")
ONE, EIGHT, LOAD = "one multiplication", "eight multiplications", "load or rotation"
DEFAULT, GUARD = 0, 1


def kind(form):
    return form if form in CONTROLS else EIGHT if "-x8" in form else LOAD if "ro" in form else ONE


def read(paths):
    """(processor, form, shape, padding, settings); a setting is cycles, spread, correlation, and the last two
    for the product patterns."""
    for path in paths:
        for line in open(path):
            if not line.startswith("#"):
                name, *settings, _ = line.split("|")
                yield pathlib.Path(path).stem, *name.split(), [[float(x) for x in s.split()] for s in settings]


def setting(cells, at=1):
    spreads = [c[at] for c in cells]
    repeats = [c[at] for c in cells if c[at + 1] > 0.5]
    text = f"{statistics.median(spreads):.3f}, {max(spreads):.3f} | {len(repeats)}"
    return text + (f": {min(repeats):.3f} to {max(repeats):.3f}" if repeats else "")


def head(*names):
    return ["| " + " | ".join(names) + " |", "|---" * len(names) + "|"]


def table(cells, name_of):
    rows = collections.defaultdict(list)
    for cpu, form, *_, settings in cells:
        rows[cpu, form in CONTROLS, name_of(form)].append(settings)
    pairs = ((f"{s}: median, largest", "repeat") for s in ("Default", "Guard", "Same operands"))
    out = head("Processor", "Forms", "Cells", *(x for pair in pairs for x in pair))
    for (cpu, _, name), group in sorted(rows.items(), key=lambda row: row[0][:2]):
        out.append(f"| {cpu} | {name} | {len(group)} | " + " | ".join(setting(s) for s in zip(*group)) + " |")
    return out


def results():
    cells = list(read(sorted(HERE.glob("raw/*.txt"))))
    arm = lambda c: c[0].startswith("graviton")
    out = ["# Results", "", "Written by `summary.py --write` from [raw/](raw/). Spreads are in cycles for one unit."]
    out += ["", "## Multiplications on Ice Lake", ""]
    out += head("Form", "Default: median, largest", "repeat", "Product patterns: median, largest", "repeat",
                "Guard: median, largest", "repeat")
    ice = [c for c in cells if c[0] == "ice-lake" and kind(c[1]) in (ONE, EIGHT)]
    for form in sorted({c[1] for c in ice}):
        default, guard, _ = zip(*(c[4] for c in ice if c[1] == form))
        out.append(f"| {form} | {setting(default)} | {setting(default, 3)} | {setting(guard)} |")
    out += ["", "## Spreads under the guard", ""]
    out += head("Loops", "Cells", "At most 0.01", "At most 0.03", "Largest")
    for name, keep in (
        ("one multiplication, x86-64", lambda c: not arm(c) and kind(c[1]) == ONE),
        ("eight multiplications, Intel", lambda c: not arm(c) and "zen" not in c[0] and kind(c[1]) == EIGHT),
        ("eight multiplications, Zen 3 and 4", lambda c: c[0] in ("zen3", "zen4") and kind(c[1]) == EIGHT),
        ("eight multiplications, Zen 5", lambda c: c[0] == "zen5" and kind(c[1]) == EIGHT),
        ("RORX, VPBROADCASTD, VPBROADCASTQ", lambda c: c[1].startswith(("rorx", "vpbroadcast"))),
        ("MLA and SDOT, one and eight", lambda c: arm(c) and kind(c[1]) in (ONE, EIGHT)),
    ):
        spreads = [c[4][GUARD][1] for c in cells if keep(c)]
        share = lambda bound: f"{sum(s <= bound for s in spreads) / len(spreads):.0%}"
        out.append(f"| {name} | {len(spreads)} | {share(0.01)} | {share(0.03)} | {max(spreads):.3f} |")
    out += ["", "## Other loops that repeat", ""]
    out += ["All settings, without the controls and the multiplications on Ice Lake in the default mode.", ""]
    out += head("Processor", "Loop", "Setting", "Patterns", "Spread", "Correlation")
    for c in cells:
        for i, name in enumerate(("default", "guard", "same operands")):
            for at, patterns in ((1, "all"), (3, "product")):
                spread, correlation = c[4][i][at : at + 2]
                if kind(c[1]) not in CONTROLS and correlation > 0.5 and not (c in ice and i == DEFAULT):
                    out.append(f"| {c[0]} | {' '.join(c[1:4])} | {name} | {patterns} | {spread:.3f} | {correlation:.2f} |")
    out += ["", "## All processors", ""] + table(cells, kind)
    return "\n".join(out) + "\n"


if sys.argv[1:] == ["--write"]:
    (HERE / "RESULTS.md").write_text(results())
elif sys.argv[1:] == ["--check"]:
    sys.exit((HERE / "RESULTS.md").read_text() != results() and "RESULTS.md differs from raw/")
else:
    paths = [a for a in sys.argv[1:] if a != "--forms"]
    print(*table(read(paths), (lambda form: form) if "--forms" in sys.argv else kind), sep="\n")
