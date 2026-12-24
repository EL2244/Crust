#!/usr/bin/env python3
"""Makes files from the rows of chain-sim in benchmarks/rows, or in the file that ROWS names.

    tables.py costs     writes costs.txt
    tables.py page      fills the tables of benchmarks/commonware.md
    tables.py figure    writes figures/src/chain-bytes.json
"""
import json
import os
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE.parent.parent
FILES = [Path(os.environ["ROWS"])] if "ROWS" in os.environ else sorted((NOTE / "benchmarks/rows").glob("*.jsonl"))
EVERY = [json.loads(line) for file in FILES for line in file.open()]
ROWS = [row for row in EVERY if row.get("crate") == "chain-sim" and row["setting"].get("group") not in (None, "locked")]
BASE = {"block": 100000, "regions": 1, "mbit": 1000, "cores": 2, "fault": "calm", "clock": "table"}
FORMS = {
    "BLS with seed": ("threshold-bls-seed", "off"), "BLS in turn": ("bls-threshold", "off"),
    "BLS multisignature": ("bls-aggregate", "off"), "Ed25519 lists": ("ed25519-list", "off"),
    "whole lists": ("list-certificate", "off"), "announced lists": ("list-certificate", "on"),
    "post-quantum links": ("pq-identity", "on"),
    "Freshet": ("freshet", "on"), "Freshet, f lie": ("freshet", "on"),
}


def find(form, what, **setting):
    design, relay = FORMS[form]
    spread = "on" if form.endswith("spread") else "off"
    wanted = BASE | {"relay": relay, "library": "plain", "slow-ms": 0, "spread": spread, "window": "open", "loss-ppm": 0, "idle-from-ms": 0,
                     "liars": "on" if form.endswith("lie") else "off"} | setting
    for row in EVERY if wanted.get("group") == "locked" else ROWS:
        have = {"library": wanted["library"], "slow-ms": 0, "spread": "off", "window": "open", "loss-ppm": 0, "idle-from-ms": 0,
                "liars": "off"} | row["setting"]
        calm = (have.get("group"), have.get("fault")) == ("timed", "calm")
        if calm and (have.get("warm-ms"), have.get("span-ms")) != (4000, None):  # the yardstick of the rooted signer alone
            continue
        if row["design"].endswith("-liars"):
            have["liars"] = "on"
        if row["design"].removesuffix("-liars") == design and row["what"] == what and all(have.get(k) == v for k, v in wanted.items()):
            return row


def shown(row, scale=1, digits=3):
    if row is None:
        return "-"
    value = row["value"] / scale
    if value == 0:
        return "0"
    return f"{value:,.0f}" if value >= 10 ** digits else f"{value:#.{digits}g}".rstrip(".")


def cell(form, costs, **setting):
    """The figures of one form in one setting. A dagger marks a single seed."""
    rows = [find(form, what, **setting) for what, _ in costs]
    if not any(rows):
        return ""
    mark = " †" if any(row and row.get("single") for row in rows) else ""
    return ", ".join(shown(row, scale) for row, (_, scale) in zip(rows, costs)) + mark


def ratios(form, **setting):
    rate = find(form, "block-rate", **setting)
    if rate and not find(form, "finality", **setting):
        return f"{shown(rate)} blocks per second"
    return cell(form, [(f"chain-{what}", 1) for what in ("rate", "latency", "bytes", "cpu")], **setting)


def plain(form, **setting):
    costs = [("block-rate", 1), ("finality", 1), ("chain-bytes-block", 1e3), ("chain-cpu-block", 1)]
    return cell(form, costs, **setting)


def table(head, lines):
    lines = [line for line in lines if any(line[1:])]
    return "\n".join("| " + " | ".join(line) + " |" for line in [head, ["-"] * len(head)] + lines)


def beside(forms, cells):
    """One line for each cell: the figures of BLS with its seed, and the ratios of the other forms."""
    lines = [[name, plain("BLS with seed", **cell)] + [ratios(form, **cell) for form in forms] for name, cell in cells]
    return table(["Validators", "BLS with seed"] + forms, lines)


def sizes(ns, **setting):
    return [(str(n), {"n": n} | setting) for n in ns]


def faults():
    forms = ["BLS with seed", "BLS in turn", "whole lists", "announced lists"]
    costs = [("block-rate", 1), ("longest-gap", 1e3), ("chain-bytes-block", 1e3)]
    names = {"silent-spread": "f never start, spread", "silent-row": "f never start, in a row", "stop": "f stop",
             "mute": "f never propose", "one-holder": "f withhold", "flood": "outsider floods leaders"}
    lines = [[f"{name}, {n}"] + [cell(form, costs, n=n, fault=fault) for form in forms]
             for fault, name in names.items() for n in (25, 37, 64)]
    return table(["Fault, validators"] + forms, lines)


def clocks():
    forms = ["BLS with seed", "whole lists", "announced lists", "post-quantum links"]
    lines = [[f"{n}, {clock}"] + [plain(form, n=n, clock=clock) for form in forms]
             for n in (4, 10, 25, 37) for clock in ("table", "timed", "real")]
    lines += [[f"25, one core, {clock}"] + [plain(form, n=25, clock=clock, cores=1, group="single") for form in forms]
              for clock in ("table", "timed", "real")]
    return table(["Validators, clock"] + forms, lines)


def control():
    lines = []
    for n, clock, slow in [(25, "table", 2), (25, "table", 5), (64, "table", 2), (64, "table", 5), (25, "real", 5)]:
        slowed = lambda form: ", ".join(
            f"{find(form, what, n=n, clock=clock, **{'slow-ms': slow})['value'] / find(form, what, n=n, clock=clock)['value']:.3f}"
            for what in ("block-rate", "finality")) if find(form, "block-rate", n=n, clock=clock, **{"slow-ms": slow}) else ""
        lines.append([f"{n}, {clock}, {slow} ms", slowed("BLS with seed"), slowed("announced lists")])
    return table(["Validators, clock, time added", "BLS with seed", "announced lists"], lines)


def locked():
    prepare = lambda n: next((shown(r, 1e3) for r in EVERY if r.get("crate") == "chain-locked"
                              and r["what"] == "bytes-offline" and r["setting"]["n"] == n), "-")
    faults = {"silent-spread": "f never start, spread", "silent-row": "f never start, in a row", "one-holder": "f withhold"}
    cells = sizes(ALL) + [("50, five regions", {"n": 50, "regions": 5})] + [
        (f"{n}, {name}", {"n": n, "fault": fault}) for fault, name in faults.items() for n in (25, 37)]
    forms = ["BLS with seed", "announced lists", "Freshet", "Freshet, f lie"]
    lines = [[name] + [plain(form, group="locked", clock="timed", **s) for form in forms] for name, s in cells]
    lines = [line + [prepare(s["n"])] for line, (_, s) in zip(lines, cells) if any(line[1:])]
    return table(["Validators"] + forms + ["preparation, kB"], lines)


def loss():
    """Blocks per second and ms to finality, with no loss and at two rates of loss."""
    forms, costs = ["BLS with seed", "whole lists", "announced lists"], [("block-rate", 1), ("finality", 1)]
    lines = [[f"{n}, {b // 1000} kB, {ppm / 1e4:g}%"]
             + [cell(form, costs, n=n, block=b, window=window, group="loss", **{"loss-ppm": ppm}) for form in forms]
             for b, ns, window in ((1000, (25, 37, 64), "linux"), (100000, (25, 37), "kept"))
             for n in ns for ppm in (0, 1000, 10000)]
    return table(["Validators, block, loss"] + forms, lines)


def late():
    """The height of the chain at the start, seconds until the newest block, and MB read in all and of past blocks."""
    forms = ["BLS with seed", "announced lists"]
    costs = [("join-blocks", 1), ("join-time", 1e3), ("join-bytes", 1e6), ("join-bytes-backfill", 1e6)]
    lines = [[f"{n}, {b // 1000} kB"] + [cell(form, costs, n=n, block=b, fault="late") for form in forms]
             for b in (1000, 100000) for n in (25, 37, 64)]
    return table(["Validators, block"] + forms, lines)


ALL, LISTS = (4, 10, 25, 37, 64, 100), ["whole lists", "announced lists"]
CLASSICAL = ["BLS in turn", "BLS multisignature", "Ed25519 lists"]
TABLES = {
    "large": lambda: beside(LISTS, sizes(ALL)),
    "small": lambda: beside(LISTS, sizes(ALL, block=1000)),
    "classical": lambda: beside(CLASSICAL, sizes(ALL)),
    "narrow": lambda: beside(LISTS, [(f"{n}, {b // 1000} kB", {"n": n, "block": b, "mbit": 100})
                                    for n in (25, 64) for b in (1000, 100000)]),
    "regions": lambda: beside(LISTS, [(f"50, {b // 1000} kB, {m // 1000} Gbit/s, {lib}",
                                      {"n": 50, "regions": 5, "block": b, "mbit": m, "library": lib})
                                     for b, m, lib in [(1000, 1000, "plain"), (100000, 1000, "plain"),
                                                       (1000, 10000, "plain"), (100000, 10000, "plain"),
                                                       (100000, 10000, "ml-dsa")]]),
    "machines": lambda: beside(LISTS, [(f"{n}, {c} core" + "s" * (c > 1), {"n": n, "cores": c}) for n in (25, 64) for c in (1, 2, 4)]
                               + [(f"{n}, crate ml-dsa", {"n": n, "library": "ml-dsa"}) for n in (25, 64, 100)]),
    "windows": lambda: beside(LISTS, [("25, 100 kB", {"n": 25, "window": "linux"})] + [
        (f"50, {b // 1000} kB, five regions, 10 Gbit/s",
         {"n": 50, "regions": 5, "block": b, "mbit": 10000, "window": "linux"}) for b in (1000, 100000)] + [
        ("the same, from open windows", {"n": 50, "regions": 5, "mbit": 10000, "window": "linux", "idle-from-ms": 90000})]),
    "faults": faults, "clocks": clocks, "control": control, "locked": locked,
    "loss": loss, "late": late,
}


def costs():
    value = lambda design, what, **s: next(r["value"] * 1e6 for r in ROWS if r["design"] == design
                                           and r["what"] == f"cost-{what}" and s.items() <= r["setting"].items())
    machine = next(r for r in ROWS if r["what"] == "cost-poll")
    if "run" in machine:
        machine = json.loads((NOTE / "benchmarks/runs.json").read_text())[machine["run"]]
    lines = [f"# Nanoseconds per call or per byte, on {machine['machine']['processor']}, {machine['rustc']}, "
             f"flags {machine['flags']}. tables.py writes this file from the rows of group=costs."]
    units = " ".join(f"{w} {value('commonware', w) / 1e6:.3f}" for w in ("seal", "open", "decode", "store", "relay"))
    lines.append(f"units poll {value('commonware', 'poll'):.0f} {units}")
    for library in ("ml-dsa", "plain"):
        sign = " ".join(f"{value('mldsa', 'sign', library=library, share=i):.0f}" for i in range(16))
        lines.append(f"library {library} verify {value('mldsa', 'verify', library=library):.0f} sign {sign}")
    for design, n in sorted({(r["design"], r["setting"]["n"]) for r in ROWS if r["what"] == "cost-hash"}):
        get = lambda *names: " ".join(f"{value(design, name, n=n):.0f}" for name in names)
        lines.append(f"{design} {n} hash {value(design, 'hash', n=n) / 1e6:.3f} sign {get('sign')} single {get('single')} "
                     f"votes {get('votes', 'vote')} form {get('form', 'form-vote', 'later-form', 'later-form-vote')} "
                     f"assemble {get('assemble')} certificate {get('check', 'later-check')}")
    # Forms that the benchmark runs and benchmarks/rows does not hold keep their lines from the same run.
    made = {line.split()[0] for line in lines}
    kept = [line for line in (HERE / "costs.txt").read_text().splitlines() if line.split()[0] not in made]
    lines[4:] = sorted(lines[4:] + kept, key=lambda line: (line.split()[0], int(line.split()[1])))
    (HERE / "costs.txt").write_text("\n".join(lines) + "\n")


def page():
    file = NOTE / "benchmarks/commonware.md"
    fill = lambda m: f"<!-- table {m[1]} -->\n\n{TABLES[m[1]]()}\n\n<!-- end -->"
    file.write_text(re.sub(r"<!-- table (\w+) -->.*?<!-- end -->", fill, file.read_text(), flags=re.S))


def figure():
    forms = {"lists": "whole lists", "announced": "announced lists", "ed25519": "Ed25519 lists", "bls": "BLS with seed"}
    both = lambda form, n: sum(find(form, f"chain-bytes-block-{c}", n=n)["value"] for c in ("votes", "certificates"))
    rows = [{"form": key, "n": n, "bytes": round(both(form, n)), "how": "measured"}
            for n in ALL for key, form in forms.items()]
    lines = ",\n".join(json.dumps(row, separators=(",", ":")) for row in rows)
    (NOTE / "figures/src/chain-bytes.json").write_text(f"[\n{lines}\n]\n")


{"costs": costs, "page": page, "figure": figure}[sys.argv[1]]()
