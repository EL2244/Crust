#!/usr/bin/env python3
"""Summarise the records of tools/bench.py as Markdown tables, or as JSON for plotting."""
import argparse
import collections
import json
import lzma
from statistics import mean, median

CASE_COLUMNS = ["backend", "t-of-n", "security", "set", "protocol", "network", "batch", "round price"]


def total(costs, field):
    return sum(cost[field] for cost in costs)


def in_protocol(cost):
    return cost["stage"] != "connect"


def per_party(record, field, wanted=in_protocol):
    return [total(filter(wanted, report["costs"]), field) for report in record["reports"]]


def spread(values):
    values = list(values)
    return {"median": median(values), "mean": mean(values), "min": min(values), "max": max(values)}


def statistics(records):
    """The spread over sessions of each cost, taken at the party where it is highest."""
    def highest(field, wanted=in_protocol):
        return spread(max(per_party(record, field, wanted)) for record in records)

    return {
        "runs": len(records),
        **{field: highest(field) for field in ("wall", "cpu", "sent", "rounds")},
        "mean_sent": spread(mean(per_party(record, "sent")) for record in records),
        "connect_wall": highest("wall", lambda cost: cost["stage"] == "connect"),
        "setup_wall": highest("wall", lambda cost: cost["stage"] == "setup"),
        "store_wall": highest("wall", lambda cost: cost["stage"] == "store"),
        "memory": max(report["peak_memory"] for record in records for report in record["reports"]),
    }


def breakdown(records):
    """The median over sessions of each stage and activity, averaged over the parties."""
    def label(cost):
        return cost["stage"], cost["activity"]

    def typical(field, key):
        return median(mean(per_party(record, field, lambda cost: label(cost) == key)) for record in records)

    keys = dict.fromkeys(label(cost) for report in reversed(records[0]["reports"])
                         for cost in filter(in_protocol, report["costs"]))
    return [{"stage": key[0], "activity": key[1], **{f: typical(f, key) for f in ("wall", "cpu", "sent", "rounds")}}
            for key in keys]


def summarise_case(records):
    keygen, presign, sign = ([r for r in records if r["command"] == c] for c in ("keygen", "presign", "sign"))
    if records[0]["case"]["protocol"] == "v3":  # The session of the MPC is itself the online signing.
        presign = sign = [record for record in records if record["command"] == "sign-v3"]
    cold = [record for record in presign if record["session"] == 0]
    warm = [record for record in presign if record["session"] > 0] or cold
    launches = [record["launch"] for record in cold]
    counted = [launch for launch in launches if "bytes" in launch["kernel"]]
    return {
        "case": records[0]["case"],
        "build": records[0]["build"],
        "keygen": statistics(keygen),
        "presign": statistics(warm),
        "presign_cold": statistics(cold),
        "breakdown": breakdown(warm),
        "sign": statistics(warm if sign is presign else sign),
        "sign_command_wall": spread(record["launch"]["kernel"]["elapsed"] for record in sign),
        "signature_bytes": spread(record["signature_bytes"] for record in sign),
        "presignature_bytes": sign[0].get("presignature_bytes"),
        "verified": len(sign),
        "verified_independently": total(sign, "verified_independently"),
        "foreign_cores": max(launch["kernel"]["foreign_cores"] for launch in launches),
        "stolen_cores": max(launch["kernel"]["stolen_cores"] for launch in launches),
        "kernel_cpu_ratio": max(launch["kernel"]["cpu"] / launch["metered"]["cpu"] for launch in launches),
        "kernel_bytes_ratio": max((c["kernel"]["bytes"] / c["metered"]["bytes"] for c in counted), default=None),
    }


def summarise(records):
    """One summary per case and build, so that runs of different code are never pooled."""
    groups = collections.defaultdict(list)
    for record in records:
        groups[json.dumps([record["case"], record["build"]])].append(record)
    return [summarise_case(group) for group in groups.values()]


def scaled(value, units):
    """Formats a number or a spread to three digits, in the largest unit that fits."""
    middle = value["median"] if isinstance(value, dict) else value
    size, unit = next((u for u in units if middle >= 0.9995 * u[0]), units[-1])

    def digits(x):
        return f"{x / size:.0f}" if x >= 100 * size else f"{x / size:#.3g}".rstrip(".") if x >= size else f"{x / size:.2f}"

    if isinstance(value, dict) and digits(value["min"]) != digits(value["max"]):
        return f"{digits(middle)} {unit} ({digits(value['min'])}-{digits(value['max'])})"
    return f"{digits(middle)} {unit}"


def seconds(value):
    return scaled(value, [(1, "s"), (1e-3, "ms")])


def size(value):
    return scaled(value, [(1e9, "GB"), (1e6, "MB"), (1e3, "kB")])


def table(title, columns, rows):
    rows = [columns, *([str(cell) for cell in row] for row in rows)]
    widths = [max(len(row[i]) for row in rows) for i in range(len(columns))]
    rows.insert(1, ["-" * width for width in widths])
    lines = ("| " + " | ".join(cell.ljust(width) for cell, width in zip(row, widths)) + " |" for row in rows)
    return f"## {title}\n\n" + "\n".join(lines) + "\n"


def case_cells(summary):
    case = summary["case"]
    helpers = case.get("helpers", 0)
    group = f"{case['threshold']}-of-{case['parties'] - helpers}" + (f"+{helpers}" if helpers else "")
    return [case["backend"], group, case["security"], case["params"],
            case["protocol"], case["network"], str(case["batch"]), case.get("round_price", "default")]


def cost_columns(command):
    return {
        "wall": lambda s: seconds(s[command]["wall"]),
        "CPU": lambda s: seconds(s[command]["cpu"]),
        "sent": lambda s: size(s[command]["sent"]["median"]),
        "rounds": lambda s: f"{s[command]['rounds']['median']:.0f}",
        "runs": lambda s: s[command]["runs"],
    }


def channel_setup(summary):
    """The emulator does not delay the handshake, so its time means something only on loopback."""
    if summary["case"]["network"] != "loopback":
        return "not emulated"
    return seconds(summary["presign"]["connect_wall"]["median"])


def is_v3(summary):
    return summary["case"]["protocol"] == "v3"


TABLES = {
    "Presigning, per session": cost_columns("presign") | {
        "memory": lambda s: size(s["presign"]["memory"]),
        "cold wall": lambda s: seconds(s["presign_cold"]["wall"]["median"]),
        "stored per presignature": lambda s: size(s["presignature_bytes"]) if s["presignature_bytes"] else "unknown",
        "wall per presignature": lambda s: seconds(s["presign"]["wall"]["median"] / s["case"]["batch"]),
    },
    "Online signing": cost_columns("sign") | {
        "mean wall": lambda s: seconds(s["sign"]["wall"]["mean"]),
        "disk wall": lambda s: seconds(s["sign"]["store_wall"]["median"]),
        "whole command": lambda s: "not measured" if is_v3(s) else seconds(s["sign_command_wall"]["median"]),
        "signature bytes": lambda s: "-".join(dict.fromkeys(str(s["signature_bytes"][k]) for k in ("min", "max"))),
    },
    "Key generation": cost_columns("keygen"),
    "Setup of a presigning session": {
        "channels (not in its total)": channel_setup,
        "backend (in its total)": lambda s: seconds(s["presign"]["setup_wall"]["median"]),
    },
    "Checks on the measurements": {
        "binary": lambda s: s["build"]["binary_sha256"][:8],
        "cores per party": lambda s: f"{s['build']['cores_per_party']:.2g}",
        "verified (by Python)": lambda s: f"{s['verified']} ({s['verified_independently']})",
        "kernel/metered bytes": lambda s: f"{s['kernel_bytes_ratio']:.3f}" if s["kernel_bytes_ratio"] else "unknown",
        "kernel/metered CPU": lambda s: f"{s['kernel_cpu_ratio']:.2f}",
        "other busy cores": lambda s: f"{s['foreign_cores']:.1f}",
        "stolen cores": lambda s: f"{s['stolen_cores']:.2f}",
    },
}


def render(records, with_breakdown):
    summaries = summarise(records)
    cells = [case_cells(summary) for summary in summaries]
    varying = [i for i in range(len(CASE_COLUMNS)) if len({row[i] for row in cells}) > 1]
    fixed = ", ".join(f"{name} {cells[0][i]}" for i, name in enumerate(CASE_COLUMNS) if i not in varying)
    parts = ["Median (minimum-maximum) over runs, at the party where each cost is highest. Rounds are one-way flights.\n"]
    if fixed:
        parts.append(f"All rows: {fixed}.\n")
    for title, columns in TABLES.items():
        rows = [[row[i] for i in varying] + [cell(s) for cell in columns.values()] for s, row in zip(summaries, cells)
                if not (is_v3(s) and title.startswith("Presigning"))]
        parts.append(table(title, [CASE_COLUMNS[i] for i in varying] + list(columns), rows))
    for summary, row in zip(summaries, cells) if with_breakdown else ():
        rows = [[c["stage"], c["activity"], seconds(c["wall"]), seconds(c["cpu"]), size(c["sent"]), f"{c['rounds']:.0f}"]
                for c in summary["breakdown"]]
        parts.append(table("Stages, averaged over parties: " + ", ".join(row),
                           ["stage", "activity", "wall", "CPU", "sent", "rounds"], rows))
    return "\n".join(parts)


def read(path):
    """The records in a file, plain or compressed by xz."""
    with lzma.open(path, "rt") if str(path).endswith(".xz") else open(path) as lines:
        return [json.loads(line) for line in lines]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="+", help="output files of bench.py, plain or compressed by xz")
    parser.add_argument("--breakdown", action="store_true", help="add the costs of each stage")
    parser.add_argument("--json", action="store_true", help="print the summaries as JSON")
    options = parser.parse_args()
    records = [record for name in options.files for record in read(name)]
    print(json.dumps(summarise(records), indent=1) if options.json else render(records, options.breakdown))


if __name__ == "__main__":
    main()
