#!/usr/bin/env python3
"""Write docs/results.md, and the paper's measured tables and numbers.tex.

    tools/report.py [RUN...]

Each RUN is a directory that scripts/reproduce.sh full wrote, with its records plain or compressed
by xz. The runs are pooled, and default to the directories results/run-*.
"""
import collections
import json
import os
import re
import sys
from math import floor, log2
from pathlib import Path
from statistics import median

import tables
from tables import seconds, size

ROOT = Path(__file__).resolve().parent.parent
TEX = ROOT.parent / "tex"
RUNS = []  # Filled by main.
DEFAULT = dict(backend="rep3", threshold=2, parties=3, security="malicious-128", params="EM-128f",
               protocol="two-round", batch=1, round_price="default", helpers=0)


def load(pattern, runs=RUNS):
    records = []
    for run in runs:
        packed = {path.with_suffix(""): path for path in run.glob(pattern + ".xz")}
        plain = {path: path for path in run.glob(pattern)}
        if packed.keys() & plain.keys():
            sys.exit(f"{run} holds the same records both plain and compressed")
        for _, path in sorted((packed | plain).items(), reverse=True):
            records += tables.read(path)
    return records


def summaries(runs=RUNS):
    """The summary of each case on each network, in the order of first appearance."""
    found = collections.defaultdict(dict)
    for summary in tables.summarise(load("*.jsonl", runs)):
        case = dict(summary["case"])
        network = case.pop("network")
        assert network not in found[key(**case)], "one case was measured with two builds"
        found[key(**case)][network] = summary
    return found


def key(**options):
    return tuple((DEFAULT | options)[name] for name in DEFAULT)


def group(backend, threshold, holders, helpers=0, **options):
    return key(backend=backend, threshold=threshold, parties=holders + helpers, helpers=helpers, **options)


def name(case):
    c = dict(zip(DEFAULT, case))
    helpers = f"+{c['helpers']}" if c["helpers"] else ""
    parts = [f"{c['backend']} {c['threshold']}-of-{c['parties'] - c['helpers']}{helpers}"]
    labels = dict(params="{}", protocol="{}", security="{}", round_price="price {}", batch="batch {}")
    return ", ".join(parts + [text.format(c[o]) for o, text in labels.items() if c[o] != DEFAULT[o]])


PRICES = ["0", "4096", "200000", "high", "1048576"]
SETS = ["128f", "EM-128s", "128s"]
GROUPS = [group("rep3", 2, 2, 1), *(group("shamir", t, n) for t, n in [(2, 4), (3, 5), (3, 7), (5, 9), (11, 21)])]
SKETCH = key(protocol="two-round+sketch")
PRESIGN = [key(), SKETCH, *(key(round_price=p) for p in PRICES), key(security="semi-honest"),
            key(security="semi-honest", round_price="0"), key(batch=16), *(key(params=p) for p in SETS),
            key(params="EM-128s", protocol="two-round+sketch"), *GROUPS, group("shamir", 11, 21, round_price="0")]
DIRECT = [key(protocol="v3"), key(protocol="v3", round_price="high")]


def digits(x, count=2):
    """Rounds to a number of significant digits, but never within the integer part."""
    return f"{x:.0f}" if float(f"{x:.{count}g}") >= 10 ** (count - 1) else f"{x:#.{count}g}"


def tex_time(x):
    return rf"{digits(x)}\,s" if x >= 0.0995 else rf"{digits(1e3 * x)}\,ms"


def tex_size(x):
    scale, unit = next(u for u in [(1e9, "GB"), (1e6, "MB"), (1e3, "kB")] if x >= 0.9995 * u[0])
    return rf"{digits(x / scale)}\,{unit}"


def markdown(columns, rows):
    lines = [columns, ["---"] * len(columns), *rows]
    return "\n".join("| " + " | ".join(map(str, line)) + " |" for line in lines) + "\n"


def tabular(layout, head, rows):
    body = "".join(row + "\n" if isinstance(row, str) else " & ".join(map(str, row)) + "\\\\\n" for row in rows)
    return f"\\begin{{tabular}}{{@{{}}{layout}@{{}}}}\\toprule\n{head}\\midrule\n{body}\\bottomrule\\end{{tabular}}\n"


def case_table(found, cases, command, networks, extra=()):
    def wall(case, network):
        costs = found[case].get(network, {}).get(command)
        return f"{seconds(costs['wall'])} [{costs['runs']}]" if costs else ""

    cells = {
        "cold LAN": lambda s: seconds(s["presign_cold"]["wall"]["median"]),
        "memory": lambda s: size(s["presign"]["memory"]),
        "stored": lambda s: size(s["presignature_bytes"]),
    }
    rows = []
    for case in cases:
        lan = found[case]["lan"]
        costs = lan[command]
        rows.append([name(case), size(costs["sent"]["median"]), f"{costs['rounds']['median']:.0f}",
                     seconds(costs["cpu"]["median"]), *(wall(case, n) for n in networks), *(cells[e](lan) for e in extra)])
    titles = dict(loopback="loopback", lan="LAN", wan="WAN")
    return markdown(["case", "sent", "rounds", "CPU", *(titles[n] for n in networks), *extra], rows)


def online_bytes(found):
    """What a signer sends in its two messages, without their record headers and tags of 24 bytes."""
    return tex_size(found[key()]["lan"]["sign"]["sent"]["median"] - 2 * 24)


def parts(summary, label):
    """The breakdown of a presignature, added up by label."""
    sums = collections.defaultdict(collections.Counter)
    for cost in summary["breakdown"]:
        sums[label(cost)].update({field: cost[field] for field in ("cpu", "sent", "rounds")})
    return sums


def parts_table(sums):
    rows = [[part, seconds(c["cpu"]), size(c["sent"]), f"{c['rounds']:.0f}"] for part, c in sums.items()]
    return markdown(["part", "CPU", "sent", "rounds"], rows)


def check_apart(cost):
    return "check" if cost["activity"] == "check" else cost["stage"]


def single_signer():
    """The median signing and verifying times of each process, by set and variant."""
    found = collections.defaultdict(list)
    for run in RUNS:
        for row in re.findall(r"^\| (\S+) \| (v3|prime) \| (\d+) \| (\d+) \| (\S+) .*?\| \S+ \| (\S+) ",
                              (run / "single-signer.md").read_text(), re.M):
            found[row[:4]].append(tuple(map(float, row[4:])))
    return found


def pooled_service():
    """One record per case, with the waves and latencies of all runs, and the median of other quantities."""
    groups = collections.defaultdict(list)
    for record in load("service*.records"):
        groups[json.dumps([record["case"], record["refills"], record["build"]])].append(record)
    for records in groups.values():
        refill = {field: median(r["refill"][field] for r in records) for field in records[0]["refill"] if field != "waves"}
        refill["waves"] = [wave for r in records for wave in r["refill"]["waves"]]
        signing = {scenario: {field: sum((r["signing"][scenario][field] for r in records), type(value)())
                              for field, value in first.items()} for scenario, first in records[0]["signing"].items()}
        yield records[0] | {"refill": refill, "signing": signing}


def percentile(values, fraction):
    return sorted(values)[-(int((1 - fraction) * len(values) + 1e-9) + 1)]


def lifecycle():
    steps = collections.defaultdict(list)
    for record in load("lifecycle*.records"):
        steps[record["step"], record["network"]].append(record)
    return steps


def pooled_keygen(network):
    """Over all 2-of-3 series that differ only in what follows key generation."""
    free = ("network", "protocol", "round_price", "batch")
    same = lambda case: all(case[o] == DEFAULT[o] for o in DEFAULT if o not in free) and case["network"] == network
    records = [r for r in load("*.jsonl") if r["command"] == "keygen" and same(r["case"])]
    return tables.statistics(records)["wall"]["median"]


def largest_difference():
    """The largest relative difference between two runs' medians of a session's time, and its case."""
    per_run = [summaries([run]) for run in RUNS]
    rows = [{(case, network) for case, networks in found.items() for network in networks} for found in per_run]
    if any(found != rows[0] for found in rows):
        sys.exit("the runs measured different cases")
    gaps = []
    for case, networks in per_run[0].items():
        for network in networks:
            walls = [found[case][network]["presign"]["wall"]["median"] for found in per_run]
            gaps.append((max(walls) / min(walls) - 1, f"{name(case)}, {network}"))
    return max(gaps), {label: gap for gap, label in gaps}[f"{name(key())}, lan"]


def write_results(found, singles, services, steps):
    everything = [summary for networks in found.values() for summary in networks.values()]
    (worst, where), headline = largest_difference()
    verified = sum(s["verified"] for s in everything)
    busy = max(s["foreign_cores"] for s in everything)
    refill = [[r["case"]["protocol"], r["case"]["network"], r["case"]["batch"], r["case"]["round_price"], r["refills"],
               f"{r['build']['cores_per_party']:.2g}", f"{f['per_second']:.3g}",
               f"{min(f['waves']):.3g}-{max(f['waves']):.3g}", seconds(f["session_wall"]), seconds(f["cpu_each"]),
               *map(size, (f["sent_each"], f["stored_each"], f["memory"]))] for r in services for f in [r["refill"]]]
    signing = [[r["case"]["protocol"], r["case"]["network"], scenario, seconds(percentile(times, 0.5)),
                seconds(percentile(times, 0.99)) if len(times) >= 100 else "", seconds(max(times)), len(times),
                s["taken"], s["attempts"]] for r in services for scenario, s in r["signing"].items()
               for times in [s["latencies"]]]
    life = [[*labels, seconds(tables.spread(r["wall"] for r in records)), f"{max(r['sent'] for r in records) / 1e3:.0f} kB",
             max(r["rounds"] for r in records), len(records)] for labels, records in steps.items()]
    spread = lambda values: "{:.3f} ({:.3f}-{:.3f})".format(median(values), min(values), max(values))
    single = [[*labels, *map(spread, zip(*times))] for labels, times in singles.items()]
    channels = (RUNS[0] / "channels.md").read_text()
    source = Path(os.path.commonpath([run.parent for run in RUNS]))
    (ROOT / "docs/results.md").write_text(f"""# Results

This page is generated by `tools/report.py` from the records in [{source.name}]({os.path.relpath(source, ROOT / "docs")}), pooled over {len(RUNS)} runs of
`scripts/reproduce.sh full`. The method and the measured quantities are described in [measurements.md](measurements.md),
and the terms in [glossary.md](glossary.md). "v3" is FAEST as specified, signed wholly in the MPC, and "two-round" is Potluck,
the protocol for the variant [FAEST′](faest-prime.md).

Unless a row states otherwise, the figures are for EM-128f with full malicious security, no dealer and one pool for the
whole group. Each party is one process on one core of an {everything[0]["build"]["processor"]}. The emulated LAN has
10 Gbit/s and a round-trip time of 0.2 ms, and the emulated WAN has 1 Gbit/s and 50 ms. "Loopback" uses no network
emulation. Channel handshakes are excluded.

Times are given as "median (minimum-maximum) [number of sessions]" at the busiest party. For presigning and for signing
under v3 they exclude the first session of each process, which is shown as "cold". Traffic, rounds and CPU time are
measured on the LAN, and a round is a single one-way message. "Memory" is the peak resident set, and "stored" is the
size of the public part of one presignature.

A case is named by its backend and group, followed by any options: "+1" denotes a
[helper](protocols/threshold.md#helpers), "price" the [round price](protocols/fewer-rounds.md) (the extra bytes that the MPC may send
to save a round) and "sketch" the
[compact form](protocols/node-sketch.md). The paper's settings least traffic, default and fewer rounds correspond to the
round prices 0, `low` (32 KiB) and `high` (256 KiB).

All {verified} signatures of the first three tables verified. Median session times differ between the runs by
{headline:.1%} for the first row on the LAN, and by at most {worst:.1%} ({where}). Other processes kept at most
{busy:.1f} cores busy.

## Presigning

Costs are per session, and a session generates one presignature unless a batch size is given. A batch needs more rounds
because, at a given round price, its wider layers use the deeper circuits with less traffic.

{case_table(found, PRESIGN, "presign", ["loopback", "lan", "wan"], ["cold LAN", "memory", "stored"])}
## Signing with a presignature

The signers communicate directly over established channels, and the cost of preventing reuse is not included.
Disk writes account for {seconds(found[key()]["lan"]["sign"]["store_wall"]["median"])} of the time in the first row.

{case_table(found, [c for c in PRESIGN if c[3] != "semi-honest" and c[6:8] == (1, "default")], "sign",
            ["loopback", "lan", "wan"])}
## Direct signing with unmodified FAEST v3

All costs are incurred after the message is known.

{case_table(found, DIRECT, "sign", ["lan", "wan"], ["cold LAN", "memory"])}
## Key generation

The number of rounds varies because FAEST rejects some keys. The table shows the default cases. Pooled with the
2-of-3 cases at other round prices, batch sizes and protocols, which generate keys in the same way, the median time is
{seconds(pooled_keygen("lan"))} on the LAN and {seconds(pooled_keygen("wan"))} on the WAN.

{case_table(found, [key(), *GROUPS], "keygen", ["loopback", "lan", "wan"])}
## Key import, splitting and resharing

These steps are measured by `tools/lifecycle.py`. Process start-up is included only for the local split.
In "move to three strangers" the new committee is disjoint from the old one.

{markdown(["step", "network", "wall", "sent", "rounds", "runs"], life)}
## Example service

The rows are for 2-of-3 on `rep3` with an untrusted coordinator. "Allot" is the paper's rule (b), fixed quorums, and
"overlap" is rule (c), large quorums. The first table gives the rate of batch generation, with CPU time and traffic per
presignature. [service.md](service.md#measurements) defines the columns and the scenarios.

{markdown(["protocol", "network", "batch", "round price", "refills", "cores", "per second", "per wave", "session",
           "CPU each", "sent each", "stored each", "memory"], refill)}
The second table gives signing latency, with one core per party. Failures that leave no quorum stop signing and are not listed.

{markdown(["protocol", "network", "scenario", "median", "p99", "max", "signatures", "presignatures", "attempts"], signing)}
## Single signer

Times are in milliseconds, given as the median, minimum and maximum of the medians of {len(next(iter(singles.values())))} processes.
Each process alternates between FAEST v3 and FAEST′ (`prime`) and uses the wiping allocator of `tfaest`.

{markdown(["set", "variant", "runs per process", "bytes", "sign", "verify"], single)}
## Breakdown of presigning costs

The figures are means over the parties, for 2-of-3 on the LAN. The stages "tree", "leaves" and "gates" (the 624 calls of
`H_5`) form [VOLECommit](protocols/vole-commit.md), and "quicksilver" computes the
[constraints](protocols/constraint-circuit.md). The verification of products is collected in the row "check" and
excluded from the other rows.

{parts_table(parts(found[key()]["lan"], check_apart))}
## Channel calibration

The table gives the time of one round of messages around a ring of three parties, from the first run.

{channels}""")


def write_tables(found, singles, services):
    def presign(group, setting, case):
        lan, wan = (found[case][network]["presign"] for network in ("lan", "wan"))
        return [group, setting, f"{lan['rounds']['median']:.0f}", f"{lan['sent']['median'] / 1e6:.0f}",
                digits(lan["cpu"]["median"]), digits(lan["wall"]["median"]), digits(wan["wall"]["median"])]

    (TEX / "tab-eval-presign.tex").write_text(tabular(
        "llrrrrr", "Group & Setting & Rounds & Sent (MB) & CPU (s) & LAN (s) & WAN (s)\\\\\n",
        [presign("2-of-3", r"\textbf{default}", key()), presign("", "least traffic", key(round_price="0")),
         presign("", "fewer rounds", key(round_price="high")),
         *(presign("", f"default, set {p}", key(params=p)) for p in SETS), r"\addlinespace",
         *(presign(f"{c[1]}-of-{c[2]}", "default", c) for c in GROUPS[1:])]))

    def latency(protocol, network):
        [times] = (r["signing"]["refilling"]["latencies"] for r in services if r["signing"]
                   and (r["case"]["protocol"], r["case"]["network"]) == (protocol, network))
        return "{} ({})".format(*(digits(1e3 * percentile(times, fraction)) for fraction in (0.5, 0.99)))

    def direct(setting, case):
        lan, wan = (found[case][network]["sign"] for network in ("lan", "wan"))
        return [f"Direct, {setting}", 3, f"{lan['rounds']['median']:.0f}", tex_size(lan["sent"]["median"]),
                *(f"{1e3 * costs['wall']['median']:.0f}" for costs in (lan, wan))]

    sent = online_bytes(found)
    (TEX / "tab-eval-online.tex").write_text(tabular(
        "lrrrrr", " & Parties & Delays & Sent & LAN (ms) & WAN (ms)\\\\\n",
        [[rf"\proto, {rule}", parties, 4, sent, latency(protocol, "lan"), latency(protocol, "wan")]
         for rule, parties, protocol in [("fixed quorums (b)", 2, "two-round-allot"), ("large quorum (c)", 3, "two-round-overlap")]]
        + [direct("default", DIRECT[0]), direct("fewer rounds", DIRECT[1])]))

    times = {labels[:2]: [f"{median(column):#.3g}" for column in zip(*rows)] for labels, rows in singles.items()}
    (TEX / "tab-eval-single.tex").write_text(tabular(
        "lrrrr", " & \\multicolumn{2}{c}{Sign} & \\multicolumn{2}{c}{Verify}\\\\\nSet & FAEST & \\FP & FAEST & \\FP\\\\\n",
        [[p, *(times[p, variant][column] for column in (0, 1) for variant in ("v3", "prime"))]
         for p in dict.fromkeys(p for p, _ in times)]))

    stages = dict(tree="Tree", leaves="Leaves", gates=r"$\Hh_5$", quicksilver="Constraints", check="Checks")
    sums = parts(found[key()]["lan"], lambda cost: stages.get(check_apart(cost), "Other"))
    (TEX / "tab-eval-stages.tex").write_text(tabular(
        "lrrr", "Stage & Rounds & MB & CPU (ms)\\\\\n",
        [[stage, f"{c['rounds']:.0f}", f"{c['sent'] / 1e6:.2f}", f"{1e3 * c['cpu']:.0f}"]
         for stage in [*stages.values(), "Other"] for c in [sums[stage]]]))


def write_numbers(found, singles, services, steps):
    """All macros are measured but two, which the paper's scripts calculate."""
    sys.path.append(str(ROOT.parent / "scripts"))
    from classical_bounds import mpc_errors
    from comparison import sboxes_high

    lan = found[key()]["lan"]
    wall = lambda case, network, command="presign": found[case][network][command]["wall"]["median"]
    sign = {labels[:2]: [row[0] for row in rows] for labels, rows in singles.items()}
    single = median(sign["EM-128f", "prime"]) / 1e3

    def change(*sets):
        values = [100 * (b / a - 1) for p in sets for a, b in zip(sign[p, "v3"], sign[p, "prime"])]
        return r"$%+.1f$ to $%+.1f$\%%" % (min(values), max(values))

    def allot(network):
        return next(r for r in services if r["signing"] and r["case"]["network"] == network
                    and r["case"]["protocol"] == "two-round-allot")

    online = lambda network: tex_time(percentile(allot(network)["signing"]["refilling"]["latencies"], 0.5))
    refresh = lambda network: tex_time(median(r["wall"] for r in steps["refresh 2-of-3", network]))
    passive = found[key(security="semi-honest")]["lan"]["presign"]
    values = dict(
        StatBits=floor(128 - log2(mpc_errors()[0])),
        Rounds=f"{lan['presign']['rounds']['median']:.0f}",
        OfflineHM=tex_size(lan["presign"]["sent"]["median"]),
        PresignLAN=tex_time(wall(key(), "lan")),
        PresignWAN=tex_time(wall(key(), "wan")),
        PresignCPU=tex_time(lan["presign"]["cpu"]["median"]),
        PresignMemory=tex_size(lan["presign"]["memory"]),
        PresignCold=tex_time(lan["presign_cold"]["wall"]["median"]),
        PresignRuns=lan["presign"]["runs"],
        PresignRange=r"{:.0f} to {:.0f}\,ms".format(*(1e3 * lan["presign"]["wall"][end] for end in ("min", "max"))),
        OnlineBytes=online_bytes(found),
        OnlineLAN=online("lan"),
        OnlineWAN=online("wan"),
        DirectLAN=tex_time(wall(DIRECT[0], "lan", "sign")),
        DirectWAN=tex_time(wall(DIRECT[0], "wan", "sign")),
        DirectWANBest=tex_time(wall(DIRECT[1], "wan", "sign")),
        SingleSign=tex_time(single),
        CPUFactor=int(round(lan["presign"]["cpu"]["median"] / single, -1)),
        ActiveSent=rf"{100 * (lan['presign']['sent']['median'] / passive['sent']['median'] - 1):.1f}\%",
        ChangeRange=change("EM-128f", "128f"),
        ChangeRangeSmall=change("EM-128s", "128s"),
        SboxesHigh=f"{sboxes_high():.0f}",
        PublicStore=tex_size(lan["presignature_bytes"]),
        CompactStore=tex_size(found[SKETCH]["lan"]["presignature_bytes"]),
        CompactExtra=tex_time(found[SKETCH]["lan"]["sign"]["cpu"]["median"] - lan["sign"]["cpu"]["median"]),
        RateLAN=digits(allot("lan")["refill"]["per_second"]),
        RateWAN=digits(allot("wan")["refill"]["per_second"]),
        MemoryWAN=tex_size(allot("wan")["refill"]["memory"]),
        KeygenLAN=tex_time(pooled_keygen("lan")),
        KeygenWAN=tex_time(pooled_keygen("wan")),
        RefreshLAN=refresh("lan"),
        RefreshWAN=refresh("wan"),
    )
    (TEX / "numbers.tex").write_text("".join(f"\\newcommand{{\\num{name}}}{{{value}}}\n" for name, value in values.items()))


def print_mpc_costs(found):
    """Prints the traffic that the paper's sections on the MPC quote."""
    sent = lambda case, label=lambda cost: cost["stage"]: {p: c["sent"] for p, c in parts(found[case]["lan"], label).items()}
    plain, masked = (sent(key(round_price=price), check_apart) for price in ("0", "high"))
    print(f"Without masks a party sends {size(plain['tree'] + plain['leaves'])} for AES, {size(plain['gates'])} for H_5"
          f" and {size(plain['check'])} for the check. Masks multiply the total by {sum(masked.values()) / sum(plain.values()):.2f}.")
    for case in (group("shamir", 3, 5), group("shamir", 11, 21)):
        # Three parties send one bit per output bit.
        print(f"{name(case)}: {sent(case, check_apart)['leaves'] / plain['leaves']:.2f} bits per output bit in the leaves' layers")


def main():
    named = [Path(argument).resolve() for argument in sys.argv[1:]]
    RUNS.extend(named or sorted((ROOT / "results").glob("run-*")))
    for run in RUNS:
        if not any(run.glob("service-wan.records*")):
            sys.exit(f"{run} is not the output of scripts/reproduce.sh full")
    found, singles, services, steps = summaries(), single_signer(), list(pooled_service()), lifecycle()
    write_results(found, singles, services, steps)
    write_tables(found, singles, services)
    write_numbers(found, singles, services, steps)
    print_mpc_costs(found)


if __name__ == "__main__":
    main()
