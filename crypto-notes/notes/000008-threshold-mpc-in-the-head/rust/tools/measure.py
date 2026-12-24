#!/usr/bin/env python3
"""Runs every case of scripts/reproduce.sh and writes results/{mqom,potluck}.jsonl.xz and results/repeats.out.

A case is disturbed if, during one of its presigning runs, other processes kept more than half a core
busy or the hypervisor took more than 0.05 of a core. A disturbed case is run again, five times at
most. The first undisturbed attempt is kept, and otherwise the least disturbed one.
"""
import itertools
import json
import lzma
import subprocess
import sys
from pathlib import Path

RUST = Path(__file__).resolve().parent.parent
TOOLS = RUST / "../../000006-faest/potluck/rust/tools"
sys.path.insert(0, str(TOOLS))
from tables import summarise

BUSY, STOLEN, ATTEMPTS = 0.5, 0.05, 5
GROUPS, PRICES = ("rep3/2-of-3", "shamir/3-of-5"), ("0", "low", "high")
REPETITIONS = {"lan": dict(launches=5, sessions=11), "wan": dict(launches=1, sessions=4)}
# The driver's second verifier knows only FAEST.
SCHEMES = {
    "gf16-fast-ct": ("mqom", {"binary": "target/measure/tmqom", "independent-checks": 0}),
    "gf16-short-ct": ("mqom", {"binary": "target/measure/tmqom", "independent-checks": 0}),
    "EM-128f": ("potluck", {"binary": "target/measure/tfaest"}),
}


def cases():
    for network, repetitions in REPETITIONS.items():
        for params, committee, price in itertools.product(SCHEMES, GROUPS, PRICES):
            yield dict(params=params, committee=committee, network=network, **{"round-price": price}) | repetitions
        for params in ("gf16-fast-ct", "EM-128f"):
            yield dict(params=params, network=network, batch=16, launches=1, sessions=4, **{"round-price": "low"})
    for committee in GROUPS:
        yield dict(params="EM-128f", committee=committee, network="lan", protocol="two-round+sketch",
                   **{"round-price": "low"}) | REPETITIONS["lan"]


def attempt(case):
    """The records of one attempt, and how disturbed it was."""
    output = RUST / "target/attempt.jsonl"
    output.unlink(missing_ok=True)
    options = case | SCHEMES[case["params"]][1] | {"output": output, "state": "target"}
    flags = itertools.chain(*((f"--{name}", str(value)) for name, value in options.items()))
    subprocess.run([sys.executable, TOOLS / "bench.py", *flags], cwd=RUST, check=True, stdout=subprocess.DEVNULL)
    records = [json.loads(line) for line in output.read_text().splitlines()]
    for record in records:
        record.pop("time", None)
    [summary] = summarise(records)
    return records, summary["foreign_cores"], summary["stolen_cores"]


def main():
    kept, report = {"mqom": [], "potluck": []}, ["attempts  busy cores  stolen cores  case"]
    for case in cases():
        attempts = []
        while len(attempts) < ATTEMPTS and not any(b <= BUSY and s <= STOLEN for _, b, s in attempts):
            attempts.append(attempt(case))
        records, busy, stolen = min(attempts, key=lambda a: max(a[1] / BUSY, a[2] / STOLEN))
        kept[SCHEMES[case["params"]][0]] += records
        report.append(f"{len(attempts):8}  {busy:10.2f}  {stolen:12.2f}  " + " ".join(map(str, records[0]["case"].values())))
    for scheme, records in kept.items():
        with lzma.open(RUST / f"results/{scheme}.jsonl.xz", "wt", preset=9) as output:
            output.writelines(json.dumps(record, separators=(",", ":")) + "\n" for record in records)
    (RUST / "results/repeats.out").write_text("\n".join(report) + "\n")


if __name__ == "__main__":
    main()
