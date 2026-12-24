#!/usr/bin/env python3
"""What it would cost the history proof to commit to its Keccak rounds (Appendix A).

Runs the prover of ../../sets/pruned-epoch-nonspend (built by its build.sh) on one core, and scales the phases
that it reports. Committing grows with the committed bits. The rounds' constraints are charged the time of the
layers that they replace. Opening is charged between its present time and that time scaled like committing.
"""

import os
import re
import subprocess

LINE_BITS, CALLS, ROUNDS, STATE, OUTPUT = 416 * 64, 15, 12, 1600, 256
FORMATS = {4096: "4 10 0,44,15,20;4,32,14,16;4,24,13,18 4", 16384: "4 12 0,56,16,19;4,36,16,16;4,25,16,17:8,8 4"}
BIN = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../sets/pruned-epoch-nonspend/bin")


def phases(rows, entries):
    """Milliseconds by phase, in the fastest of seven proofs."""
    command = f"ulimit -s 65536; {BIN}/child-fast-{rows} " + " ".join(f"'{w}'" for w in FORMATS[rows].split())
    out = subprocess.run(
        f"{command} t 7" + f" {entries // 4}" * 4,
        shell=True,
        capture_output=True,
        text=True,
        env=dict(os.environ, OMP_NUM_THREADS="1"),
    ).stdout
    return {name: float(ms) for name, ms in re.findall(r"(wit|commit|ties|layers|lin|open) ([0-9.]+)", out)}


growth = 1 + CALLS * ((ROUNDS - 1) * STATE + OUTPUT) / LINE_BITS
print(f"committed bits per line: {LINE_BITS}, and {growth:.2f} times as many with the rounds")
print("rows  entries   ms now  commit  layers  open | times as long")
for rows, entries in ((4096, 1024), (4096, 4092), (16384, 1024), (16384, 4096), (16384, 16380)):
    t = phases(rows, entries)
    now = sum(t.values())
    low = now + (growth - 1) * t["commit"]
    high = low + (growth - 1) * t["open"]
    print(
        f"{rows:5d} {entries:7d} {now:8.0f} {t['commit']:7.0f} {t['layers']:7.0f} {t['open']:5.0f} | {low / now:.1f} to {high / now:.1f}"
    )
