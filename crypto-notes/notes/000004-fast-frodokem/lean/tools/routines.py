#!/usr/bin/env python3
"""Write lines.tsv, or with --check compare it. Needs a build.

Fails unless the claims are those that kernels.toml asks for, each about the code of its own routine, and
every contract of Gen/Verus.lean is in one. A row of lines.tsv is a claim or a file, and the number of lines
of definitions outside Gen/ that are under this claim, or under any claim in this file.
"""

import collections
import re
import subprocess
import sys
import tomllib

from common import LEAN, Failure, write

# The claims that are about no routine.
OTHERS = {"Verus.CIPHER", "Verus.KECCAK_P"}


def main() -> int:
    run = [sys.executable, LEAN / "../../../tools/lean/check.py", "show", "FrodoAsm.Challenge.*"]
    text = subprocess.run(run, cwd=LEAN, check=True, stdout=subprocess.PIPE, text=True).stdout
    names, lines = collections.defaultdict(set), collections.defaultdict(set)
    for row in text.splitlines():
        if m := re.fullmatch(r"  (\S+):(\d+)-(\d+) (\S+)", row):
            names[claim].add(m[4])
            if int(m[2]) and not m[1].startswith("./Gen/"):
                lines[claim] |= {(m[1][2:], i) for i in range(int(m[2]), int(m[3]) + 1)}
        else:
            claim = row.split()[0].removeprefix("FrodoAsm.Challenge.")
    wanted = {}
    for row in tomllib.loads((LEAN / "kernels.toml").read_text())["kernel"]:
        arch, name = {"x86_64": "X86", "aarch64": "Arm"}[row["arch"]], row["symbol"].removeprefix("fastfrodo_")
        for kind in ("CORRECT", "SAFE", "CONTRACT", "STACK"):
            wanted[f"{arch}.{name.upper()}_SUBROUTINE_{kind}"] = f"FrodoAsm.{arch}.{name}_mc"
    if differ := (set(wanted) | OTHERS) ^ set(names):
        raise Failure(f"kernels.toml and Challenge.lean differ at {sorted(differ)}")
    for claim, code in wanted.items():
        if [n for n in names[claim] if n.endswith("_mc")] != [code]:
            raise Failure(f"{claim} is not about {code} alone")
        if ("FrodoAsm.Arm.entry" in names[claim]) != claim.startswith("Arm."):
            raise Failure(f"{claim} and the landing pad")
    pad = re.search(r"Arm.landing : List Byte := (\[.*\])", (LEAN / "Spec/Call.lean").read_text())[1]
    if f"&{pad} }}" not in (LEAN / "../code/src/testkit/linked.rs").read_text():
        raise Failure("the crate's test looks for another landing pad")
    contracts = re.findall(r"^def (\w+)\.ensures", (LEAN / "Gen/Verus.lean").read_text(), re.M)
    if idle := {f"FrodoAsm.Verus.{c}" for c in contracts} - set().union(*names.values()):
        raise Failure(f"no claim has the contracts {sorted(idle)}")
    files = collections.Counter(file for file, _ in set().union(*lines.values()))
    rows = sorted((claim, len(found)) for claim, found in lines.items()) + sorted(files.items())
    print(f"routines.py: {len(names)} claims, {len(wanted) // 4} routines, {len(contracts)} contracts")
    return write({LEAN / "lines.tsv": "".join(f"{name}\t{count}\n" for name, count in rows)})


if __name__ == "__main__":
    sys.exit(main())
