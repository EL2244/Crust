#!/bin/sh
# twin_files.sh DIR: makes the twins of the 81 kB variant's circuit files, and runs Lean's tests on them (about an hour, 22 GB of memory)
set -e
here=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1"; dir=$(cd "$1" && pwd)
laid=$(sh "$here/../../shared/recursive-proof/circuits.sh" seeded "$dir")
printf '%s\n' "$laid" | sed -n '$p'
for mode in code gates ledger faults; do
  python3 "$here/../../../lean/build.py" --exe recursion/proof-cycle-twins/circuit-files/tools/TwinCheck.lean "$dir" $mode
done
