#!/bin/sh
# run.sh DIR: lays out the circuits in DIR, and writes all .out files but checks.out
set -e; : "${1:?usage: run.sh DIR}"
here=$(cd "$(dirname "$0")" && pwd); bin=${CARGO_TARGET_DIR:-$here/target}/release
sh "$here/circuits.sh" "$1" > "$here/circuits.out"
for v in alone debts; do echo $v; "$bin/flows" "$1/$v" $v; done > "$here/flows.out"
for how in ideal real forced; do echo $how; "$bin/thefts" "$1/debts" $how; done > "$here/thefts.out"
sh "$here/controls.sh" "$1" > "$here/controls.out"
"$bin/times" "$1/debts" "$1/alone" 9 > "$here/times.out"
