#!/bin/sh
# Measures threshold MQOM and, on the same machine, Potluck, with the benchmark driver of note 000006.
# It replaces the records and tables in results/, ../tex/numbers.tex and ../tex/tab-measured.tex.
#
#     sh scripts/reproduce.sh
#
# Allow 25 minutes, 6 idle cores and 4 GB of memory.
set -eu
cd "$(dirname "$0")/.."
potluck=../../000006-faest/potluck/rust
export CARGO_TARGET_DIR=target PYTHONDONTWRITEBYTECODE=1
cargo build --locked --profile measure -p mqom-cli
cargo build --locked --profile measure -p tf-cli --manifest-path $potluck/Cargo.toml

{
    lscpu | grep -E '^(Model name|CPU\(s\)|Thread|Core|Socket|Hypervisor)' | tr -s ' '
    rustc --version
} >results/machine.txt
python3 tools/measure.py
for scheme in mqom potluck; do
    python3 $potluck/tools/tables.py --breakdown results/$scheme.jsonl.xz >results/$scheme.md
done
python3 scripts/values.py stages >results/stages.out
python3 scripts/values.py numbers >../tex/numbers.tex
python3 scripts/values.py table >../tex/tab-measured.tex
python3 scripts/values.py readme
