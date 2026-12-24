#!/bin/sh
# Prints model_check.out: the model check of the validator at full size.
cd "$(dirname "$0")" || exit 1
export RUSTFLAGS="-C target-cpu=native" DEPTH=6 RUNS=550
o=$(cargo test -q --test model_check exhaustive -- --nocapture 2>/dev/null) || bad=1
printf '%s\n' "$o" | grep distinct | sort |
  awk '{print; for (i = 1; i < NF; i++) if ($(i + 1) == "distinct,") n += $i} END {print "distinct states in all:", n}'
echo "random chains: $((4 * RUNS))"
o=$(cargo test -q --test model_check random_runs -- --nocapture 2>/dev/null) || bad=1
printf '%s\n' "$o" | grep random:
exit ${bad:-0}
