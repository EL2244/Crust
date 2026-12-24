#!/bin/sh
# Runs every script in this directory but check_reference.py, and stops at the first that fails.
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE # the checks are assertions
export PYTHONDONTWRITEBYTECODE=1

for script in \
    first/crt_tables.py first/test_end_to_end.py first/estimate_padm.py \
    first/gate_label_test.py second/selftest.py make_vectors.py check_vectors.py \
    misuse/two_sets.py misuse/wrong_public_key.py misuse/second_counter.py tables/check_tables.py \
    constraints/check_constraints.py constraints/check_layers.py constraints/check_wiring.py
do
    echo "== $script"
    python3 "$script"
done

echo "== bounds/check.sh"
bounds/check.sh

echo "== bounds/padm_lower_bound.cpp"
build=$(mktemp -d)
trap 'rm -r "$build"' EXIT
g++ -O2 bounds/padm_lower_bound.cpp -o "$build/padm"
"$build/padm"

echo "== constraints/check_bits_needed.py"
if command -v gp >/dev/null; then
    python3 constraints/check_bits_needed.py
    echo "All checks passed."
else
    echo "Skipped, because PARI/GP is not installed. All other checks passed."
fi
