#!/bin/bash
# whole.sh [standard|lattice]: plays a whole run of code/moulin/unaided/vectors on the translated crates moulin-unaided, moulin-mpc and
# moulin-core, from its seeds through key generation, a resharing and a batch to a signature (Whole.lean). Each line must equal
# that of the file, and the translated verifier of the crate mldsa must accept the signature. As a control, the run with one
# changed constant of the translated online phase must differ in a round of signing.
# Trusted, and outside each theorem: the fast copy of the library (../fast), ../Replay.lean, Native.lean, the stand-ins (Rust/)
# and Whole.lean, which holds the plain engine of the run standard.
# CODE names the folder code if it lies elsewhere. ../fast/run.py says what else it needs. Exit 0 is a pass.
set -uo pipefail
unset FAST_EDITS FAST_UNDER
here=$(cd "$(dirname "$0")" && pwd)
ties=$(cd "$here/../.." && pwd)
run=${1:-standard}
file=$(cd "${CODE:-$ties/../../code}" && pwd)/moulin/unaided/vectors/$([ "$run" = lattice ] && echo lattice-run.txt || echo runs.txt)
work=$(mktemp -d) || exit 2
trap 'rm -rf "$work"' EXIT
fast() { FAST_FIRST=$1 python3 -B "$ties/test/fast/run.py" "${@:2}" 2>&1; }
mkdir -p "$work/changed/Rust/MoulinUnaided/Funs"
sed 's/&&& 16383#u64/\&\&\& 8191#u64/' "$ties/Rust/MoulinUnaided/Funs/Online.lean" > "$work/changed/Rust/MoulinUnaided/Funs/Online.lean"
fast "$here" Whole > /dev/null # builds what the runs share
fast "$here" Whole "$run" "$file" > "$work/run" &
fast "$work/changed:$here" Whole "$run" "$file" > "$work/constant" &
wait
lines=$(grep -c "^$run" "$file")
echo "run: $(grep -c '^agrees' "$work/run") of $lines lines agree"
echo "control: $(grep -m1 -o 'differs: [^:]*' "$work/constant")"
verdict=pass
[ "$(grep -c '^agrees' "$work/run")" = "$lines" ] && grep -q 'accepts the signature' "$work/run" || verdict=fail
grep -q "differs: $run batch [0-9]* attempt" "$work/constant" || verdict=fail
echo "$verdict"
[ "$verdict" = pass ]
