#!/bin/bash
# run.sh: compares the translations in Rust with the crates on the cases that src/main.rs prints. As a control, one altered
# result must be seen to differ. Two lists must equal what Reach.lean prints: unreached.txt, the translated definitions that no case
# calls, and library.txt, the definitions of Aeneas's library that the translation names. Each of these must have cases of its own in note 000005
# (tools/models.tested, at the same commit of Aeneas) or, if marked, in note 000006 (lean/ties/test).
# It needs cargo, and lake with the project laid. JOBS sets the count of jobs. Exit 0 is a pass.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
notes=../../../..
RUSTFLAGS=-Ctarget-cpu=native cargo ${CARGO_TOOLCHAIN:-} run -q --locked --target-dir "$work/target" > "$work/cases"
./build.sh
(cd ..; LEAN_PATH=.lake/cases:$(lake env printenv LEAN_PATH) lean test/Reach.lean) > "$work/reach"
sed -n 's/^unreached //p' "$work/reach" | LC_ALL=C sort | diff - unreached.txt
sed -n 's/^library //p' "$work/reach" | diff - <(sed 's/ (000006)$//' library.txt)
grep -q "$(sed -n 's/^commit=\([0-9a-f]*\).*/\1/p' $notes/../tools/aeneas/get.sh)" $notes/000005-pq-voprf/tools/pins.toml
if grep -v ' (000006)$' library.txt | grep -vxFf $notes/000005-pq-voprf/tools/models.tested; then echo "not tested in note 000005"; exit 1; fi
sed -n 's/ (000006)$//p' library.txt | while read -r name; do grep -qF "$name" $notes/000006-faest/lean/ties/test/Run.lean; done
echo "unreached $(grep -c '' unreached.txt), library $(grep -c '' library.txt)"
run() { LEAN_NUM_THREADS=${JOBS:-$(nproc)} LEAN_STACK_SIZE_KB=1000000 ../.lake/cases/run "$1"; }
run "$work/cases"
awk '$1 == "key" {$NF = $(NF - 1)} !seen[$1]++ && $1 !~ /new|sign|verify/' "$work/cases" > "$work/altered"
if { run "$work/altered" || true; } | grep -x 'key cases 1 differ 1'; then echo pass; else echo "the control failed"; exit 1; fi
