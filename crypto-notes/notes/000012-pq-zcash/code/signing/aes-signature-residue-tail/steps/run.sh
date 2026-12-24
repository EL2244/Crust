#!/bin/bash
# run.sh [WORK]: lays out the recursive design's circuits with the first form's signature checks, and runs Lean's mechanical checks on them.
# It needs what code/shared/recursive-proof needs, the Lean build, about 20 GB of memory and 1 GB of disk in WORK, in a new folder that it removes.
set -o pipefail; top=${1:-${TMPDIR:-/tmp}}; mkdir -p "$top" && work=$(mktemp -d "$(realpath "$top")/aes-steps.XXXXXX") || exit 1; trap 'rm -rf "$work"' EXIT
here=$(cd "$(dirname "$0")" && pwd); note=$here/../../../..; proof=$note/code/shared/recursive-proof
RUSTFLAGS="-C target-cpu=native" cargo build -q --release --manifest-path "$proof/Cargo.toml" --bin lay || exit 1
lay=$proof/target/release/lay; export RUST_BACKTRACE=0
# lean UNIT PROGRAM ARGS: a main of lean/signing/aes-signature-residue-tail/UNIT/run; LEAN_BIN may name a folder of such programs, built already
lean() { if [ -n "$LEAN_BIN" ]; then (ulimit -s 1000000; "$LEAN_BIN/$1-$2" "${@:3}"); else python3 "$note/lean/build.py" --exe signing/aes-signature-residue-tail/$1/run/$2.lean "${@:3}"; fi; }
# prepare VARIANT SET SEATS [ID..]: null holds two checks of SEATS seats, sgx and rl hold one
prepare() { unit=rows-johnson; [ $1 = cube-root ] && unit=rows; rm -f "${work:?}"/*; "$lay" setting $1 "$work" && echo "$2 $3 $3 $3 2" > "$work/seats" && lean $unit ExportParts "$work" "${@:4}" || exit 1; }
# calls of the frame, of the relation apart from signatures, of the seats' hashes and of the checks
table() { awk '/^ *(null|sgx|rl) +[0-9]+:/ {gsub(/[][,:]/, ""); room[$1] = $3; frame[$1] = $4; all[$1] = $4 + $5; rows[$1] = $6 ", " $7 ", " $8}
  /^ *(null|sgx|rl): / {gsub(/[,:]/, ""); s = 0; g = 0; for (i = 4; i < NF; i += 2) if ($i ~ /row/) s += $(i + 1); else g += $(i + 1)
    printf "  %-4s %d of %d calls: frame %d, relation %d, seats %d, checks %d; rows %s\n", $1, all[$1], room[$1], frame[$1], $3, s, g, rows[$1]}
  /registry key/ {print "  " $0}'; }
for x in "seeded fast 6" "seeded short 7" "cube-root fast 11" "cube-root short 13"; do
  echo "$x seats, all sixteen circuits"; prepare $x; "$lay" "$work" | table && lean $unit Check "$work" | sed 's/^/  /' || exit 1
done
for x in "seeded fast 1" "seeded short 1" "cube-root fast 1" "cube-root short 1"; do echo "$x seat"; prepare $x 8 9 11; "$lay" "$work" 8 9 11 | table || exit 1; done
for x in "seeded fast 7" "seeded short 8" "cube-root fast 12" "cube-root short 14"; do
  prepare $x 11; if o=$("$lay" "$work" 11 2>&1); then o=fits; else o=$(grep -o "out of [a-z]*" <<< "$o") || exit 1; fi; echo "$x seats in rl: $o"
done
