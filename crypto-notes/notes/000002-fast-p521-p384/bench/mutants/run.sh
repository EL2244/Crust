#!/bin/sh
# run.sh [JOBS] > FILE: make check-mutants under one CPU feature word for each set of routines on this architecture, named after the set (o: those in floating point).
# Needs a core with AVX-512 IFMA or with SVE2.  count.py reads the file.  Fails if the unchanged code fails.
cd "$(dirname "$0")/../../code/small" && out=$(mktemp -d) || exit 1
trap 'rm -rf "$out"' EXIT
case $(uname -m) in
x86_64) words='66115:Sapphire-Rapids 65699:Zen-5 74243:Emerald-Rapids 67075:Granite-Rapids 66051:Ice-Lake 65571:Zen-4 65538:Cascade-Lake 65570:Zen-3 o65570:Zen-3 65826:Zen-2 o65826:Zen-2' ;;
*) words='330012:Neoverse-V2 67868:Neoverse-N3 65932:M4 327948:Neoverse-V1 65820:M2' ;;
esac
for w in $words; do
    set=${w%:*}
    env $([ $set = ${set#o} ] || echo OPEN=1) make -s OUT="$out" check-mutants SET=${set#o} JOBS="${1:-8}" >"$out/list" || exit 1
    echo "== $set ${w#*:}: $(awk '/ tried, / { t += $1; l += $3 } END { print t " tried, " l " left" }' "$out/list")"
    grep -v ' tried, ' "$out/list" | LC_ALL=C sort
done
