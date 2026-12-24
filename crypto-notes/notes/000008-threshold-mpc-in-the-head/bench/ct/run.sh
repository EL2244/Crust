#!/bin/bash
# run.sh CHECK BUILD OUT [options]: one check of tools/ct on BUILD/@/mqom.so, where BUILD is a folder made by build.sh
#   inner, rounds, long   timing of inner functions, of short public calls and of long calls
#   bare                  timing of the field arithmetic without the MXCSR setting of the public calls
#   taint, valgrind       branches, addresses and instructions of variable time, by steptaint and by Memcheck
#   cleared, scan         what the public calls leave behind, by steptaint and by scan
#   party                 steptaint, with what is left behind, on presigning and on one party of whole protocols
#   collect               writes results/ from the runs in OUT/*, with long lines cut
set -o pipefail; shopt -s extglob nullglob
(($# >= 3)) && [[ -n $3 ]] || { sed -n '2,8s/^# //p' "$0" >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd); tools=$here/../../../../tools/ct; check=$1; so=$2/@/mqom.so; outcomes=$2/../outcomes.txt; out=$3; shift 3
mkdir -p "$out"; set -- --inputs "$here/classes.py" "$@"
all=("$so":{field,signer,rounds,local}); heap=("${all[@]/%/,malloc}")
# The operations that match $1. Those of $once have the same code and sizes in both sets.
once='(embed|psi|signature_id|share_to_bytes|quorum|round1\w*|round2_forged|split|forest\w*)\b'
public=' (finish|keygen|generate|presign|sign|sign_fresh|share_\w+|quorum|round\w+|split|local_keygen)\b'
only() { echo "^mqom (?!gf16_short_ct $once)\S+ ($1)\b"; }
time_() { python3 "$tools/run.py" "$out/$check" "$@" && s=0 || s=$?; rm -rf "${out:?}/$check/cells"; return $s; }
case $check in
inner) time_ "${all[@]}" --only "$(only '(?!finish|keygen|generate|presign|sign\b|sign_|share|quorum|round|split|forest|local)\w+')" --rounds 1 --seconds 5 --finer 3 --least 100 "$@" ;;
rounds) time_ "${all[@]}" --only "$(only 'finish|share_\w+|quorum|round\w+|split')" --rounds 1 --seconds 5 --finer 3 --least 100 "$@" ;;
long) time_ "${all[@]}" --only "$(only 'keygen|presign|sign|forest\w*|local_keygen')" --rounds 1 --seconds 12 --finer 0 --least 100 --no-controls "$@" ;;
bare) time_ "$so:bare" --only 'dot|add_products|scale|batch' --rounds 1 --seconds 5 --finer 3 --no-controls "$@" ;;
taint) python3 "$tools/steptaint/steptaint.py" "${heap[@]}" --only '^(?!.* local_presign)' --accept "$outcomes" "$@" | tee "$out/taint.txt" ;;
cleared) python3 "$tools/steptaint/steptaint.py" "${heap[@]}" --only "$public" --once --cleared --accept "$outcomes" "$@" | tee "$out/cleared.txt" ;;
party) STEPTAINT_HEAP=1024 python3 "$tools/steptaint/steptaint.py" "$so":{local,party}",malloc" --only ' (local_presign|party_)' --once --cleared \
    --accept "$outcomes" "$@" | tee "$out/party.txt" ;;
valgrind) python3 "$tools/valgrind/taint.py" "${heap[@]}" --accept "$outcomes" "$@" | tee "$out/valgrind.txt" ;;
scan) python3 "$tools/scan/scan.py" "${heap[@]}" --only "$public" "$@" | tee "$out/scan.txt" ;;
collect) set -e; cd "$out"; to=$here/results # OUT has a folder for each processor and build, and one named planted
    for kind in {inner,rounds,long,bare}/cells.csv {taint,valgrind,cleared,scan,party}.txt; do # nothing is replaced if a kind of run is missing
        runs=(!(planted)/$kind); ((${#runs[@]})) || { echo "no run has $kind in $out" >&2; exit 1; }
    done
    ls planted/{taint,valgrind,cleared,scan,party}.txt planted/rounds/cells.csv > /dev/null
    cat !(planted)/{inner,rounds,long}/cells.csv | awk 'NR == 1 || !/^processor,/' > "$to/cells.csv"
    cat !(planted)/bare/cells.csv > "$to/bare.csv"; python3 "$tools/table.py" "$to/cells.csv" > "$to/table.md"
    for f in !(planted)/{taint,valgrind,cleared,scan,party}.txt; do
        echo "# $f"; sed -E 's/, input [0-9]+ reread.*//; s/<[^ ]*( [^ ]*>)?//g' "$f" | cut -c1-260; done > "$to/taint.txt"
    for m in taint valgrind cleared scan party; do echo "# $m" # each operation with its kinds of reports
        awk '/^(ok|FAIL)/ {if (k) print k; k = $1 " " $3 " " $4; delete s; next}
             /^ / && $1 != "accepted" {sub(/^ +/, ""); sub(/:.*/, ""); if (!s[$0]++) k = k " " $0 ";"} END {print k}' planted/$m.txt | sort -k3
    done > "$to/planted.txt"; { echo "# time"; cut -d, -f3,4,6 planted/rounds/cells.csv; } >> "$to/planted.txt" ;;
*) exit 2 ;;
esac
