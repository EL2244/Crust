#!/bin/bash
# run.sh CHECK BUILD OUT [OPTION...]: one check of tools/ct on BUILD/@/faest.so, where BUILD is a folder made by build.sh
#   primitives, gates, rounds, long, signer   timing
#   taint, valgrind   branches, addresses and instructions of variable time, by steptaint and by Memcheck
#   cleared, scan     what the public calls leave behind, by steptaint (with the reports of taint) and by scan
#   parties           steptaint, with what is left behind, on whole protocols
set -o pipefail
(($# >= 3)) && [[ -n $3 ]] || { sed -n '2,6s/^# //p' "$0" >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd); tools=$here/../../../../tools/ct; check=$1; so=$2/@/faest.so; outcomes=$2/../outcomes.txt; out=$3; shift 3
mkdir -p "$out"; set -- --inputs "$here/classes.py" "$@"
all=("$so":{primitives,gates,rounds,prover,fast,short},malloc); public='mlkem|potluck|keygen|sign'
time_() { # keeps cells.csv, figures.csv.gz and, of these, the shifts that stand or are open
    python3 "$tools/run.py" "$out/$check" "$@" && s=0 || s=$?; rm -rf "${out:?}/$check/cells"
    zcat "$out/$check/figures.csv.gz" | grep -E '^cell,|^faest.*,(median|mean90),.*,(stands|open),' > "$out/$check/differences.csv" || s=1; return $s
}
step() { STEPTAINT_HEAP=${STEPTAINT_HEAP:-1024} python3 "$tools/steptaint/steptaint.py" "$@" | tee "$out/$check.txt"; }
case $check in
primitives) time_ "$so:primitives" --seconds 6 --finer 4 "$@" ;;
gates) time_ "$so:gates" --only '^(?!.* (check|wide))' --seconds 8 --finer 4 --rounds 2 --no-controls "$@" ;;
rounds) time_ "$so":{rounds,prover} --only 'potluck|keygen' --seconds 15 --finer 8 --no-controls "$@" ;;
long) time_ "$so":{gates,prover} --only 'check|wide|prove' --seconds 40 --finer 0 --least 100 --rounds 1 --no-controls "$@" ;;
signer) time_ "$so:fast" --seconds 40 --least 100 --rounds 1 --no-controls "$@" ;;
taint) step "${all[@]}" --only '^(?!.*128s sign)' --accept "$outcomes" "$@" ;;
cleared) step "${all[@]}" --only "$public" --once --cleared --accept <(cat "$outcomes" "$here/left.txt") "$@" ;;
parties) step "$so:parties,malloc" --once --cleared --accept "$outcomes" "$@" ;;
valgrind) python3 "$tools/valgrind/taint.py" "${all[@]/@/0}" --accept "$outcomes" "$@" | tee "$out/$check.txt" ;;
scan) python3 "$tools/scan/scan.py" "${all[@]/@/0}" --only "$public" "$@" | tee "$out/$check.txt" ;;
*) exit 2 ;;
esac
