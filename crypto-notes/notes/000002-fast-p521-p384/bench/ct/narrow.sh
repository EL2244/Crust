#!/bin/bash
# narrow.sh OUT CPUS SWITCH BUILD:BACKEND...: the test by classes and then the finer one, a process on each CPU; prints rows (rows.py).
# BUILD is gcc, clang, rustc or inverse with a backend of backend.h (make, make keyed), or go with one of ctgo (make go-links); control and go:control are the controls.
# SWITCH is none, SSBD, hook (Go: SSBD through AroundSecrets), busy (a busy thread on each sibling), or a name for a setting of the host made beforehand.
# BUILD (build), ONLY (regular expression on 'curve op'), SECONDS_EACH (35), CALLS (20000), ROUNDS (1), FINE (8), CLASSES and TARGET (--classes and --target),
# OPTIONS for the sampler (-a for RDPRU, -q first,count to train the prefetcher), CT_HOUSE (CPUs for the other threads of Go's runtime).
here=$(cd "$(dirname "$0")" && pwd); b=$(cd "${BUILD:-$here/build}" && pwd); ct=${CT:-$here/../../../../tools/ct}; out=$1/$3; cpus=$2; switch=$3; shift 3
mkdir -p "$out"; n=$(tr , '\n' <<< "$cpus" | wc -l); o=$OPTIONS; more=; finer=; busy=(); status=0
case $switch in
SSBD) more=--ssbd finer=-b ;;
hook) o="$o -h" ;;
busy) for c in ${cpus//,/ }; do for s in $(tr ,- '  ' < /sys/devices/system/cpu/cpu$c/topology/thread_siblings_list); do
    [ $s = $c ] || { taskset -c $s sha512sum /dev/zero & busy+=($!); }; done; done; trap 'kill ${busy[@]}' EXIT ;;
esac
both=(--cpus "$cpus" --processes $n --seconds "${SECONDS_EACH:-35}" --rounds "${ROUNDS:-1}" --calls "${CALLS:-20000}" --only "${ONLY:-.}" --classes "$CLASSES" --target "${TARGET:-0.0005}" $more)
for x in "$@"; do
    case $x in
    go:*)
        taskset -c "$cpus" python3 "$here/run.py" "$out/$x" ${x#go:} --sample "$b/@/ctgo" --workers $n --no-smt "--options=-w 400 -p $o" "${both[@]}" > "$out.$x.log" || status=1
        [ $x = go:control ] || "$b/0/ctgo" ${x#go:} | cut -d' ' -f2-4 | grep -E "${ONLY:-.}" | grep -v ' Np$' | while read -r curve op _; do
            echo "$curve $op $(taskset -c "$cpus" python3 "$here/follow.py" "$out/cache" ${x#go:} $curve $op --sample "$b/@/ctgo" --only sample --records 256 --processes $n \
                --seconds "${FINE:-8}" --cpus "$cpus" --no-smt "--options=-w 400 -p $o $finer" < /dev/null | tail -n 1)"; done > "$out/$x/finer.txt"
        rows=go ;;
    control)
        taskset -c "$cpus" python3 "$ct/run.py" "$out/$x" "$b/@/controls.so" --build "$b" --finer "${FINE:-8}" "--options=$o" "${both[@]}" > "$out.$x.log" || status=1
        rows=controls ;;
    *)
        LAYOUT=$("$b/layout" ${x#*:}) || exit 2; export LAYOUT
        taskset -c "$cpus" python3 "$ct/run.py" "$out/$x" "$b/@/${x%:*}.so:${x#*:}" --build "$b" --inputs "$here/classes.py" --no-controls \
            --finer "${FINE:-8}" "--options=$o" "${both[@]}" > "$out.$x.log" || status=1
        echo "$LAYOUT" > "$out/$x/layout"; rows=small ;;
    esac
    python3 "$here/rows.py" $rows head=no switch="$switch" run= "$out/$x"
done
exit $status
