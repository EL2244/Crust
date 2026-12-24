#!/bin/sh
# run.sh NAME BACKEND...: times the forms of build.sh by turns, with ../bench, into results/tuning/NAME/SET/ (one summary.csv each).
#
# SETS: measures (forms of a backend, warm), ahead (with cold caches), portable, ssbd (as built, with store bypass enabled and disabled
# for the process, in alternate batches of processes), wait (wait.c).  Without SETS: measures, ahead and ssbd.
# PROCESSES, CORES, FLAGS: as for ../run.sh; WINDOW: the window probe's reading on a core alone, for wait.c.
# COLD: options for calls from main memory, which then run in processes of their own, one curve each.  On Ice Lake, "-L 128" keeps the
# time between calls below the pause after which wide units power down.
set -eu
cd "$(dirname "$0")/.."
T=${BUILD:-build}/tuning out=${RESULTS:-results/tuning}/$1; shift
lib() { for x; do echo "$T/$x-p384.so $T/$x-p521.so"; done; }
forms() { b=$1; shift; for f; do [ ! -e $T/${b}__$f-p384.so ] || lib ${b}__$f; done; } # those that this processor has
bench() { # set, tag, options; LIBS
    RESULTS=$out TAG=$2 FLAGS="-1 ${FLAGS:-} $3" $PREFIX sh run.sh $1 plain
}
PREFIX=
for set in ${SETS:-measures ahead ssbd}; do
    case $set in
    measures) for b; do
            export LIBS="$(forms $b built copy no_addresses plain_loads no_drain no_fences no_room)"
            bench $set $b- "-o mul_base,ecdh,sign,verify -s warm -t 0.3"
        done ;;
    ahead) for b; do
            export LIBS="$(forms $b built copy no_ahead no_loads)"
            bench $set $b- "-o mul_base,ecdh,sign,verify -s warm,cold-l2$([ -n "${COLD:-}" ] || echo ,cold-mem) -H -t 0.4"
            both=$LIBS
            for p in ${COLD:+384 521}; do
                LIBS=$(echo $both | tr ' ' '\n' | grep p$p.so)
                bench $set $b-$p- "-C P-$p -o mul_base,ecdh,sign,verify -s cold-mem -H -t 0.4 $COLD"
            done
        done ;;
    portable) export LIBS="$(forms portable gcc gcc_no_intrinsics clang clang_no_intrinsics; lib mulx__built mulx_routines__built)"
        bench $set "" "-o mul_base,ecdh -s warm -t 0.5" ;;
    ssbd) export LIBS="$(for b; do lib ${b}__built; done; lib portable__gcc)"
        cc -O2 -o $T/ssbd tuning/ssbd.c
        for i in 1 2; do
            bench ssbd-enabled $i- "-o mul_base,ecdh,sign,verify -s warm -t 0.2"
            PREFIX=$T/ssbd; bench ssbd-disabled $i- "-o mul_base,ecdh,sign,verify -s warm -t 0.2"; PREFIX=
        done ;;
    wait) mkdir -p "$out/wait"; cc -O2 -o $T/wait tuning/wait.c -ldl
        for wide in 1 0 1 0 1 0 1 0 1 0; do
            for keys in "$(for f in built no_ahead bare waits; do echo $T/key-ifma128__$f-*; done)" "$T/key-detected__built*"; do # 256-bit code as a control
                WIDE=$wide taskset -c "$(echo ${CORES:-0} | sed 's/[^0-9].*//')" $T/wait ${WINDOW:?} $keys
            done
        done >"$out/wait/rows.csv" ;;
    *) echo "unknown set $set" >&2; exit 2 ;;
    esac
done
if grep -hs '^# check.* [1-9][0-9]* wrong' "$out"/*/*.csv; then exit 1; fi
for d in "$out"/*/; do case $d in */wait/) ;; *) python3 aggregate.py "$d" >/dev/null ;; esac; done
rm -f "$out/headline.csv"
