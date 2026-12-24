#!/bin/sh
# beside.sh MACHINE [WAVES [FILES]]: the note's implementations beside AWS-LC, and beside Verified Garbage if VG is set.
#   make bench aws-lc.so go.so small small-clang small-rust small-go
# VG     builds of the adapter in baselines/verified-garbage, each as FILE:NAME
# CORES  one set of cores for each process of a wave; files without Go take the first core of a set
# FLAGS  -w N or -A, as in README.md
# Writes results/MACHINE/beside-CURVE-FILE-PROCESS for each of FILES (by default all but the last five):
#   warm, slow    C and Rust back to back, and from memory or after a sleep
#   builds, gaps  the builds of the C implementation with bits cleared: back to back, and on Intel's cores ECDH with 3 ms of scalar work between calls
#   three         C and Go in one process, back to back
#   keys, combs   verification with the tables of 256 keys in turn; the layouts of the stored combs
#   go, std       the Go implementation and Go's standard library, back to back and as in slow
#   alone         ../code/small/tests/bench.c
#   narrow        ifma and ifma128 at 1 ms between calls
#   versus        C beside Verified Garbage: back to back, from memory, 1 ms of scalar work between calls
#   sibling       while an empty loop of bash (or of the shell LOOP) keeps the other thread of the core busy
#   copies        fifty copies of the shared object of the C implementation in one process (copies.py)
#   ssbd          speculative store bypass left on (bypass), off around the Go implementation's secrets (around), off throughout (thread)
# small_rows.py prints the rows of results/small.csv from them, loaded_rows.py those of loaded.csv, beside_rows.py those of verified-garbage-cores.csv.
cd "$(dirname "$0")" || exit 1
m=$1 B=${BUILD:-build} R=${RESULTS:-results}/$1 files=${3:-warm slow builds gaps three keys combs go std alone}
: "${VG:=}" "${CORES:=0,1 2,3}"
for f in $B/bench $B/aws-lc.so $B/small-p384.so $B/small-p521.so $VG; do
    [ -f "${f%%:*}" ] || { echo "beside.sh: ${f%%:*} is not built" >&2; exit 2; }
done
mkdir -p "$R"
one() { # cores, file, options and libraries; every process loads copies of its own
    on=$1 f=$R/beside-$p-$2-$i.csv own=$(mktemp -d) a=
    shift 2
    for x; do
        case $x in *.so | *.so:*)
            s=${x%%:*} t=$(mktemp -p "$own" XXXXXX.so) || exit 1
            taskset -c "$on" cp "$s" "$t" || failed=1
            x=$t${x#"$s"} ;;
        esac
        a="$a $x"
    done
    GLIBC_TUNABLES=glibc.rtld.optional_static_tls=8000000 taskset -c "$on" $B/bench -c none -C P-$p $FLAGS $a >"$f" || failed=1
    rm -r "$own"
}
ops=keygen,sign,ecdh,verify,verify_one,ecdh_one warm="-s warm -t 0.2" slow="-s cold-mem,sleep -H -g 1000 -t 0.3" i=0 status=0
for w in $(seq "${2:-3}"); do
    started=
    for both in $CORES; do
        i=$((i + 1)) c=${both%%,*} failed=0
        { for p in 384 521; do for file in $files; do
            A=$B/aws-lc.so C=$B/small-p$p.so
            case $file in
            warm) one $c warm -o $ops $warm $A $VG $C $B/small-rust-p$p.so ;;
            slow) one $c slow -o $ops $slow $A $VG $C $B/small-rust-p$p.so ;;
            builds) one $c builds -o mul_base,$ops $warm $A $C $B/small-[amnp]?*-p$p.so ;;
            gaps) ! grep -q Intel /proc/cpuinfo || one $c gaps -o ecdh -s scalar -g 3000 -t 4 $A $C $B/small-narrow-p$p.so $B/small-no-[fir]*-p$p.so ;;
            three) one $both three -o $ops,nothing $warm $A $C $B/small-go.so ;;
            keys) one $c keys -o verify,verify_one,verify_table $warm $A $C ;;
            combs) one $c combs -o mul_base,ecdh_one $warm $A $C $B/small-no-routines-p$p.so $B/comb-*-p$p.so ;;
            go) one $both go-warm -o $ops,prepare_key,prepare_peer,nothing $warm $A $B/small-go.so
                one $both go-slow -o $ops,nothing $slow $A $VG $B/small-go.so ;;
            std) one $both std-warm -o $ops $warm $A $B/go.so
                one $both std-slow -o $ops $slow $A $B/go.so ;;
            alone) for mask in -1 24; do taskset -c $c $B/small/bench $mask || failed=1; done >$R/beside-$p-alone-$i.txt ;;
            narrow) one $c narrow -o $ops -s warm,sleep,scalar,copy -g 1000 -t 0.4 $A $C $B/small-narrow-p$p.so ;;
            versus) one $c versus-warm -o $ops -s warm -t 0.15 $A $C $VG
                one $c versus-cold -o $ops -s cold-mem -H -t 0.3 $A $C $VG
                one $c versus-work -o $ops -s scalar -g 1000 -t 0.6 $A $C $VG ;;
            sibling)
                other=$(tr ',-' '\n\n' </sys/devices/system/cpu/cpu$c/topology/thread_siblings_list | grep -v -x $c) || continue
                taskset -c $other ${LOOP:-bash} -c 'while :; do :; done' & busy=$!
                if grep -q Intel /proc/cpuinfo; then one $c sibling${LOOP:+-$LOOP} -A -o ecdh,verify -s scalar -g 1000,3000 -t 1.5 $A $C $B/small-no-[fr]*-p$p.so
                else one $c sibling${LOOP:+-$LOOP} -A -o $ops -s warm,scalar -g 1000 -t 0.4 $A $C $B/small-mulx-routines-p$p.so; fi
                kill $busy ;;
            copies) one $c copies -o keygen,ecdh,verify -s warm -t 0.02 $A $(for n in $(seq 50); do echo $C; done) ;;
            ssbd) for t in bypass around thread; do one $both $t -o $ops,nothing -s warm -t 0.4 $A $B/small-go.so:$t; done ;;
            *) echo "beside.sh: no file $file" >&2; failed=1 ;;
            esac
        done; done; exit $failed; } &
        started="$started $!"
    done
    for process in $started; do wait $process || status=1; done
done
exit $status
