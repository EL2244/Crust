#!/bin/bash
# pauses.sh build                          adapters for the C implementation under the CPU feature words below, after "make bench aws-lc.so" in the directory above
# pauses.sh run DIR "CORES" [WAVES [SECS]] server cost of key generation and ECDH against the pause between calls, by the benchmark program;
#                                          one process for each core and wave, the curves in turn; COPY=1: also with a copy of 1 KiB every 0.4 ms;
#                                          OPS=verify_one: verification with per-key tables instead;
#                                          GO=1: ECDH of the Go implementation instead (make small-go), with cores given in pairs, as "0,1 2,3";
#                                          cores given as "0:64 2:66": while the second, the other thread of the core, runs AWS-LC's ECDH (make counted)
#                                          or, with BUSY=shell, an empty loop of bash
# pauses.sh hold DIR "CORE CORE" [SECS]    how long the clock stays low after these calls, by counted; one process for each curve
# pauses.py DIR prints the medians over processes.
set -e
cd "$(dirname "$0")"
B=${BUILD:-../build} S=../../code/small
# name:bits dropped:bits added.  A build that drops ~0 names its whole word.  small-unfenced has no-ops in place of the fences that space out products;
# so has small-ifma512, where FASTP_SPACED only keeps the loops of doublings and column steps at 256 bits.
BUILDS='small:0:0 small-unfenced:0:0 small-no-routines:FASTP_TUNED:0 small-portable:~0:0
    small-ifma128:~0:FASTP_MULX|FASTP_IFMA|FASTP_NARROW small-ifma256:~0:FASTP_MULX|FASTP_IFMA
    small-ifma512:~0:FASTP_MULX|FASTP_IFMA|FASTP_WIDE|FASTP_SPACED small-ifma512-loops:~0:FASTP_MULX|FASTP_IFMA|FASTP_WIDE
    small-avx2:~0:FASTP_MULX|FASTP_AVX2 small-avx2-routines:~0:FASTP_MULX|FASTP_AVX2|FASTP_TUNED
    small-mulx:~0:FASTP_MULX small-mulx-routines:~0:FASTP_MULX|FASTP_TUNED'
if grep -q avx512ifma /proc/cpuinfo; then skip=avx2-routines; else skip='unfenced|ifma|mulx'; fi
names=${NAMES:-$(for v in $BUILDS; do echo ${v%%:*}; done | grep -v -E "$skip")}
libs() { for l in $names; do echo $1/$l-p$2.so; done; }
case $1 in
build)
    C=$(realpath -m $B/clock); rm -rf "${C:?}"; mkdir -p $C; cp -r $S $C/unfenced
    # The fences around the writes of MXCSR and those that open the loops in 512 bits stay.
    awk '/^[A-Za-z_0-9]+:/ { label = $1 } /^\tlfence/ && label !~ /^L(enter|leave512_out|ifma(384|521)(step|twice)8):/ { $0 = "\tnopl (%rax)"; n++ } { print }
        END { if (n != 219) { print n " fences, not 219" >"/dev/stderr"; exit 1 } }' $S/asm/machine_x86_64.S >$C/unfenced/asm/machine_x86_64.S
    make -s -C $S OUT=$C/fenced $C/fenced/libfastp.a; make -s -C $C/unfenced OUT=$C/unfenced/out $C/unfenced/out/libfastp.a
    # THREADS=1: a work area for each thread, for counted together
    sed "${THREADS:+s/^static fastp_work \*work;/static __thread __attribute__((aligned(64))) fastp_work work[2];/; /work = lines/d}" ../small.c >$C/small.c
    [ -z "$THREADS" ] || grep -q __thread $C/small.c
    for p in 384 521; do for v in $BUILDS; do
        IFS=: read -r name drop add <<<"$v"; lib=$C/fenced; case $name in small-unfenced | small-ifma512) lib=$C/unfenced/out ;; esac
        ${CC:-cc} -O2 -shared -fPIC -Wl,--version-script=../baselines/export.map -Wl,-Bsymbolic -Wl,--gc-sections -Wl,--wrap=fastp_cpu -I.. -I$S/c -isystem $B/aws-lc/include \
            -DADD="$add" -DDROP="$drop" -DBITS=$p -DNAME="\"$name\"" -DSOURCE='"clock"' -o $C/$name-p$p.so bits.c $C/small.c $lib/libfastp.a $B/aws-lc/libcrypto.a -lpthread
    done; done ;;
run)
    mkdir -p "$2"; i=0 t=${5:-2} ops=${OPS:-mul_base,ecdh} tag= from=$B/clock
    [ -z "$GO" ] || { libs() { echo $1/small-go.so; }; ops=ecdh tag=-go from=$B; export GLIBC_TUNABLES=glibc.rtld.optional_static_tls=8000000; }
    for w in $(seq "${4:-2}"); do
        pids= j=$w
        for c in $3; do
            i=$((i + 1)) j=$((j + 1)) p=$((j % 2 ? 521 : 384))
            ( own=$(mktemp -d)
              case $c in *:*)
                  if [ "$BUSY" = shell ]; then taskset -c ${c#*:} bash -c 'while :; do :; done' &
                  else OPS=ecdh GAPS=1 ON=100000 ./counted start ${c#*:} 9999 $B/aws-lc.so >/dev/null & fi
                  other=$!; trap "kill $other" EXIT; c=${c%:*} tag=-busy-${BUSY:-ecdh} FLAGS=-A ;;
              esac
              taskset -c $c cp $B/aws-lc.so $(libs $from $p) $own      # every process loads copies of its own
              run() { taskset -c $c $B/bench -c none $FLAGS -1 -C P-$p -o $ops -t $t "$@" $own/aws-lc.so $(libs $own $p); }
              run -s warm,scalar -g 30,100,300,500,700,1000,3000 >"$2/pauses-$p$tag-$i.csv"
              [ -z "$COPY" ] || run -s copy -g 500,700,1000,3000 >"$2/pauses-$p$tag-copy-$i.csv"
              rm -r "$own"; [ -z "$other" ] || kill -0 $other ) &
            pids="$pids $!"
        done
        for q in $pids; do wait $q; done
    done ;;
hold)
    mkdir -p "$2"; read -r c d <<<"$3"; export OPS=mul_base,ecdh GAPS=${GAPS:-30,100,150,200,300,500,1000,3000,5000,7000}
    ./counted hold $c ${4:-600} $(libs $B/clock 384) >"$2/hold-384" &
    ./counted hold $d ${4:-600} $(libs $B/clock 521) >"$2/hold-521"; wait $!
    { cat "$2/hold-384"; grep P-521 "$2/hold-521"; } >"$2/hold-calls.csv"; rm "$2"/hold-384 "$2"/hold-521 ;;
*) exit 2 ;;
esac
