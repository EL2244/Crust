#!/bin/bash
# run.sh DIR "CORE:SIBLING ..." SPARE [REPS [LOAD...]]: builds, then runs every load once, on the pairs of threads in turn, into DIR/*.csv.
# A load is the work of the calling thread and that of its sibling.  SPARE is a further thread for the Go runtime.  CURVES=521: one curve.
# OTHER=NAME:DIR: also a build NAME with the assembly in the directory DIR (absolute).  BESIDE=1: ECDH and verification only, also with FASTP_NARROW and in AWS-LC.
# Needs make aws-lc.so two directories up, Go and dash.
set -e
out=$(realpath -m "$1") pairs=$2 spare=$3 reps=${4:-14}; shift $(($# < 4 ? $# : 4)); cd "$(dirname "$0")"
B=$(realpath ${BUILD:-../../build}) S=../../../code/small; L=$B/loads; mkdir -p $L "$out"
small() { cc -O2 -shared -fPIC -D_DEFAULT_SOURCE -fstack-clash-protection -I../.. -I$S/c -I$S/asm -o $L/$1.so adapters/small.c $S/c/*.c $2/machine_x86_64.S -Wl,-Bsymbolic,-z,now $3; }
small small $S/asm; ops="keygen sign verify_one ecdh verify"
[ -z "$BESIDE" ] || { small narrow $S/asm -DMORE_BITS=FASTP_NARROW; cp $B/aws-lc.so $L; ops="ecdh verify"; }
[ -z "$OTHER" ] || small ${OTHER%:*} ${OTHER#*:}
cc -O2 -shared -fPIC -I../.. -isystem $B/aws-lc/include -o $L/gcm.so adapters/gcm.c $B/aws-lc/libcrypto.a -lpthread -Wl,-Bsymbolic,--gc-sections
go build -ldflags=-checklinkname=0 -o $L/loads .
[ $# -gt 0 ] || set -- json/{idle,json,same,adds,alloc,flate,hash,shell,tls16000} {alloc,flate,hash,tls1400,tls16000}/same chain/{chain,shell} \
    {json/json,json/same,alloc/same,tls1400/same}:300:{36,60}
who=$(for p in ${CURVES:-384 521}; do for b in small ${OTHER%:*} ${BESIDE:+narrow aws-lc}; do for o in $ops; do echo -n $b+$o-$p ''; done; done; done | tr ' ' ,)control-0
while [ $# -gt 0 ]; do
    pids=
    for p in $pairs; do
        [ $# -gt 0 ] || break
        GOMAXPROCS=1 GODEBUG=asyncpreemptoff=1 taskset -c $spare,${p/:/,} $L/loads -dir $L -a ${p%:*} -b ${p#*:} -work ${1%/*} -sib ${1#*/} \
            -who $who -gaps 1700,4000 -reps $reps >"$(mktemp -p "$out" XXXXXX.csv)" &
        pids="$pids $!"; shift
    done
    for q in $pids; do wait $q; done
done
