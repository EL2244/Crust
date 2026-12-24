#!/bin/sh
# run.sh NAME [SET]...: measures on this machine into results/NAME/.
#
# Sets: plain (warm and cold), server (a server's work in a TLS handshake, three gaps),
# rates (many gaps), go, landmarks.
# PROCESSES  processes per set (8)
# CORES      disjoint groups of cores, one process at a time in each ("0-2 3-5"; default: one group, all cores)
# LIBS, TAG  other libraries to measure beside AWS-LC in the first three sets, and a prefix for the file names,
#            e.g. LIBS="$(make -s small-list)" TAG=small-
# ALSO       libraries to measure beside all of these in the sets plain and server
# FLAGS      more options for bench
set -eu
cd "$(dirname "$0")"
B=${BUILD:-build} out=${RESULTS:-results}/$1; shift; mkdir -p "$out"
[ $# -gt 0 ] || set -- plain server rates go landmarks
all="$B/aws-lc.so ${LIBS:-$B/boringssl.so $B/openssl3.so $B/openssl3-nistp.so $B/openssl4.so $B/openssl4-nistp.so
    $B/rust.so:rustcrypto $B/rust-fiat.so $B/rust.so:ring $B/rust.so:graviola $B/rust.so:fiat} ${ALSO:-}"
failed=0
for set in "$@"; do
    case $set in
    plain) args="-C P-384,P-521 -s warm,cold-l2,cold-mem -t 0.15 $all" ;;
    server) args="-1 -C P-384,P-521 -o ecdhe,sign -s scalar,copy,walk,sleep -g 30,300,3000 -t 0.3 $all" ;;
    rates) args="-1 -C P-384,P-521 -o mul_base,ecdh -s scalar,copy,walk,sleep -g 10,30,100,300,500,700,1000,3000,5000 -t 0.3 $B/aws-lc.so ${LIBS:-}" ;;
    # Go brings threads and a garbage collector, so it does not share a process with the rest.
    go) args="-C P-384,P-521 -s warm,cold-l2,cold-mem,scalar,sleep -g 30,300,3000 -t 0.15 $B/aws-lc.so $B/go.so" ;;
    landmarks) args="-C P-256,25519 -s warm -t 0.15 $B/aws-lc.so $B/boringssl.so $B/openssl3.so
        $B/rust.so:rustcrypto $B/rust.so:ring $B/rust.so:graviola" ;;
    *) echo "unknown set $set" >&2; exit 2 ;;
    esac
    for f in "$B/bench" $args; do case $f in */bench | *.so | *.so:*) [ -f "${f%%:*}" ] || { echo "run.sh: ${f%%:*} is not built" >&2; exit 2; } ;; esac; done
    i=${FIRST:-1}
    while [ "$i" -le "${PROCESSES:-8}" ]; do
        started=
        for cores in ${CORES:-$(taskset -pc $$ | sed 's/.*: //')}; do
            file=$out/${TAG:-}$set-$i
            {
                own=$(mktemp -d -t bench.XXXXXX) mine=
                for a in $args; do # copies get other physical pages, whose addresses can matter, in memory near these cores
                    case $a in *.so | *.so:*) taskset -c "$cores" cp -u "${a%%:*}" "$own/" && a=$own/${a##*/} ;; esac
                    mine="$mine $a"
                done
                status=0
                taskset -c "$cores" "$B/bench" $mine ${FLAGS:-} >"$file.tmp" || status=$?
                rm -r "$own"
                [ $status -le 1 ] || { rm "$file.tmp"; echo "run.sh: no $file.csv, bench ended with status $status" >&2; exit 1; }
                mv "$file.tmp" "$file.csv"
            } &
            started="$started $!"
            i=$((i + 1))
        done
        for process in $started; do wait "$process" || failed=1; done
    done
done
exit $failed
