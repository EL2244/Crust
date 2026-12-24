#!/bin/bash
# run.sh N LIVE REPS : N lines (a multiple of 128), LIVE of them live, REPS honest proofs; times go to stderr; with BUILD=DIR it builds and writes the data there, without running
cd "$(dirname "$0")"; N=$1; T=${BUILD:-$(mktemp -d)}; mkdir -p $T; ulimit -s 262144
bash ../../../shared/group-proof/build.sh $T/head -DKS=64 -DFL_=19 -DLIST=1 -DGN_=$N -DQPB=$((N/128+(N/64+4)/5)) -DQPD=$((105*N/128+22*N/64)) -DQPS=544 || exit 1
[ -x $T/head ] || { echo "build of $T/head failed" >&2; exit 1; }
python3 generate.py $N $2 5 $T/data || exit 1
if [ -z "$BUILD" ]; then $T/head $T/data $3; rm -r "$T"; fi
