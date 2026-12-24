#!/bin/bash
# run.sh N LIVE REPS ENC : N lines (512, 768 or 1024), LIVE of them live, REPS honest proofs; times go to stderr; with BUILD=DIR it builds and writes the data there, without running
# ENC 0: second stage. ENC 1: first stage, with the encrypted witness
cd "$(dirname "$0")"; N=$1; E=$4; T=${BUILD:-$(mktemp -d)}; mkdir -p $T; ulimit -s 262144; B=$((N/256))
bash ../../../shared/group-proof/build.sh $T/lift -DKS=64 -DFL_=19 -DLIST=1 -DLINES_=$N -DENC=$E -DQPB=$((B+E)) -DQPD=$(((26+5*E)*N/64+E*(B+6))) -DQPS=544 || exit 1
[ -x $T/lift ] || { echo "build of $T/lift failed" >&2; exit 1; }
python3 generate.py $N $2 5 $T/data && [ -z "$BUILD" ] && { $T/lift $T/data $3; rm -r "$T"; }
