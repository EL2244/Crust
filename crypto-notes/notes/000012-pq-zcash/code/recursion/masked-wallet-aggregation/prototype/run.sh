#!/bin/sh
# run.sh IMAGE RECORDS TABLE WORK : writes all the outputs. The three inputs come from ../circuit/.
set -e
here=$(cd "$(dirname "$0")" && pwd)
sh $here/tests.sh "$@"
sh $here/formats.sh "$@" > $here/formats.out
ONE="taskset -c 0" EIGHT="taskset -c 0-7" sh $here/times.sh "$@" > $here/times.out
python3 $here/summary.py $here/times.out > $here/summary.out
python3 $here/admission.py $here/times.out $here/../../../short-proofs/graded-tower-seal/proofs/costs1.out > $here/admission.out
