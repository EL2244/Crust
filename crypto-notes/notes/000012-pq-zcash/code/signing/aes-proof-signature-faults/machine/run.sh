#!/bin/bash
# bash run.sh > run.out : the schedule, then nine variants that each drop one protective rule (J = processes)
cd "$(dirname "$0")" || exit 1; for v in "" pad tight noiseblank noisecut outblank outbit w1early t0 short; do PYTHONHASHSEED=0 python3 machine.py $v || exit 1; done
