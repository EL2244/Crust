#!/bin/bash
# run.sh GEN SCEN WORK [options of kit/ct/run.py]: the tools of kit/ct on the code printed in GEN. IMG: the folder of a binary for x86-64 (build "image").
H=$(dirname "$(realpath "$0")"); G=$1; S=$2; W=$3; shift 3; export PYTHONDONTWRITEBYTECODE=1; ulimit -S -s 1000000
exec python3 $H/../../../../kit/ct/run.py --gen "$G" --scen "$S" --calls $H --work "$W/w" --image "$IMG" "$@"
