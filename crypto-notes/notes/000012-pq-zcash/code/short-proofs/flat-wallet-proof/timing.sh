#!/bin/bash
# timing.sh DIR [row..] : the steps of timing.py in order, for all rows or for those named. Times are taken on the first allowed core, and the last miners' table on six.
set -e; [ -n "$1" ] || { echo "timing.sh DIR [row..]" >&2; exit 2; }
H=$(cd "$(dirname "$0")"; pwd); T=$H/../../systems/tower-specification; mkdir -p "$1"; D=$(realpath "$1"); shift; t(){ python3 "$H/timing.py" $1 "$D" "${@:2}"; }
read -a C < <(python3 -c 'import os; print(*sorted(os.sched_getaffinity(0))[:6])'); on(){ echo; echo "== $1"; taskset -c $2 python3 "$H/timing.py" ${1%%,*} "$D" "${@:3}"; }
{ bash "$T/proofs/build.sh"; sh "$T/circuits/make.sh" "$D/files"; t payments "$D/files"; t build "$@"; } > /dev/null
grep -m1 'model name' /proc/cpuinfo; echo; echo == make; t make "$@"; t build "$@"
on wallet $C "$@"; on avx2 $C "$@"; on "miner, one core" $C "$@"; on "miner, six cores at once" $(IFS=,; echo "${C[*]}") "$@"; on block $C "$@"
