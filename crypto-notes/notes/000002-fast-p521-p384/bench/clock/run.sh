#!/bin/bash
# run.sh OUTDIR "CORES" SECONDS EXPERIMENT [adapters...]: one process per core, OUTDIR/NAME-CORE.csv (NAME = $TAG or EXPERIMENT).
# The file of a process that failed is removed; the exit code is 1 if all failed.
O=$1; C=$2; S=$3; M=$4; shift 4; mkdir -p "$O"
for c in $C; do f=$O/${TAG:-$M}-$c.csv; "$(dirname "$0")/clock" $M $c $S "$@" > "$f" || rm "$f" & done; wait
for c in $C; do [ -e "$O/${TAG:-$M}-$c.csv" ] && exit 0; done; exit 1
