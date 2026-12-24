#!/bin/sh
# usage: [JOBS=4] sh check.sh [FOLDER..]   runs the programs of the folders (all, and ../programs, if none is named) and compares their output with out/
cd "$(dirname "$0")" || exit 1
if [ "$1" = --one ]; then
    s=$(date +%s); log=$(CHECK=1 sh "$2/run.sh" 2>&1) && r=ok || r=FAILED
    echo "$r $2, $(($(date +%s) - s)) s"; [ -z "$log" ] || echo "$log" | sed 's/^/    /'; [ $r = ok ]; exit
fi
[ $# -gt 0 ] || set -- $(dirname */run.sh ../programs/run.sh)
printf '%s\n' "$@" | xargs -P "${JOBS:-1}" -n 1 sh ./check.sh --one
