#!/bin/sh
# commands.sh [TARGET].. >> results/commands.txt: the time that the checks of ../code/small take on this machine, and the versions of their tools.
# By default the targets of make check-all, then check-miri and check-kani.  Each runs in a copy of its own, JOBS (4) at a time; LOGS keeps their output.  Fails if a check fails.
note=$(cd "$(dirname "$0")/.." && pwd) top=$(mktemp -d) || exit 1
trap 'rm -rf "$top"' EXIT
export note top LOGS="${LOGS:-$top}"
echo "processor: $(lscpu | sed -n 's/^Model name: *//p' | head -1), ${JOBS:=4} checks at a time"
for v in cc clang go rustc valgrind qemu-aarch64 'cargo miri' 'cargo kani'; do { $v --version || $v version; } 2>/dev/null | sed -n "1s/^/$v: /p"; done
[ $# -gt 0 ] || set -- $(make -C "$note/code/small" -pn OUT="$top/list" 2>/dev/null | sed -n 's/^check-all: //p') check-miri check-kani
printf '%s\n' "$@" | xargs -P "$JOBS" -I@ sh -c '
    mkdir -p $top/@/code $top/@/proofs && cp -a $note/code/small $top/@/code && cp -a $note/formulas $top/@ && cp -a $note/proofs/tools-schedule $top/@/proofs || exit 1
    start=$(date +%s)
    env -u JOBS make -C $top/@/code/small @ >$LOGS/@.log 2>&1 && r=pass || r=fail
    echo "$(($(date +%s) - start)) s, $r: make @" >$top/@.line; rm -rf $top/@'
for t; do cat "$top/$t.line" || echo "no result: make $t"; done | tee "$top/all"
test "$(grep -c ', pass: ' "$top/all")" = $#
