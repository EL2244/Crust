#!/bin/sh
# Checks threshold signatures with the reference verifier.
#
#     sh scripts/reference.sh MQOM_TREE
#
# MQOM_TREE is the reference code of MQOM 3.0 (see vectors/README.md of this note). Each signature must be
# accepted on its message and rejected on another one.
set -eu
tree=$(realpath "$1")
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cargo run -q --locked --release -p mqom-threshold --example signatures "$work"
printf 'another message' >"$work/other"
verdict() {
    status=0
    "$@" || status=$?
    case $status in 0) echo accepted ;; 1) echo rejected ;; *) echo "failed ($status)" ;; esac
}
failures=0
for signature in "$work"/*.sig; do
    stem=${signature%.sig}
    run=$(basename "$stem")
    verifier=$work/verify-${run%%.*}
    [ -x "$verifier" ] || sh ../code/reference/build_mqom.sh "$tree" "${run%%.*}" "$verifier"
    own=$(verdict "$verifier" "$stem.pk" "$stem.msg" "$signature")
    other=$(verdict "$verifier" "$stem.pk" "$work/other" "$signature")
    printf '%-42s %s; on another message %s\n' "$run" "$own" "$other"
    [ "$own $other" = "accepted rejected" ] || failures=$((failures + 1))
done
[ $failures = 0 ]
