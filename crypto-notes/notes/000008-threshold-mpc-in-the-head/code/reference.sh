#!/bin/sh
# Check threshold signatures with the reference verifiers of the two teams.
#
#     sh reference.sh MQOM_TREE SDITH_TREE [SET ...]
#
# The trees are the reference code of MQOM 3.0 and of SDitH 3.0 (see ../vectors/README.md).
# Each signature must be accepted on its message and rejected on another one.
set -e
cd "$(dirname "$0")"
mqom=$(realpath "$1"); sdith=$(realpath "$2"); shift 2
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
python3 threshold.py --write "$work/signatures" "$@" > /dev/null
printf 'another message' > "$work/other.msg"
verdict() {
    status=0; "$@" || status=$?
    case $status in 0) echo accepted ;; 1) echo rejected ;; *) echo "failed ($status)" ;; esac
}
total=0; accepted=0; rejected=0
for sig in "$work"/signatures/*.sig; do
    stem=${sig%.sig}; run=$(basename "$stem"); name=${run%%.*}
    verifier="$work/verify-$name"
    if [ ! -x "$verifier" ]; then
        case $name in
            mqom-*)  sh reference/build_mqom.sh "$mqom" "$name" "$verifier" > /dev/null ;;
            sdith-*) sh reference/build_sdith.sh "$sdith" "$name" "$verifier" > /dev/null ;;
        esac
    fi
    own=$(verdict "$verifier" "$stem.pk" "$stem.msg" "$sig")
    other=$(verdict "$verifier" "$stem.pk" "$work/other.msg" "$sig")
    if [ "$own" = accepted ]; then accepted=$((accepted + 1)); fi
    if [ "$other" = rejected ]; then rejected=$((rejected + 1)); fi
    total=$((total + 1))
    printf '%-36s %s; on another message %s\n' "$run" "$own" "$other"
done
echo "$accepted of $total accepted, $rejected of $total rejected on another message"
[ "$accepted" = "$total" ] && [ "$rejected" = "$total" ]
