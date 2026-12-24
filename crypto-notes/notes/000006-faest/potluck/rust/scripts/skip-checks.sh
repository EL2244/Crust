#!/bin/sh
# Tests the tests: makes the parties skip each named check and each named pad of the protocols in turn, and
# reports whether a fault sweep notices, only a targeted test, or no test, with the first tests that fail.
# Fails if no test notices some removal, or if the names differ from those in results/skip-checks.txt.
# An argument is a pattern for grep that selects among the names, or --store, which writes that file anew.
set -u
cd "$(dirname "$0")/.." || exit
export RUST_BACKTRACE=0
stored=results/skip-checks.txt pattern=${1:-}
[ "$pattern" != --store ] || pattern=
report=$(cargo test -q --release --tests 2>&1) || { echo "$report"; exit 1; }
sweeps='wire_faults insider_faults selective_failure rep3_keys shamir_keys rep3_presigning shamir_presigning
    signing rep3_signing_under_v3'
run() { TF_SKIP_CHECK=$check cargo test -q --release --tests -- --exact "$@" </dev/null 2>&1; }
# Prints up to three tests that fail, and nothing if all pass. A failure counts only if it comes again.
failing() {
    report=$(run "$@") && return
    names=$(echo "$report" | sed -n 's/^---- \(.*\) stdout ----$/\1/p' | sort | head -n 3 | paste -s -d ' ')
    run ${names:-"$@"} >/dev/null || echo "${names:-(a test program stopped)}"
}
checks=$(find crates -path '*/src/*' -name '*.rs' ! -path '*test*' -exec cat {} + | tr '\n' ' ' |
    grep -oE '(ensure|compare|[.:]pad[a-z_]*)\([^;{}]*"[^"]+",? *\)' | grep -oE '"[^"]+",? *\)$' | cut -d'"' -f2 |
    LC_ALL=C sort -u | grep -e "$pattern")
[ -n "$checks" ] || { echo "no checks found" >&2; exit 1; }
if [ $# -eq 0 ] && [ "$checks" != "$(cut -f2 $stored)" ]; then
    echo "the names in the source differ from those in $stored" >&2
    exit 1
fi
status=0 lines=
while read -r check; do
    kind=sweep tests=$(failing $sweeps)
    [ -n "$tests" ] || kind=targeted tests=$(failing $(printf -- '--skip %s ' $sweeps))
    [ -n "$tests" ] || kind='NOT NOTICED' status=1
    line=$(printf '%s\t%s\t%s' "$kind" "$check" "$tests")
    echo "$line"
    lines="$lines$line
"
done <<END
$checks
END
[ "${1:-}" != --store ] || [ $status -ne 0 ] || printf '%s' "$lines" >$stored
exit $status
