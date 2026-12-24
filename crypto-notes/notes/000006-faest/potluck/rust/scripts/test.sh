#!/bin/sh
# Runs the tests.
#
#   scripts/test.sh            unit, known-answer and fault-injection tests, with short fault sweeps
#   scripts/test.sh thorough   the same, with sweeps of up to ten minutes each, and the tests of clearing with link-time optimisation
#
# Further arguments go to cargo test, for example: scripts/test.sh quick -p tf-rep3 -- --nocapture
set -eu
cd "$(dirname "$0")/.."
mode=${1:-quick}
[ $# -eq 0 ] || shift
if [ $# -eq 0 ]; then
    python3 tools/test_bench.py
    set -- --workspace
fi

case $mode in
quick)
    exec cargo test --release --no-fail-fast "$@"
    ;;
thorough)
    export TF_FAULT_SECONDS="${TF_FAULT_SECONDS:-600}"
    cargo test --profile measure --workspace residue
    case " $* " in *" -- "*) ;; *) set -- "$@" -- ;; esac
    exec cargo test --release --no-fail-fast "$@" --nocapture
    ;;
*)
    echo "usage: $0 [quick|thorough] [cargo test arguments]" >&2
    exit 2
    ;;
esac
