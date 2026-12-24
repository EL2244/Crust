#!/bin/bash
# verify.sh [BUDGET]: the generated files are what the generators write, the formulas pass the numerical tests, the status lines
# agree with the code, and (unless NO_LEAN is set) the proofs build and state what the formulas say.
cd "$(dirname "$0")/.." || exit 1
set -o pipefail; rc=0
python3 tools/gen_all.py --check | grep -v '^ok' || rc=1
python3 tools/check.py -q -n "${1:-12000}" || rc=1
python3 tools/check_status.py || rc=1
[ -n "$NO_LEAN" ] || python3 tools/compare_lean.py || rc=1
[ $rc = 0 ] && echo "passed${NO_LEAN:+ (without Lean)}" || echo FAILED
exit $rc
