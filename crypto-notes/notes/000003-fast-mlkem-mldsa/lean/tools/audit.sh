#!/bin/bash
# audit.sh [MODULE..]: the C and assembly files are those that the compiled modules read, all or those named, and the stored programs
# are new readings of them (tools/Audit.lean).
cd "$(dirname "$0")/.." && t=$(mktemp) || exit 1; e=0; trap 'rm "$t"' EXIT
run() { lake env .lake/build/bin/audit --modules "$@" >> "$t" || e=1; }
lake build audit > /dev/null || exit 1
if [ $# -gt 0 ]; then run "$@"; else # the modules under Solution together, each of the others with what it imports
  run Solution
  for m in $(find Spec TCB Gen Witness Proof -name '*.lean' | sed 's,/,.,g; s,.lean$,,' | sort); do grep -qx "module $m" "$t" || run $m; done
fi
grep -v '^module ' "$t"; exit $e
