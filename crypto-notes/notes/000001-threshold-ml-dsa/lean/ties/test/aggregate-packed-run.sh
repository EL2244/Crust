#!/bin/bash
# aggregate-packed-run.sh: runs aggregate-packed.sh on the lists that the example dump-lists writes, which must have the sums of
# run/aggregate-lists.last. It needs cargo. Exit 0 is a pass, and aggregate-packed-run.last holds the output of one.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
(cd "$here/../../../code" && cargo run -q --release -p aggregate --example dump-lists "$work")
(cd "$work" && grep -v '^#' "$here/../../run/aggregate-lists.last" | sha256sum -c --quiet)
cd "$here" && bash aggregate-packed.sh "$work"
