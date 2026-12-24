#!/bin/bash
# setup.sh: prepares the tools (once per machine) and this clone. Safe to run again.
set -euo pipefail
cd "$(dirname "$0")/.."
tools/toolchain.sh
tools/lk env true
[ "$(tools/lk env lean --githash)" = "$(sed -n '/^\[lean/,/^$/s/^commit = "\(.*\)"/\1/p' tools/pins.toml)" ] || { echo "setup: lean is not the pinned commit" >&2; exit 1; }
echo "setup: OK"
