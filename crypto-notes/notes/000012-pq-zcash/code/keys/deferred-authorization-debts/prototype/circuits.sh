#!/bin/sh
# circuits.sh DIR: lays out both registries, in DIR/debts and DIR/alone
set -e; : "${1:?usage: circuits.sh DIR}"
here=$(cd "$(dirname "$0")" && pwd); cd "$here"; cargo build -q --release; cd - > /dev/null
for v in debts alone; do
  mkdir -p "$1/$v"
  xz -dc "$here/../../../shared/recursive-proof/parts.tar.xz" | tar -x -C "$1/$v" --exclude cube-root --exclude unique
done
xz -dc "$here/parts.tar.xz" | tar -x -C "$1"   # the parts that differ from the recursive design's
for v in debts alone; do echo $v; "${CARGO_TARGET_DIR:-$here/target}/release/lay" "$1/$v" $v; done
