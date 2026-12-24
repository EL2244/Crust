#!/bin/sh
# run.sh [DIR]: builds the workspace and writes the outputs. DIR receives the application constraints p.ID, the circuit files and a chain.
set -e; D=${1:-target/files}; export RUSTFLAGS="-C target-cpu=native" PLANT=1; ulimit -s 65536; mkdir -p $D; xz -dc parts.tar.xz | tar -x -C $D
cargo run -q --release --bin circuit_files $D > circuit_files.out
cargo run -q --release --bin capped_merge $D chain
r() { cargo run -q --release --features nodes/hooks --bin "$@"; }; m() { r capped_merge $D "$@"; }
m sizes > sizes.out
{ m rules; for c in node.rank.less node.rank.top node.rank.range,obj.rank node.root node.acc td.public td.preimage,td.upper obj.decide list.order list.some; do echo "deleted $c: $(DELETE=$c m rules | grep 'accepted true' | grep -v honest | cut -d: -f1 | tr '\n' ';')"; done; } > rules.out
m edges > edges.out
m complete 100 > complete.out
m block 910 | grep -v ' s (' > block.out
m views > views.out
{ DECODE=hwl m decode
  echo "one error too many"; DECODE=w MORE_ERRORS=1 m decode
  echo "dimension - 1 points kept"; DECODE=w KEPT=1 m decode
  echo "dimension points kept"; DECODE=w KEPT=2 m decode; } > decode.out
r planner > planner.out
