#!/bin/bash
# proofs.sh OUT [PART ..] : payments on a synthetic chain, their wallet proofs, and the batches; parts: tower, seal, short
set -eo pipefail; here=$(cd "$(dirname "$0")"; pwd); T=$here/../../../systems/tower-specification; cd "$1"; shift; J=${JOBS:-$(nproc)}
for p in ${@:-tower seal short}; do echo "== $p"; case $p in
  tower) $T/target/graded/release/payments pay.tower payments=8192 | tail -2
    PAY=pay16384 bash $T/proofs/wallets.sh graded tower pay.tower 8192 records.tower $J 2> /dev/null
    python3 $T/proofs/blocks.py tower pay.tower records.tower blocks.tower 2;;
  seal) $T/target/graded/release/payments pay.seal payments=8192 branch=2 | tail -2
    PAY=pay16384 bash $T/proofs/wallets.sh seal seal pay.seal 8192 records.seal $J 2> /dev/null;;
  short) $T/target/release/payments pay.short | tail -2
    bash $T/proofs/wallets.sh circuits short pay.short 6144 records.short $J 2> /dev/null
    python3 $T/proofs/blocks.py short pay.short records.short blocks.short 2;;
esac; done
