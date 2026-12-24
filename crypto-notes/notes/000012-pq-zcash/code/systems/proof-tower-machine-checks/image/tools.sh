#!/bin/bash
# tools.sh : builds the programs that compile.py calls
set -e; C=$(cd "$(dirname "$0")/../../.."; pwd)
bash $C/shared/wallet-proof/build.sh & p="$p $!"
bash $C/shared/wallet-proof/batch/build.sh & p="$p $!"
bash $C/short-proofs/short-tower-block/build.sh block-proof compile-client compile-client-hooks & p="$p $!"
for q in $p; do wait $q; done
