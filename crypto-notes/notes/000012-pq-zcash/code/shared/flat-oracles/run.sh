#!/bin/bash
# bash run.sh : rewrites the outputs of the scripts that read block_proof_sizes.json and wallet_figures.json
set -e; cd "$(dirname "$0")/../.."
run(){ (cd "$1"; python3 "$2.py" > "$2.out"); }
run quantum-proofs/quantum-ledger-reductions/readings varying_fill
run quantum-proofs/flat-ledger-quantum-variants larger_payments
run systems/flat-ledger-theorems-details/sizing joint_time
run systems/flat-ledger-memos prices
bash quantum-proofs/quantum-ledger-reductions-set/honest-work/run.sh
