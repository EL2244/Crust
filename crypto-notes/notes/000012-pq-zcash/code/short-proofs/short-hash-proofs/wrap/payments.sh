#!/bin/bash
# payments.sh: the tower's circuit files and the wallet proofs of eight payments, in work/tower
set -e
cd "$(dirname "$0")"
S=$(realpath ../../../systems); P=$S/tower-specification; I=$S/proof-tower-machine-checks/image
mkdir -p work/tower; cd work/tower; ulimit -s 65536
bash "$I/tools.sh"; bash "$P/proofs/build.sh"
sh "$P/circuits/make.sh" circuits
python3 "$I/compile.py" "$I/main.txt" circuits files
"$P/target/release/payments" payments payments=8
bash "$P/proofs/wallets.sh" circuits files payments 8 records
