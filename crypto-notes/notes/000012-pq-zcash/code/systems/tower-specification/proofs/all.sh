#!/bin/bash
# all.sh WORK [PAYMENTS] : builds the programs, and makes in WORK the folders circuits, files, payments and blocks, and the file records
set -eo pipefail; here=$(cd "$(dirname "$0")"; pwd); image=$here/../../proof-tower-machine-checks/image; n=${2:-6144}; mkdir -p $1; cd "$1"; ulimit -s 65536
bash $image/tools.sh; bash $here/build.sh
sh $here/../circuits/make.sh circuits > /dev/null
python3 $image/compile.py $image/main.txt circuits files | tail -1
$here/../target/release/payments payments payments=$n | tail -3
bash $here/wallets.sh circuits files payments $n records 2> /dev/null
OMP_NUM_THREADS=1 python3 $here/blocks.py files payments records blocks
