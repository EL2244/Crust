#!/bin/bash
# build.sh [DIR [PROGRAM...]]: builds all programs, or the named ones, into DIR (default build beside this script). JOBS sets the number of parallel compilations. Needs g++, clang++, cargo, OpenSSL and GMP.
S=$(cd "$(dirname "$0")" && pwd); B=${1:-$S/build}; shift; W=" $* "; J=${JOBS:-1}; mkdir -p $B/node; cd "$B" || exit
exec 9> lock; flock 9   # several scripts may share DIR, so one at a time brings the common files up to date
cp -u $S/node/* $S/../../shared/wide-field/*.h node
[ node/poseidon_constants.h -nt node/poseidon_constants.py ] || { python3 node/poseidon_constants.py > constants && mv constants node/poseidon_constants.h; } || exit 1
cp -ru $S/slot-kem .; (cd slot-kem || exit; RUSTFLAGS="-C target-cpu=native" cargo build -q --release || exit 1) || exit 1
for k in kernels mask_kernels; do [ $k.o -nt $S/node/$k.cpp ] || clang++ -O3 -march=native -mprefer-vector-width=512 -DFASTMUL -w -c node/$k.cpp || exit 1; done
exec 9>&-
b(){ o=$1; m=$2; shift 2; [[ $W = "  " || $W = *" $o "* ]] || return; while [ $(jobs -r | wc -l) -ge $J ]; do wait -n; done; rm -f "$o"; built="$built $o"
  g++ -std=gnu++17 -O3 -march=native -DFASTMUL -w -fno-strict-aliasing "$@" $m.cpp kernels.o mask_kernels.o slot-kem/target/release/libslot_kem.a -lcrypto -lgmpxx -lgmp -lpthread -ldl -o $o & }
FULL="-DREAL -DLGE=12 -DGAP=128 -DXG_=64"; SMALL="-DLGE=5 -DGAP=8 -DXG_=4"; TREE="-DGAPS -DVALTREE -DCD=16 -DCHUNK=1024"
b end_to_end node/end_to_end $FULL; b end_to_end_gaps node/end_to_end $FULL $TREE; b end_to_end_stock node/end_to_end $FULL -DSTOCK -DSJN=0 -DNXL=18
b end_to_end_stamp node/end_to_end $FULL -DSTAMPRULE; b attacks_stamp_mock node/attacks -DSTAMPRULE; b attacks_stamp node/attacks -DREAL -DSTAMPRULE
b mutation node/end_to_end -DMUT; b wallet_chain node/wallet_chain $FULL; b gap_files node/gap_files -DREAL -DGAPS
b attacks_mock node/attacks; b attacks node/attacks -DREAL; b attacks_gaps_mock node/attacks $TREE; b attacks_gaps node/attacks -DREAL $TREE
b joint node/joint -DREAL; b refusals node/refusals -DREAL; b unlink_controls node/unlink_controls -DREAL
b delivery node/delivery $SMALL -DREAL; b device_costs node/device_costs $SMALL -DMOCKNAME; b fuzz node/fuzz $SMALL -DMOCKNAME
wait; for o in $built; do [ -x $o ] || exit 1; done
