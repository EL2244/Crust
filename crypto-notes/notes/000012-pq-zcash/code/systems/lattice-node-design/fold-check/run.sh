#!/bin/bash
# run.sh [DIR]: builds tables.cpp in DIR (default ../build) for seven configurations, and writes tables.out and bounds.out.
S=$(cd "$(dirname "$0")" && pwd); B=${1:-$S/../build}; bash $S/../build.sh $B none || exit 1; cd "$B" || exit 1; ulimit -s 65536; export FIXED_SEED=1
TREE="-DGAPS -DVALTREE -DCD=16 -DCHUNK=1024"; STD="-DSTOCK -DSJN=0 -DNXL=18"
one(){ n=$1; shift; g++ -std=gnu++17 -O2 -march=native -DFASTMUL -w -fno-strict-aliasing -DREAL "$@" -Inode $S/tables.cpp kernels.o mask_kernels.o slot-kem/target/release/libslot_kem.a -lcrypto -lgmpxx -lgmp -lpthread -ldl -o tables_$n || exit 1
  { echo "== $n"; ./tables_$n structure; ./tables_$n cases | python3 $S/verifier.py; } > tables_$n.txt; :; }
pids=""; one default & pids="$pids $!"; one no_cap -DNOCAP & pids="$pids $!"; one profile_n -DGAPS & pids="$pids $!"; one profile_n_plus $TREE & pids="$pids $!"; one ranked -DSTAMPRULE & pids="$pids $!"; one standard $STD & pids="$pids $!"; one standard_n_plus $STD $TREE & pids="$pids $!"; for p in $pids; do wait $p || exit 1; done
{ echo "== default, with one check deleted"; for k in $(seq 0 44); do echo "check $k deleted, noticed in:$(./tables_default without $k | python3 $S/verifier.py | sed -n 's/^FAIL.*equations//p')"; done; } > tables_deleted.txt
cat tables_{default,no_cap,profile_n,profile_n_plus,ranked,standard,standard_n_plus,deleted}.txt > $S/tables.out
python3 $S/bounds.py > $S/bounds.out
