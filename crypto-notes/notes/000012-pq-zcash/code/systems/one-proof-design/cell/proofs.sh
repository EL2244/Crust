#!/bin/sh
# proofs.sh build DIR [PART BLOCKS SHAPE] : builds the programs into DIR/bin, and writes DIR/circuit, prog, shape and fd
# proofs.sh make DIR TOTAL FIRST N OUT    : OUT.rec, OUT.txs and OUT.items for payments FIRST..FIRST+N-1 of one world of TOTAL, on one core
# proofs.sh apply DIR TOTAL TXS ITEMS     : applies the transactions as one block, without its proof; writes the items and prints the time
# proofs.sh alone DIR RECORDS             : the median time of checking one proof
# The first call for a TOTAL keeps the world's note tree in DIR.
set -e; H=$(cd "$(dirname "$0")" && pwd); W=$H/../../../shared/wallet-proof; D=$2; B=$D/bin
if [ $1 = make ]; then RAYON_NUM_THREADS=1 exec $B/wallet make $D $3 $4 $5 $6; fi
if [ $1 = apply ]; then r=$($B/cell apply 1 $3 $(cat $D/fd) $D/mints.$3 $4 $5); case $r in *Ok*) echo $r | grep -o '[0-9.]* ms';; *) echo $r; exit 1;; esac; exit; fi
if [ $1 = alone ]; then $B/check $D/prog -t $3 3 | grep -o '[0-9.]* ms' | head -1; exit; fi
mkdir -p $B
if [ ! -f $B/wallet ]; then
  RUSTFLAGS="-C target-cpu=native" cargo build -q --release --locked --manifest-path $H/Cargo.toml --target-dir $D/target
  cp $D/target/release/cell $B/; gcc -O3 -march=native -w -c $W/keccak8.c -o $B/keccak8.o
  id=$(cat $W/*.h $W/*.c $H/wallet.cpp | sha256sum | sed 's/\(.\{16\}\)\(.\{16\}\)\(.\{16\}\)\(.\{16\}\).*/0x\1,0x\2,0x\3,0x\4/')
  X="g++ -std=c++20 -O3 -march=native -fno-strict-aliasing -w -I$W"
  for p in emit check; do $X $W/$p.cpp $B/keccak8.o -o $B/$p & done
  $X -DWALLET_CODE_DIGEST=$id $H/wallet.cpp $B/keccak8.o $D/target/release/libonecell.a -lpthread -ldl -o $B/wallet; wait
fi
P=${3:-4}; S=${5:-0,26,10,1,193,2347,15,1}; echo $P $S > $D/shape
$B/cell circuit $P ${4:-1536} $D/circuit; $B/emit $D/circuit $S $D/prog | cut -d, -f1-3; $B/wallet fd $D > $D/fd
