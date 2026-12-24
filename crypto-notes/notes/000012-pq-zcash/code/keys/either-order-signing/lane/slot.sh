#!/bin/bash
# slot.sh: builds the slot program's tools into bin/, and runs its tests in work/slot. Output: slot.out
set -eo pipefail; cd "$(dirname "$0")"; mkdir -p bin work/slot; K=../../../shared; B=$PWD/$K/wallet-proof/batch/bin; T=$PWD/bin; W=$PWD/../link/work
[ -f $W/one.prog ] || bash ../link/build.sh > /dev/null
[ -f $B/check ] || bash $K/wallet-proof/batch/build.sh
S="$W/keys/release/libshifted_keys.a -lpthread -ldl"; X="g++ -std=c++20 -O2 -march=native -fno-strict-aliasing -w"
for f in slot_program slot_records slot_test; do $X $f.cpp $S -o bin/$f & done
$X slot_sample.cpp $W/{lane_build,lane_witness,lane_prover,keccak8,witness}.o $S -o bin/slot_sample & wait
[ "$1" = build ] && exit
cd work/slot; ulimit -s 65536; printf 'net 1\nbranch 1\n' > reg.txt; export OMP_NUM_THREADS=1
batch() { # program records live tiles: proves 64 slots without the lane, and checks the proof
  rm -f "$1.lane"; $B/format $1 3 $3 $4 4 "(1,16,14,13)(4,1,14,11)(4,3,14,11)" $1.kf > /dev/null; $B/compile $1.kf $1.pg > $1.log
  $B/prove_test $1.kf $2 $1.bin > /dev/null 2>&1; $B/check $1.kf $1.pg $1.bin | cut -d: -f1; }
{
for f in one many; do
  echo "== $f: the program run on values"; $T/slot_test $f
  echo "== $f: batches of 64 slots with one false constraint and admission off; with the constraint, and without it"
  $T/slot_program $f chains full > /dev/null
  $T/slot_test $f list | while read -r c; do
    $T/slot_program $f chains control - "$c" > /dev/null; F=$($T/slot_test $f "$c" r)
    printf '%-20s %s, %s\n' "$c" $(NOADM=1 FAULT=$F batch full r 2 4) $(NOADM=1 FAULT=$F batch control r 2 4)
  done
  echo "== $f: 64 groups with links and signed rows"
  $T/slot_sample $f $W/$f 64 links rows; $T/slot_program $f $W/$f.prog slot; $T/slot_records $f slot links rows r
  echo "batch: $(batch slot r 8 11)"
  n=$(( $(stat -c %s r) / 64 ))
  for q in 3:item 3000:key 30000:proof $((n - 4500)):"w (one) or rho (many)" $((n - 9000)):"u (one) or z1 (many)"; do
    cp r bad; printf '\x55' | dd of=bad bs=1 seek=${q%%:*} conv=notrunc status=none; echo "a byte of ${q#*:} changed: $($B/prove slot.kf bad 2> /dev/null)"; done
  echo "words of the batch verifier: $(head -1 slot.log | grep -o 'hints [0-9]*' | cut -d' ' -f2), and $(cp $W/$f.prog link; batch link r 8 11 > /dev/null; head -1 link.log | grep -o 'hints [0-9]*' | cut -d' ' -f2) for the link alone"
done
} | tee ../../slot.out
