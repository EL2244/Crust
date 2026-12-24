#!/bin/sh
# Times the cell prototype in both hash modes, in turn and on one core; writes standard/*.out and keyed/*.out.
# Arguments select programs (default: all).
cd "$(dirname "$0")"; here=$PWD; src=$here/../../../shared/cell-prototype; T=${CARGO_TARGET_DIR:-$src/target}
export RAYON_NUM_THREADS=1
for m in standard keyed; do
  flags="-C target-cpu=native"; [ $m = keyed ] && flags="$flags --cfg keyed"
  (cd "$src" && RUSTFLAGS=$flags CARGO_TARGET_DIR=$T/$m cargo build -q --release --workspace 2> /dev/null) || exit 1
done
# shapes: cell at the least and greatest depth, then the same with the line signature
shape() { case $1$2 in
  standard0) echo 10,50,1,1,8,1,224,6,12,41,19,4,11,17,20/43,351,4@1;;
  standard1) echo 10,50,1,1,8,1,232,6,12,41,20,4,12,16,14/50,387,3@2;;
  standard2) echo 10,50,1,1,8,1,148,6,12,38,18,4,11,16,19/32,242,2@1;;
  standard3) echo 10,50,1,1,8,1,152,6,12,38,19,4,11,17,17/29,321,3@2;;
  keyed0) echo 10,26,1,1,8,0,336,5,13,40,14,4,13,15,17/74,590,4@1;;
  keyed1) echo 10,26,1,1,8,0,352,5,13,40,16,4,13,15,18/77,605,4@2;;
  keyed2) echo 9,26,1,1,8,0,248,5,13,37,17,4,11,18,17/44,432,3@1;;
  keyed3) echo 9,26,1,1,8,0,256,5,13,37,18,4,11,18,18/45,445,4@2;;
esac; }
start() { for m in standard keyed; do mkdir -p $m; grep -m1 'model name' /proc/cpuinfo > $m/$1.out; done; }
# go FILE PROGRAM ARGS: S0 to S3 stand for the mode's shapes
go() { f=$1; p=$2; shift 2
  for m in standard keyed; do
    a=$(for x in "$@"; do case $x in S?) shape $m ${x#S};; *) echo $x;; esac; done)
    echo "== $p" $a >> $m/$f.out; $T/$m/release/$p $a >> $m/$f.out
  done; }
for what in ${@:-bench_cell bench_line bench_nodes bench_proofs bench_stamp bench_native kem}; do
  start $what
  case $what in
    bench_cell) for i in 1 2 3; do go $what bench_cell ap S0 0 1; go $what bench_cell ap S1 1 1; go $what bench_cell ap S0 0 512; done;;
    bench_line) for i in 1 2 3; do go $what bench_cell line S2 0 1; go $what bench_cell line S3 1 1; go $what bench_cell line S2 0 512; done;;
    bench_nodes) go $what bench_nodes ap S0 15;;
    bench_proofs) go $what bench_proofs ap S0 5 193000; go $what bench_proofs ap S0 5 5800000;;
    bench_stamp) go $what bench_stamp S0 S1 pair;;
    bench_native) go $what bench_native 193000 1930000 5800000;;
    kem) for k in l34 l35 mk; do go $what kem $k; done;;
  esac
done
