#!/bin/bash
# run.sh TOWER CIRCUITS : writes ledger.out and times.out. TOWER holds the parts of the tower's circuit file, and CIRCUITS its witness programs,
# as IMAGE and CIRCUITS of ../../../systems/tower-specification/tower.sh. The programs of the link, the lane and the tower must be built.
set -e; T=$(realpath "${1:?usage: run.sh TOWER CIRCUITS}"); C=$(realpath "${2:?usage: run.sh TOWER CIRCUITS}"); cd "$(dirname "$0")"; mkdir -p bin work; W=$PWD/../link/work; H=../../../systems/tower-specification/circuits/history/bin
cargo build --release --locked -q
g++ -std=c++20 -O3 -march=native -fno-strict-aliasing -fopenmp -w provers.cpp "$W"/{lane_build,lane_witness,lane_prover,keccak8,witness}.o $H/history4096.o \
  "$W"/keys/release/libshifted_keys.a -lpthread -ldl -o bin/provers
../lane/bin/slot_program one "$W/one.prog" work/slot > /dev/null
python3 ../lane/files.py "$T" work/slot work/image > /dev/null
ulimit -s 65536
L() { target/release/either-order-ledger bin/provers "$C" work/image "$W/one"; }; export IMAGE=$PWD/work/image
{ HOSTS=4 SCRATCH=$PWD/work/scratch L; echo; HOSTS=4 SINGLE=1024 SCRATCH=$PWD/work/scratch L; } > ledger.out 2> /dev/null
{ grep -m1 'model name' /proc/cpuinfo; SINGLE=48 L > /dev/null; } > times.out 2>&1
