#!/bin/bash
# build.sh [portable] : builds the programs and the two circuit files into work/. Needs g++ (C++20), gcc and cargo.
set -e; cd "$(dirname "$0")"; O=${OUT:-work}; mkdir -p "$O"; S=../../../shared; C=../../../systems/tower-specification/circuits
ARCH="-march=native"; [ "$1" = portable ] && ARCH="-mavx2 -mpclmul -DPORTABLE"
F="-O3 $ARCH -fno-strict-aliasing"; X="g++ -std=c++20 $F -Wall -Wno-parentheses -Wno-sign-compare -Wno-maybe-uninitialized -Wno-class-memaccess -Wno-ignored-attributes -Wno-enum-compare"
(cd "$S/shifted-keys"; CARGO_TARGET_DIR=${KEYS:-$OLDPWD/$O/keys} cargo build --release --locked -q); K=${KEYS:-$O/keys}/release/libshifted_keys.a
gcc $F -w -c $S/wallet-proof/keccak8.c -o "$O/keccak8.o" & p=$!; gcc $F -c $C/witness.c -o "$O/witness.o" & p="$p $!"
for f in lane_build lane_witness lane_prover; do $X -c $f.cpp -o "$O/$f.o" & p="$p $!"; done; for q in $p; do wait $q; done
A=("$O"/{lane_build,lane_witness,lane_prover,keccak8,witness}.o "$K" -lpthread -ldl)
g++ -std=c++17 -O2 $C/compile.cpp "$O/witness.o" -o "$O/compile" & p=$!
for f in ${PROGRAMS:-circuit/pack emit bench test}; do $X $f.cpp "${A[@]}" -o "$O/$(basename $f)" & p="$p $!"; done; for q in $p; do wait $q; done
while read name shape; do "$O/compile" circuit/$name.txt "$O/$name" > /dev/null; "$O/pack" $name "$O/$name" $shape; "$O/pack" $name "$O/$name" $shape hollow > /dev/null; "$O/emit" "$O/$name.link" "$O/$name.prog"; done < shapes.txt
