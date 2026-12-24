#!/bin/bash
# run.sh [SECONDS [SEED]]   builds, runs fifteen processes for SECONDS (60) into build/out/, prints the totals, and fails on a difference
# run.sh plant [JOBS]       plants faults, and prints for each what notices it (hours)
# Needs "make aws-lc.so" in the directory above, gcc, clang and cargo; planting also needs go on AArch64.
set -e
cd "$(dirname "$0")"
S=$(cd ../../code/small && pwd) A=$(cd "${BUILD:-../build}/aws-lc" && pwd) arch=$(uname -m | sed s/arm64/aarch64/)
mkdir -p build && cd build
F="-O2 -std=c99 -D_DEFAULT_SOURCE -D_DARWIN_C_SOURCE -fPIC -shared -I$S/c"
[ "$(uname)" = Darwin ] || F="$F -Wl,-Bsymbolic" R=-Wl,-Bsymbolic,--exclude-libs,ALL
cc -O2 -isystem $A/include -I$S/c -I$S/tests -o diff ../diff.c $A/libcrypto.a -lpthread -ldl
cc -O2 -isystem $A/include -fPIC -shared -fvisibility=hidden $R -o ref.so ../ref.c $A/libcrypto.a -lpthread
for c in gcc clang; do
    $c $F -o $c.so $S/c/*.c $S/asm/machine_$arch.S
    $c $F -O3 -DFASTP_NO_ASM -o $c-noasm.so $S/c/*.c
done
for f in asm:true noasm:false; do
    mkdir -p shim-${f%:*}
    printf '[package]\nname = "shim"\nedition = "2021"\n[lib]\npath = "../../shim.rs"\ncrate-type = ["cdylib"]\n[dependencies]\nfastp = { path = "%s", default-features = %s }\n[workspace]\n' \
        $S ${f#*:} >shim-${f%:*}/Cargo.toml
    cargo build -q --release --manifest-path shim-${f%:*}/Cargo.toml --target-dir shim-${f%:*}/target
    cp shim-${f%:*}/target/release/libshim.[sd]* . && mv libshim.[sd][oy]* rust-${f%:*}.so && rm -f libshim.d
done
for b in 384 521; do [ -s y$b.bin ] || python3 ../points.py $b >y$b.bin; done
cp $S/testdata/slow.txt .
[ "$1" != plant ] || exec python3 ../plant.py $S "${2:-$(nproc)}"

# Eight processes for what the core selects, four for all CPU feature words that it can run, three for the other methods and layouts.
own="./gcc.so:d ./clang.so:d ./rust-asm.so:d ./gcc.so:n"
all="./gcc.so ./clang.so ./rust-asm.so ./gcc-noasm.so:p ./clang-noasm.so:p ./rust-noasm.so:p"
for m in 1 2 3 4 5 6 7 8 9 10 0x100 0x200 0x300 0x400 0x500 0x207 0x509; do methods="$methods ./gcc.so:d:$m ./rust-asm.so:d:$m ./clang-noasm.so:p:$m"; done
rm -rf out && mkdir -p out/this
for i in $(seq 15); do
    if [ $i -le 8 ]; then l=$own; elif [ $i -le 12 ]; then l=$all; else l=$methods; fi
    ./diff $((${2:-$RANDOM$RANDOM} + i)) "${1:-60}" out/this/o$i $l >out/this/o$i.log &
    started="$started $!"
done
status=0
for p in $started; do wait $p || status=1; done
cat out/this/*.wrong
python3 ../sum.py out
exit $status
