#!/bin/bash
# guards.sh float|targets|landing: no floating point in the crate; no build for big-endian or 32-bit pointers; its routines
# under control-flow protection (tools/ct at the root). targets and landing need the component rust-src. On aarch64 the tests run with their pages guarded, and RUN names an emulator.
set -e; cd "$(dirname "$0")/../code"; kit=../../../tools/ct; out=$PWD/target/guards; arch=$(uname -m); target=$arch-unknown-linux-gnu
if [ $arch = aarch64 ]; then more=,+sha2 cpus="neoverse-n1 neoverse-v1" pads=-Zbranch-protection=bti,pac-ret; else cpus="x86-64-v3 x86-64-v4" pads=-Zcf-protection=full; fi
if [ $1 = float ]; then
    for cpu in $cpus; do
        RUSTFLAGS="-Ctarget-cpu=$cpu -Ctarget-feature=+aes$more" cargo build -q --locked --release --target-dir $out/$cpu
        python3 $kit/float/float.py $out/$cpu/release/libfastfrodo.rlib | sed "s/^[0-9]/COUNT $cpu: &/"; [ ${PIPESTATUS[0]} = 0 ]
    done; exit
fi
if [ $1 = targets ]; then
    for other in aarch64_be-unknown-linux-gnu:neoverse-n1 aarch64-unknown-linux-gnu_ilp32:neoverse-n1 x86_64-unknown-linux-gnux32:x86-64-v3; do
        log=$(RUSTC_BOOTSTRAP=1 RUSTFLAGS=-Ctarget-cpu=${other#*:} cargo check --color never --locked --lib --target ${other%:*} \
            --target-dir $out -Zbuild-std 2>&1) || true
        grep -q '^error: fastfrodo supports only' <<< "$log" || { echo "not refused: ${other%:*}"; tail <<< "$log"; exit 1; }
        echo "COUNT refused: ${other%:*}"
    done; exit
fi
land() { python3 $kit/landing/landing.py --build $out "$@" | sed "/accepted/d; s/^/COUNT $1: /"; return ${PIPESTATUS[0]}; }
make -s -C $kit/landing OUT=$out
export RUSTC_BOOTSTRAP=1 RUSTFLAGS="-Ctarget-cpu=${cpus%% *} $pads"
cargo rustc -q --locked --release --lib --target $target --target-dir $out -Zbuild-std -- -Ccodegen-units=1 --emit obj=$out/crate.o
land read $out/crate.o --only $([ $arch = aarch64 ] && echo '_entry$' || echo ^fastfrodo_) | grep " $(grep -c "arch = .$arch" ../lean/kernels.toml) functions, 0 faults"
if [ $arch = aarch64 ] && objdump -r $out/crate.o | grep -E '26 +fastfrodo_' | grep -v _entry; then exit 1; fi
tests=$(cargo test --locked --release --tests --no-run --target $target --target-dir $out -Zbuild-std 2>&1 | sed -n 's/.*Executable.*(\(.*\))/\1/p')
land step --program -- ${tests%%$'\n'*} --test-threads=1 round_trip convention
# In this build a counter of the tests passes through the vector registers, which one test compares.
[ $arch != aarch64 ] || for t in $tests; do land real --run "${RUN:-}" --program -- $t --skip a_read_of_the_source; done
