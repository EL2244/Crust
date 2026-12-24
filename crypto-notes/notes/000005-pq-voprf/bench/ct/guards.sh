#!/bin/bash
# guards.sh float     no floating point in the crates, the examples and client.wasm
# guards.sh landing   the examples under control-flow protection. On aarch64 they also run with their pages guarded, by the processor
#                     if it can and by the emulator that RUN names, such as 'qemu-aarch64 -cpu max,pauth-impdef=on'
# guards.sh record    both, stored as results/ct/guards-ARCH.txt
# For the architecture at hand, with tools/ct at the root of the repository.
set -eo pipefail; cd "$(dirname "$0")/../.."; kit=../../tools; out=$PWD/target/guards; arch=$(uname -m); target=$arch-unknown-linux-gnu
if [ $arch = aarch64 ]; then cpus=generic pads=-Zbranch-protection=bti,pac-ret; else cpus="x86-64 x86-64-v3" pads=-Zcf-protection=full; fi
build() { local d=$out/$1 f=$2; shift 2; RUSTFLAGS=$f cargo build -q --locked --release --target $target --target-dir $d "$@"; }
count() { sed "/accepted /d; s/^/COUNT $1: /"; }
# refused NAME REPORT COMMAND...: a control
refused() { if "${@:3}" > $out/log || ! grep -q "$2" $out/log; then echo "FAIL $1 is not refused"; exit 1; fi; echo "COUNT refused: $1"; }
wasm() { $(rustc --print target-libdir)/../bin/llvm-objdump -d $1 | cut -sf2 > $out/wasm.txt; ! grep -E 'f(16|32|64)' $out/wasm.txt | grep -v f32.select; }
land() { python3 $kit/ct/landing/landing.py --build $out $1 --run "${3:-}" --program -- $out/${2/\//\/$target/release/examples/}; }
mkdir -p $out
case $1 in
float)
    for cpu in $cpus; do
        build $cpu -Ctarget-cpu=$cpu -p sylvanite --examples
        python3 $kit/ct/float/float.py $(ls code/sylvanite/examples | sed "s|\(.*\).rs|$out/$cpu/$target/release/examples/\1|") --accept bench/ct/float.txt | count "$cpu, examples"
        # Without LTO the libraries hold all functions that are not generic, whether an example calls them or not.
        CARGO_PROFILE_RELEASE_LTO=false build $cpu-parts -Ctarget-cpu=$cpu --workspace --exclude sylvanite-wasm --all-features --lib
        python3 $kit/ct/float/float.py $out/$cpu-parts/$target/release/lib*.rlib | count "$cpu, libraries"
    done
    refused "an example without float.txt" ureq python3 $kit/ct/float/float.py $out/$cpu/$target/release/examples/token_client
    [ $arch = x86_64 ] || exit 0
    # The shared tool does not read wasm. LLVM lists every selection as f32.select.
    OUT=$out code/wasm/build.sh
    wasm $out/client.wasm; echo "COUNT client.wasm: $(wc -l < $out/wasm.txt) instructions, none in floating point"
    echo '#[unsafe(no_mangle)] pub fn f(x: u32) -> u32 { (x as f64 * 0.3) as u32 }' | rustc -O --target wasm32-unknown-unknown --crate-type cdylib -o $out/plant.wasm -
    refused "a product of doubles in wasm" f64.mul wasm $out/plant.wasm;;
landing)
    examples="session privacy_pass hardening" steps=
    make -s -C $kit/ct/landing OUT=$out
    build padded $pads -p sylvanite --examples -Zbuild-std=std,panic_abort
    build bare "" -p sylvanite --example session
    for x in $examples; do land step padded/$x > $out/$x.log & steps+=" $!"; done
    refused "a build without pads, in steps" nopad land step bare/session
    for p in $steps; do wait $p || { cat $out/*.log; exit 1; }; done
    for x in $examples; do sed -n 1p $out/$x.log | count steps; done
    [ $arch = aarch64 ] || exit 0
    for run in $(grep -qw bti /proc/cpuinfo && echo processor) ${RUN:+emulator}; do
        by=; [ $run = processor ] || by=$RUN
        for x in $examples; do land real padded/$x "$by" | sed -n 1p | count $run; done
        refused "a build without pads, by the $run" nopad land real bare/session "$by"
    done
    [ -n "${run:-}" ] || echo "SKIP nothing is enforced here";;
record)
    { bench/ct/guards.sh float && bench/ct/guards.sh landing; } | tee $out/record; if grep -q ^SKIP $out/record; then exit 1; fi
    sed 's/^COUNT //' $out/record | python3 $kit/check/record.py write guards results/ct/guards-$arch.txt PASS \
        Cargo.toml Cargo.lock rust-toolchain.toml code '!code/*/tests/*' '!code/wasm/js/*' bench/ct/guards.sh bench/ct/float.txt;;
*) exit 2;;
esac
