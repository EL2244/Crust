#!/bin/bash
# run.sh build OUT CPU    links OUT/CPU/@/wide.so with the toolchain and flags of code/; CPU: x86-64, x86-64-v3, x86-64-v4, generic
# run.sh taint OUT CPU [options of steptaint.py]    on a processor with AVX-512, VAES and VPCLMULQDQ; MXCSR is 0x1fbf at entry
# run.sh registers OUT CPU                          lists the registers in which each operation leaves secrets
set -e -o pipefail; here=$(cd "$(dirname "$0")" && pwd); ct=${CT:-$here/../../../../../tools/ct}; mkdir -p "$2/$3"; out=$(realpath "$2/$3")
case $1 in
build) target=$(uname -m)-unknown-linux-gnu; cd "$here/../../../code"
    cargo build --locked --release --manifest-path "$here/Cargo.toml" --target $target --target-dir "$out/target" \
        --config "target.$target.rustflags = ['-Ctarget-cpu=$3', '--cfg=valgrind', '--cfg=adapter']"
    bash "$ct/link.sh" "$out" wide "$out/target/$target/release/libct_wide.a" -lpthread -ldl -lm ;;
taint) shift 3; export STEPTAINT_PLACE=0,0,0,1fbf
    for flag in avx512f vaes vpclmulqdq; do grep -qw $flag /proc/cpuinfo || { echo "INCOMPLETE: this processor has no $flag"; exit 3; }; done
    make -s -C "$ct/steptaint" OUT="$out/build"
    python3 "$ct/steptaint/steptaint.py" "$out/0/wide.so" --build "$out/build" --accept "$here/accept.txt" "$@" | tee "$out/taint.txt"
    ! grep -q '^not used: wide clmul planted' "$out/taint.txt" ;;
registers) make -s -C "$ct/scan" OUT="$out/build"  # fails only if an operation does not run or its scan is empty
    python3 "$ct/scan/scan.py" "$out/0/wide.so" --build "$out/build" --accept <(echo .) |
        sed -n '/^FAIL\|^ *empty:/p; s/^ok *\([^:]*\):.*/\1/p; s/accepted \(\(unsteady-\)\?\(registers\|vectors\)\|few\):/\1:/p' ;;
esac
