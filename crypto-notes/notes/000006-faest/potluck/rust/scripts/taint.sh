#!/bin/sh
# Looks for branches and memory addresses that depend on secrets; see docs/testing.md.
#
#   scripts/taint.sh [msan [CPU]]             LLVM code, with MemorySanitizer
#   scripts/taint.sh memcheck [CPU [PROFILE]] machine code, with Valgrind's Memcheck
#
# CPU is a target of rustc, by default skylake, or for msan skylake-avx512 if this machine runs it.
# PROFILE is measure, which the demo uses, or release. The sites found are compared with
# tools/taint/public.txt and with the column of this run in results/taint.tsv, which STORE=1 writes instead.
# It needs the compiler of rust-toolchain.toml, for msan its component rust-src and addr2line, and for
# memcheck Valgrind.
set -eu
cd "$(dirname "$0")/.."
root=$PWD tool=${1:-msan}
case $tool in
msan) cpu=${2:-skylake$(grep -q avx512vl /proc/cpuinfo && echo -avx512 || true)} profile=release ;;
memcheck) cpu=${2:-skylake} profile=${3:-measure} ;;
*) echo "usage: $0 [msan [CPU] | memcheck [CPU [PROFILE]]]" >&2 && exit 2 ;;
esac

# A copy of the workspace gets a second program, tools/taint/library.rs.
work=$root/target/taint/$tool-$cpu-$profile
rm -rf "$work/crates" "$work/run"
mkdir -p "$work/run/marks" "$work/run/sites"
cp -rp Cargo.toml Cargo.lock crates "$work"
mkdir -p "$work/crates/tf-cli/src/bin/library"
cp -p tools/taint/marks.rs tools/taint/sites.rs "$work/crates/tf-cli/src/bin/library"
cp -p tools/taint/library.rs "$work/crates/tf-cli/src/bin/library/main.rs"
export TAINT_MARKS="$work/run/marks" CARGO_TARGET_DIR="$work/target"
build="cargo build --quiet --locked --profile $profile -p tf-cli --target x86_64-unknown-linux-gnu"
programs=$work/target/x86_64-unknown-linux-gnu/$profile

if [ $tool = msan ]; then
    # The one intrinsic that the sanitizer cannot follow is replaced, and tfaest gets the tracker.
    cd "$work"
    grep -rl _ternarylogic_ crates | xargs sed -i -E 's/_mm[0-9]*_ternarylogic_epi64::</tf_core::ternary::&/g'
    # A negation keeps the mark on the lowest bit only, and shifts spread it over the mask.
    sed -i 's/black_box(u64::from(bit)).wrapping_neg()/(black_box(u64::from(bit) << 63) as i64 >> 63) as u64/' \
        crates/tf-core/src/ct.rs
    cat "$root/tools/taint/ternary.rs" >>crates/tf-core/src/lib.rs
    # What the coordinator and a party tell each other is public: the coordinator is not trusted.
    wire=crates/tf-cli/src/service/wire.rs
    sed -i -E 's/link.recv\(&mut (\w+)\)\?;/& unsafe { __msan_unpoison(\1.as_ptr(), \1.len()) };/' $wire
    echo 'unsafe extern "C" { fn __msan_unpoison(start: *const u8, length: usize); }' >>$wire
    printf '#[path = "bin/library/%s.rs"]\nmod %s;\n' marks marks sites sites >>crates/tf-cli/src/main.rs
    wrapped=$(printf -- ',--wrap=%s' getentropy read pread64 write pwrite64 send recv clock_gettime setsockopt \
        bcmp memcmp __msan_warning)
    RUSTC_BOOTSTRAP=1 RUSTFLAGS="-Ctarget-cpu=$cpu -Cforce-frame-pointers -Crelocation-model=static \
        --cfg taint -Zcrate-attr=feature(sanitize) -Aunused-features -Zsanitizer=memory -Zsanitizer-recover=memory \
        -Cllvm-args=-msan-eager-checks=0 \
        -Cllvm-args=-msan-poison-stack=0 -Cllvm-args=-msan-poison-undef=0 -Clink-arg=-Wl$wrapped" $build --features tf-mpc/unchecked -Zbuild-std
    export MSAN_OPTIONS=intercept_memcmp=0:report_umrs=0
    follow() {
        program=$1 && shift
        TAINT_SITES="$work/run/sites/$program" "$programs/$program" "$@"
    }
else
    # tfaest is built from the workspace itself, with the flags of .cargo/config.toml but for the CPU.
    # Valgrind lacks three extensions of AMD's cores.
    export RUSTFLAGS="-Ctarget-cpu=$cpu -Ctarget-feature=-sse4a,-vaes,-vpclmulqdq \
        -Cllvm-args=-x86-branches-within-32B-boundaries"
    (cd "$work" && $build --features tf-mpc/unchecked --bin library)
    $build --bin tfaest --target-dir "$work/target/tfaest"
    cp "$work/target/tfaest/x86_64-unknown-linux-gnu/$profile/tfaest" "$programs"
    rustc --edition 2024 -O -g --crate-type cdylib -o "$work/marks.so" tools/taint/marks.rs
    # Without the options on the second line, Memcheck may name an earlier instruction or join two jumps.
    follow() {
        program=$1 && shift
        LD_PRELOAD="$work/marks.so" valgrind --quiet --leak-check=no --error-limit=no --num-callers=40 \
            --px-default=allregs-at-each-insn --vex-guest-chase=no \
            --xml=yes --xml-file="$work/run/sites/$program.%p.xml" "$programs/$program" "$@"
    }
fi

cd "$work/run"
tfaest() { follow tfaest "$@"; }
library() { follow library "$@"; }
. "$root/tools/taint/commands.sh"
python3 "$root/tools/taint/report.py" $tool $cpu $profile "$work"
