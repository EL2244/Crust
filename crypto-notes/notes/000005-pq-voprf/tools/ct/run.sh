#!/bin/bash
# run.sh [CHECK...] [-- CASE...]: constant-time checks of the cases in src/cases, on an x86-64 machine.
#   x86     memcheck on x86-64 without and with the choice of AVX2, and a whole x86-64-v3 build
#   a64     memcheck on aarch64, under qemu. The check bytes: the programs of x86 and a64 are the same when built in another folder, and have the hashes in results/native.md
#   profiles  x86 and a64 again under Cargo's default release profile and at opt-level 2, s and z; wide under the first two
#   stable  known answers, x86, a64, div and wide again with the oldest and the newest stable compiler. This and profiles leave out the cases x86_*
#   count   counts of branches, marks and functions that the cases run (count.py; UPDATE=update writes marks.list)
#   dit     DIT is set and restored on emulated processors that have it, and left alone on others; the stack is clean
#   div     division instructions in native code of the core, against div.allow
#   wide    all paths of the AVX-512 code (wide.py BINARY checks any other build); a whole AVX-512 or SVE build is refused
# With no CHECK, all. Cases named leak_* must be reported and all others must pass.
set -uo pipefail
cd "$(dirname "$0")" || exit 1; unset CARGO_BUILD_BUILD_DIR
checks=(); while [ $# -gt 0 ] && [ "$1" != -- ]; do checks+=("$1"); shift; done; shift; only=" $* "
[ ${#checks[@]} = 0 ] && checks=(x86 a64 bytes dit div wide count profiles stable)
T=${CT_AGAIN:-target}
nixp() { ../pkg "$@"; }
build() { local d=$T/$1 f=$2; shift 2; RUSTFLAGS="$f" cargo build -q --release --target-dir $d "$@" || { echo "ct: build failed"; exit 1; }; }
# program NAME [FROM]: the cases for x86-64, x86-64-v3 or a64. The order of the code follows the path of the sources, so Cargo sees them under a fixed one.
program() {
  local f="$CFG -Ctarget-cpu=$1 -Clinker=$(nixp gcc.out)/bin/gcc" t= at=/tmp/sylvanite-ct from; from=$(realpath ${2:-../..})
  [ $1 != a64 ] || { f="$CFG -Clinker=$(nixp pkgsCross.aarch64-multiplatform.buildPackages.gcc)/bin/aarch64-unknown-linux-gnu-gcc"; t="--target aarch64-unknown-linux-gnu"; }
  [ $T = target ] || { build $1 "$f" --bin cases $t; return; }
  cargo fetch -q --locked
  for p in $from=/note $at=/note $(rustc --print sysroot)=/rust $(printf '%s=/crates ' ${CARGO_HOME:-$HOME/.cargo}/registry/src/*); do f+=" --remap-path-prefix=$p"; done
  (flock 9 && ln -sfnT $from $at && [ "$(readlink $at)" = $from ] || exit 1; build $1${2:+-again} "$f" --bin cases $t --manifest-path $at/tools/ct/Cargo.toml) 9> $at.lock || exit 1
}
CFG="--cfg sylvanite_ct_check"; L=$T/logs; mkdir -p $L; rm -f "$L"/failed
build host "" --bin cases; list=$($T/host/release/cases list)
for n in $only; do [[ $list == *" $n "* ]] || { echo "ct: no case $n"; exit 2; }; done
# verdict LABEL CASE STATUS SEEN: STATUS 0 is clean and 9 reported; SEEN lists the planted leaks this check can see.
verdict() {
  local want=0; [[ " $4 " == *" $2 "* ]] && want=9
  if [ $3 = "$want" ]; then echo "ok    $1 $2"; else
    echo "FAIL  $1 $2 (status $3): tools/ct/$L/$1-$2.log"; touch $L/failed
    grep -m6 -E '^==[0-9]+== +(at|by) |^t>' $L/$1-$2.log | sed -E 's/^==[0-9]+== +/        /' | cut -c1-150; fi
}
# each LABEL SEEN COMMAND...: runs COMMAND for each case, with {name} replaced.
each() {
  local label=$1 seen=$2; shift 2
  while read -r i name timed; do
    [ "$only" = "  " ] || [[ $only == *" $name "* ]] || continue
    [[ $name == leak_* && " $seen " != *" $name "* ]] && continue
    [[ $name == x86_* && ( $label == a64* || $T != target ) ]] && continue  # too slow there
    local cmd=("${@//\{name\}/$name}")
    ( "${cmd[@]}" > $L/$label-$name.log 2>&1; verdict $label $name $? "$seen" ) &
    while [ $(jobs -r | wc -l) -ge $(nproc) ]; do wait -n; done
  done <<< "$list"; wait
}
# again NAME CHECK...: these checks with the caller's settings, side by side on a large machine.
again() { local n=$1; shift
  { CT_AGAIN=target/$n ./run.sh "$@" -- $only | sed -uE "s/^(ok|FAIL) +/&$n /; s/^ct: accepted/ok    $n/"; [ ${PIPESTATUS[0]} = 0 ] || touch $L/failed; } &
  [ $(nproc) -ge 32 ] || wait; }
SEEN="leak_branch leak_once leak_index leak_carry leak_choice leak_joined"
# Without --vex-guest-chase=no, Valgrind joins two jumps to the same place into one, and a public condition can then hide a secret one.
VGO="-q --vex-guest-chase=no --suppressions=allow.supp --show-error-list=all --error-exitcode=9 --exit-on-first-error=no --num-callers=12 --error-limit=no"
for c in "${checks[@]}"; do case $c in
x86)
  # Valgrind needs an unstripped ld.so, which Nix's gcc links against.
  V=$(./valgrind.sh x86_64) || { touch $L/failed; continue; }
  for x in base:x86-64 v3:x86-64 v3:x86-64-v3; do cpu=${x#*:}
    program $cpu
    LEVEL=${x%:*} each ${x/:/-} "$SEEN" $V/bin/valgrind $VGO $T/$cpu/release/cases run {name} 1
  done;;
a64)
  V=$(./valgrind.sh aarch64) || { touch $L/failed; continue; }
  Q=$(nixp qemu-user)/bin/qemu-aarch64
  d=a64
  program $d
  each $d "$SEEN" env VALGRIND_LAUNCHER=$V/bin/valgrind VALGRIND_LIB=$V/libexec/valgrind $Q \
    $V/libexec/valgrind/memcheck-arm64-linux $VGO --suppressions=a64.supp $T/$d/aarch64-unknown-linux-gnu/release/cases run {name} 1;;
bytes)
  d=$(mktemp -d) || exit; (cd ../.. && git ls-files -z Cargo.toml code tools/ct vectors | xargs -0 cp --parents -t $d); rustc -V > $T/BUILD
  for x in x86-64 x86-64-v3 a64/aarch64-unknown-linux-gnu; do
    program ${x%/*}; program ${x%/*} $d
    cmp $T/$x/release/cases $T/${x%/*}-again${x#"${x%/*}"}/release/cases; verdict bytes ${x%/*} $? ""
    echo "$(sha256sum < $T/$x/release/cases | cut -c1-64)  ${x%/*}" >> $T/BUILD
  done; rm -rf "$d"
  [ -n "${RECORD:-}" ] || { diff $T/BUILD ../../results/native.md; verdict bytes stored $? ""; };;
profiles)
  for p in "3 false 16" "2 false 16" "s fat 1" "z fat 1"; do set -- $p
    CARGO_PROFILE_RELEASE_OPT_LEVEL=$1 CARGO_PROFILE_RELEASE_LTO=$2 CARGO_PROFILE_RELEASE_CODEGEN_UNITS=$3 again opt-$1-lto-$2 x86 a64 $([[ $1 == [23] ]] && echo wide)
  done; wait;;
stable)
  for v in 1.95.0 1.100.0; do
    rustup -q toolchain install $v --profile minimal --target aarch64-unknown-linux-gnu > /dev/null || touch $L/failed
    RUSTUP_TOOLCHAIN=$v cargo test -q --release --manifest-path ../../Cargo.toml -p sylvanite --test kat --target-dir $T/$v/kat > $L/kat-$v.log 2>&1; verdict kat $v $? ""
    RUSTUP_TOOLCHAIN=$v again $v x86 a64 div wide
  done; wait;;
count)
  LLVM_PROFILE_FILE=/dev/null build count "--cfg sylvanite_plain -Cinstrument-coverage -Zcoverage-options=branch -Clink-dead-code" --bin cases
  python3 count.py $T/count/release/cases ${UPDATE:-} $only || touch $L/failed;;
dit)
  X=$(nixp pkgsCross.aarch64-multiplatform.buildPackages.gcc)
  B=$(cd ../..; RUSTFLAGS="-Clinker=$X/bin/aarch64-unknown-linux-gnu-gcc" cargo test -p sylvanite --test residue --no-run \
    --target aarch64-unknown-linux-gnu --target-dir tools/ct/target/dit --message-format json 2>/dev/null | jq -r '.executable // empty')
  # DIT and SB; DIT only; neither.
  for m in max:1 neoverse-v1:1 cortex-a53:0; do
    EXPECT_DIT=${m#*:} $(nixp qemu-user)/bin/qemu-aarch64 -cpu ${m%:*} $B dit p192t > $L/dit-${m%:*}.log 2>&1; verdict dit ${m%:*} $? ""
  done;;
div)
  program x86-64-v3
  python3 div.py $T/x86-64-v3/release/cases || touch $L/failed;;
wide)
  build api "" --manifest-path ../../Cargo.toml -p sylvanite --example session
  python3 wide.py $T/api/release/examples/session || touch $L/failed
  for t in x86_64:x86-64-v4 aarch64:neoverse-v1; do
    RUSTFLAGS=-Ctarget-cpu=${t#*:} cargo check -q -p sylvanite-ct --target ${t%:*}-unknown-linux-gnu --target-dir $T/v4 2>&1 | tee $L/wide-${t#*:}.log | grep -q 'is not checked'
    verdict wide ${t#*:} ${PIPESTATUS[2]} ""
  done
  build v4 "-Ctarget-cpu=x86-64-v4 --cfg sylvanite_unchecked_target" --manifest-path ../../Cargo.toml -p sylvanite --example session
  python3 wide.py $T/v4/release/examples/session > $L/wide-whole.log; grep -q '^FAIL  wide: AVX-512 in' $L/wide-whole.log
  verdict wide whole $((9 * !$?)) whole;;
*) sed -n '2,11s/^# \?//p' run.sh; exit 2;;
esac; done
[ -e $L/failed ] && { echo "ct: refused"; exit 1; }; echo "ct: accepted"
