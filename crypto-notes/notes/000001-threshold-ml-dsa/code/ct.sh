#!/usr/bin/env bash
# Checks that no branch, memory address, division or operation in floating point depends on a secret, in one run of
# each crate's demo.
#
# Use: ct.sh [-C WORKSPACE] [CRATE...]
# With no CRATE, every crate with a demo or examples/ct.rs is checked, but the experiments and the crates that declare
# no secret.
# It needs x86-64-v3 (AVX2, FMA, BMI1 and BMI2; with only AVX, set CT_CPUS=x86-64) or AArch64 (there with the Valgrind
# named next), Valgrind, objdump and Python 3. See common/ct for how secrets are marked. The Valgrind that
# tools/ct/valgrind/build.sh builds also sees divisions, floats and conditional loads, and lists secrets that a library or the demo leaves in
# freed blocks, dead frames and registers, which fails nothing, since wiping is a best effort. A crate may hold examples/ct.rs,
# which then runs in place of its demo. A crate with no secret says why in Cargo.toml: no-secret = "..." under
# [package.metadata].
# CT_ORIGINS=yes names a seed behind each place, CT_CPUS picks the processors, CT_SECONDS bounds a run (six hours),
# and CT_FLAGS replaces the flags of .cargo/config.toml. CT_EXAMPLE names another example, and CT_FEATURES its features.
# With neither, a crate takes those that its Cargo.toml names as run-features under [package.metadata.check].
set -u -o pipefail

here=$(cd "$(dirname "$0")" && pwd)
root=$here
if [ "$#" -ge 2 ] && [ "$1" = -C ]; then
  root=$(cd "$2" && pwd) || exit 2
  shift 2
fi
case $(uname -m) in
x86_64) cpus="x86-64 x86-64-v3" flags=-Cllvm-args=-x86-cmov-converter=false ;;
aarch64) cpus=aarch64 flags="-Cllvm-args=-disable-cgp -Cllvm-args=-aarch64-select-opt=false" ;;
*) echo "not run: this script needs x86-64 or AArch64" >&2 && exit 3 ;;
esac
[ "$cpus" != aarch64 ] || ! grep -q '^fastp = ' "$root/Cargo.toml" || sh "$root/../../000002-fast-p521-p384/code/parts/join.sh" || exit 2
triple=$(uname -m)-unknown-linux-gnu
note=$(dirname "$here")
logs=$(mktemp -d) || exit 2
failed=0 ran=0 features=
export METER_THREADS=1 RAYON_NUM_THREADS=1 CARGO_PROFILE_RELEASE_DEBUG=line-tables-only

# run WORKSPACE CRATE EXAMPLE [ARGUMENT...]: builds the example, runs it under Memcheck and lists the places.
# It returns 0 if there is none, 1 if there are some, and 2 if the build or the run failed.
run() {
  local workspace=$1 crate=$2 example=$3 program=$logs/program kept=0
  shift 3
  rm -f "$program" "$logs/run.log"
  mkdir -p "$CARGO_TARGET_DIR"
  # Examples of all crates share one folder, so the program is copied out before another run builds.
  (
    flock 9
    cd "$workspace" && cargo rustc --locked --release -p "$crate" --example "$example" ${features:+--features "$features"} \
      --target "$triple" -- -Crelocation-model=static >"$logs/build.log" 2>&1 &&
      cp "$CARGO_TARGET_DIR/$triple/release/examples/$example" "$program"
  ) 9>"$CARGO_TARGET_DIR/ct.lock"
  if [ ! -f "$program" ]; then
    tail -n 20 "$logs/build.log"
    return 2
  fi
  [ "$triple" != x86_64-unknown-linux-gnu ] || python3 "$here/common/ct/kept.py" "$program" || kept=1
  # Without the two options on the second line, Memcheck may name an earlier instruction or join two jumps into one.
  if ! timeout "${CT_SECONDS:-21600}" valgrind --tool=memcheck --leak-check=no --error-limit=no --num-callers=40 \
    --px-default=allregs-at-each-insn --vex-guest-chase=no --max-stackframe=33554432 \
    --main-stacksize=67108864 --track-origins="${CT_ORIGINS:-no}" --xml=yes --xml-file="$logs/report.xml" \
    "$program" "$@" >"$logs/run.log" 2>&1 </dev/null; then
    echo "    the run failed or passed its time limit"
    tail -n 20 "$logs/run.log" | sed 's/^/    /'
    return 2
  fi
  python3 "$here/common/ct/report.py" "$note" "$program" "$logs/report.xml" "$logs/run.log" && return $kept
}

crates=$(cd "$root" && cargo tree --workspace --locked --depth 0 --prefix none --format '{p}' |
  sed -n 's/^\([^ ]*\) v[^ ]* .*(\(\/[^)]*\))$/\1 \2/p') || exit 2
for wanted in "$@"; do
  grep -q "^$wanted " <<<"$crates" || { echo "no crate is named $wanted"; exit 2; }
done

(cd "$root" && rustc -V)
valgrind --version
for cpu in ${CT_CPUS:-$cpus}; do
  # The variable takes the place of .cargo/config.toml, so the flags of that file are repeated.
  export RUSTFLAGS="--cfg valgrind -Ctarget-cpu=${cpu/#aarch64/generic} ${CT_FLAGS-$flags}"
  export CARGO_TARGET_DIR=${CT_TARGET_DIR:-$root/target}/ct-$cpu
  export CARGO_BUILD_BUILD_DIR=$CARGO_TARGET_DIR
  seen=$(run "$here" ct planted | awk '$1 == "registers" {if ($2 == "online,") print $1 ":" $4 $5; next} {gsub(/.*[:<]|[;>]/, "", $3); print $1 ($1 ~ /^(f|h|div|index)/ || $3 ~ /^(branch|carry|load)$/ ? ":" $3 : $2 == "offline," ? "-after-wipe" : "")}' | LC_ALL=C sort -u | tr '\n' ' ')
  opened=$(run "$here" ct planted opened | awk '$1 != "kept" {print $1}')
  # The planted read of a kept flag and the conditional load stand in the program for x86-64 alone.
  [ $cpu = aarch64 ] && load= || load=' branch:load'
  [ $cpu = aarch64 ] || { [[ $seen = *" kept "* ]] && seen=${seen/ kept / } || seen="no kept flag: $seen"; }
  # At the levels 0, 1, s and z the second of two like vectors that grow hides behind the first.
  if [[ "${CARGO_PROFILE_RELEASE_OPT_LEVEL-} ${CT_FLAGS-}" =~ (^|opt-level=)[01sz] ]]; then
    seen=${seen/freed:grows handed/freed:grows freed:twin handed}
  fi
  blocks="freed:frees freed:grows freed:twin handed:Key handed:Pad handed:u64 held:Key held:Pad held:Share index:index overflow own registers:1:8/8 stack"
  floats=$(sed -n '/quiet/!s/^planted /float:/p' "$logs/run.log" | LC_ALL=C sort | tr '\n' ' ')
  metered=$(run "$here" harness planted | awk -F '[ :/]+' '$2 == "stack" && $(NF - 1) >= 256 {printf " %s", $3}')
  case "$seen/$opened$metered" in
  "branch branch:branch branch:carry$load division:after_division division:division ${floats:-none}$blocks /opened online, coordinator")
    echo "control on $cpu: the planted branch, index, division, floats, freed blocks, registers and dead frame were seen"
    ;;
  "branch branch:branch "*"float:"*" index:index overflow registers:1:8/8 /opened")
    [ $cpu != aarch64 ] || { echo "not run: AArch64 needs the Valgrind of tools/ct/valgrind/build.sh" >&2; exit 3; }
    echo "control on $cpu: the planted branch and index were seen; conditional loads, divisions, floats and left secrets are NOT checked"
    ;;
  *)
    echo "control on $cpu FAILED: seen '$seen', on the opened value '$opened', and on the meter '$metered'"
    exit 2
    ;;
  esac
  while read -r crate folder; do
    if [ "$#" -gt 0 ]; then
      case " $* " in *" $crate "*) ;; *) continue ;; esac
    elif [ "${folder%/*}" -ef "$root/experiments" ]; then
      continue
    fi
    reason=$(sed -n 's/^no-secret = "\(.*\)"$/\1/p' "$folder/Cargo.toml")
    if [ -n "$reason" ]; then
      printf '%-18s %-10s skipped: %s\n' "$crate" "$cpu" "$reason"
      continue
    fi
    example=demo
    [ -f "$folder/examples/ct.rs" ] && example=ct
    example=${CT_EXAMPLE:-$example}
    if [ ! -f "$folder/examples/$example.rs" ]; then
      [ "$#" -gt 0 ] && { echo "$crate has no demo"; failed=$((failed + 1)); }
      continue
    fi
    start=$SECONDS ran=$((ran + 1))
    listed=
    [ -n "${CT_EXAMPLE:-}" ] || listed=$(sed -n 's/^run-features = "\(.*\)"$/\1/p' "$folder/Cargo.toml")
    places=$(features=${CT_FEATURES:-$listed} run "$root" "$crate" "$example")
    code=$?
    case $code in 0) verdict=pass ;; 1) verdict=FAIL ;; *) verdict="NOT RUN" ;; esac
    printf '%-18s %-10s %s  %d s\n' "$crate" "$cpu" "$verdict" $((SECONDS - start))
    [ -n "$places" ] && echo "$places"
    [ $code -eq 0 ] || { grep -aos 'HARNESS_SEED=.*' "$logs/run.log" | tail -n 1 | sed 's/^/    /'; failed=$((failed + 1)); }
  done <<<"$crates"
done

rm -rf "$logs"
[ "$#" -gt 0 ] || [ $ran -gt 0 ] || { echo "no crate was run"; exit 2; }
if [ $failed -eq 0 ]; then echo "no place was found"; else echo "$failed runs failed"; exit 1; fi
