#!/usr/bin/env bash
# Runs tests/vectors.rs of each crate that has it, and its unit tests named for vectors, under several compilers and settings.
# The function named further adds a few tests on vector files, and others do not run. The tests compare with committed files,
# so a pass under each build means equal outputs. As a control, a changed round constant of Keccak and changed files must fail
# a test of each crate, in any of its runs. The crate clmul compares with a rule in its test file, and its control changes that rule.
# Use: tools/compilers.sh [-C WORKSPACE] [CRATE...]    BUILDS names a subset of the builds below, and LIMIT the seconds for one run.
# BUILDS="aarch64 aarch64-control" builds for AArch64 on another Linux machine, and runs the tests under qemu-aarch64.
# These two need aarch64-linux-gnu-gcc and its libraries in /usr/aarch64-linux-gnu. CROSS_COMPILE and QEMU_LD_PREFIX name others.
set -u
note=$(cd "$(dirname "$0")/../.." && pwd)
workspace=code
if [ "$#" -ge 2 ] && [ "$1" = -C ]; then
  workspace=$(basename "$2")
  shift 2
fi
pin=$(sed -n 's/^channel = "\(.*\)"/\1/p' "$note/code/rust-toolchain.toml")
builds=${BUILDS:-pinned native unoptimized 1.98.1 1.95.0 control}
limit=${LIMIT:-1800}
# Cargo obeys .cargo/config.toml in each folder above a build, so the work lies where no other user can write.
cache=${XDG_CACHE_HOME:-$HOME/.cache}/threshold-ml-dsa
work=$(mkdir -p "$cache" && mktemp -d "$cache/compilers.XXXXXX") || exit 2
trap 'rm -rf "$work"' EXIT
copy() { mkdir -p "$work/$1" && tar -C "$note" --exclude=target --exclude=lean -cf - . | tar -C "$work/$1" -xmf -; }
copy tree || exit 2
# commonware takes a crate from note 000002.
[ "$workspace" != commonware ] || { ln -s "$note/../000002-fast-p521-p384" "$work/" &&
  { [[ ! "$builds $(uname -m)" =~ aarch64|arm64 ]] || sh "$work/000002-fast-p521-p384/code/parts/join.sh"; }; } || exit 2
if [ "$#" -eq 0 ]; then
  # Each crate with tests/vectors.rs takes part, and so does each crate that takes such a file by path.
  while read -r file; do
    if [ -f "$(dirname "$file")/tests/vectors.rs" ] || grep -q '^path = ".*/tests/vectors.rs"$' "$file"; then
      set -- "$@" "$(sed -n 's/^name = "\(.*\)"/\1/p' "$file" | head -n 1)"
    fi
  done < <(find "$work/tree/$workspace" -name Cargo.toml | sort)
fi
[ "$#" -gt 0 ] || { echo "no crate has tests/vectors.rs"; exit 2; }

# further CRATE BUILD: prints more runs of cargo test, one a line. Whole runs on the lattice engine need optimization.
further() {
  case $1,$2 in
    aggregate-flat-verify-registered,[ua]*) echo "--features threads --test vectors the_header" ;;
    moulin-mpc,*) echo "--features carries --lib -- vector" ;;
    *,unoptimized) ;;
    moulin-unaided,*) printf '%s\n' "--test transcript" "--features carries --test transcript" ;;
  esac
}

bad=0
for build in $builds; do
  tool=$pin flags='' tree=tree seconds=$limit config=() machine=$(uname -m) cross=
  if [ "$build" = aarch64 ] || [ "$build" = aarch64-control ]; then
    machine=aarch64 seconds=$((limit * 6)) target=aarch64-unknown-linux-gnu
    cross=${CROSS_COMPILE:-aarch64-linux-gnu-}gcc
    config=(--target "$target" --config "target.$target.linker='$cross'"
      --config "target.$target.runner='qemu-aarch64 -cpu neoverse-n1 -L ${QEMU_LD_PREFIX:-/usr/aarch64-linux-gnu}'")
  fi
  # RUSTFLAGS takes the place of .cargo/config.toml, so the flags of that file are repeated.
  case $machine in
    x86_64) moves=-Cllvm-args=-x86-cmov-converter=false ;;
    aarch64 | arm64) moves="-Cllvm-args=-disable-cgp -Cllvm-args=-aarch64-select-opt=false" ;;
    *) moves= ;;
  esac
  case $build in
    pinned | aarch64) ;;
    native) flags=-Ctarget-cpu=native ;;
    unoptimized)
      seconds=$((limit * 6))
      config=(--config profile.dev.opt-level=0 --config profile.test.opt-level=0 --config 'profile.dev.package."*".opt-level=3') ;;
    control | aarch64-control)
      tree=changed
      copy changed || exit 2
      # The round constants stand as a table, or come from the shift register with the factor 0x71.
      grep -rlE --include='*.rs' '0x0000_?0000_?0000_?8082|\* 0x71\b' "$work/changed" | grep /src/ |
        xargs sed -i -E 's/(0x0000_?0000_?0000_?808)2/\13/; s/\* 0x71\b/* 0x73/' || { echo "$build: not run"; bad=1; continue; }
      # Some crates do not hash, so the last digit of each line of their vector files changes too.
      find "$work/changed" -path '*/vectors/*.txt' -exec sed -i -E 's/[1-9a-f]$/0/; t; s/0$/1/' {} +
      sed -i 's/\[256, 10, 5, 2, 0\]/[256, 10, 5, 3, 0]/' "$work/changed/code/common/clmul/tests/vectors.rs" ;;
    *) tool=$build ;;
  esac
  rustup toolchain list | grep -q "^$tool-" || rustup toolchain install "$tool" --profile minimal --no-self-update >/dev/null 2>&1 ||
    { echo "$build: not run, since $tool does not install"; bad=1; continue; }
  [ -z "$cross" ] || { hash qemu-aarch64 "$cross" && rustup target add --toolchain "$tool" "$target"; } >/dev/null 2>&1 ||
    { echo "$build: not run, since qemu, the cross compiler or the target is missing"; bad=1; continue; }
  for crate in "$@"; do
    log=$work/log
    code=0
    : >"$log"
    # The file tests/vectors.rs runs, and so do the unit tests whose names hold "vector".
    # A crate whose manifest has the line test = false runs tests/vectors.rs alone.
    manifest=$(grep -rlx --include=Cargo.toml "name = \"$crate\"" "$work/$tree/$workspace" | head -n 1)
    more=()
    while read -r line; do more+=("$line"); done < <(further "$crate" "$build")
    for tests in "--test vectors" "--lib -- vector" ${more[@]+"${more[@]}"}; do
      [ "$tests" != "--lib -- vector" ] || ! grep -qx 'test = false' "$manifest" || continue
      # In slow builds the test that registers a list needs all cores, so it runs apart (further).
      case $crate,$build,$tests in aggregate-flat-verify-registered,[ua]*,"--test vectors") tests="$tests -- --skip the_header" ;; esac
      # shellcheck disable=SC2086
      (cd "$work/$tree/$workspace" && RUSTUP_TOOLCHAIN=$tool RUSTFLAGS="$flags $moves" RUST_MIN_STACK=268435456 \
        CARGO_TARGET_DIR=$work/target CARGO_BUILD_BUILD_DIR=$work/target \
        timeout "$seconds" cargo test --locked --no-fail-fast ${config[@]+"${config[@]}"} -p "$crate" $tests) >>"$log" 2>&1 || code=$?
    done
    read -r passed failed < <(awk '/^test result/ {p += $4; f += $6} END {print p + 0, f + 0}' "$log")
    # On changed files a test may not end, so a control counts the tests that have failed by then.
    [ $tree = tree ] || failed=$(grep -c '^test .* FAILED$' "$log")
    if [ $tree = changed ] && [ "$failed" -gt 0 ]; then
      verdict=pass
    elif [ $code -eq 124 ] || [ $((passed + failed)) -eq 0 ]; then
      verdict="not run"
    elif [ $tree = changed ]; then
      verdict="FAIL (the change was not seen)"
    elif [ $code -eq 0 ]; then
      verdict=pass
    else
      verdict=FAIL
    fi
    [ "$verdict" = pass ] || bad=1
    echo "$crate, $build: $verdict; $passed passed, $failed failed; $(RUSTUP_TOOLCHAIN=$tool rustc -V)"
  done
  rm -rf "${work:?}/target"
done
if [ $bad -eq 0 ]; then echo "all builds agree"; else echo "not all builds passed"; fi
exit $bad
