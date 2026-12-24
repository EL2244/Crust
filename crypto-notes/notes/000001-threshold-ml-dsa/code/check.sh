#!/usr/bin/env bash
# Checks crates of a workspace: format, lints, tests, the demo and the quick benchmark.
#
# Use: check.sh [-C WORKSPACE] [CRATE...]
#      check.sh calc [FAMILY...]    runs the scripts of calc/ again and compares their output
#      check.sh reference [NAME...] runs the second programs in Python against the vector files
#      check.sh long [CRATE...]     runs the ignored tests of the files that CRATE.long-tests names
#      check.sh patches             tests that each patch in prototypes/ and fuzz/ applies to the crates
#      check.sh mutants [CRATE...]  tests that the reports of tools/test-mutants.py hold for the source and cover the lists
# WORKSPACE is this folder unless named. With no CRATE, every crate is checked.
# A crate with features is also checked with all of them, and its bare library is linted with none. Its vectors run again
# with no default feature, which repeats the default build where a dependency of the tests turns them on.
# The table [workspace.metadata.check] may name other sets, as CRATE.feature-sets = "none a,b only:c", where only: turns
# the default features off and lean:x,y runs the files tests/x.rs and tests/y.rs under the flags of the translation to
# Lean, and processors for which the tests are built again, as CRATE.processors = "x86-64-v3
# x86-64-v4:a,b". A processor that this machine cannot stand in for is named as not run. In a crate's own table
# [package.metadata.check], run-features = "a,b" names the features for examples/ct.rs and for a second quick benchmark.
# For glaze it also measures the crate's fixed point against mpmath (glaze/core/tests/precision.py).
# For all-live it also counts the sums that fit the format, which scripts of calc/ read from vectors/fit.txt.
# For graupel and graupel-fhe it also tests that the patch in prototypes/graupel-acyclic still applies.
# It prints one line for each step, and exits 0 only if no step failed.
set -u -o pipefail
# These variables would take the place of the flags that .cargo/config.toml and the steps for processors set.
unset RUSTFLAGS CARGO_ENCODED_RUSTFLAGS CARGO_TERM_QUIET

root=$(cd "$(dirname "$0")" && pwd)
tools=$root/tools
if [ "$#" -ge 1 ] && [ "$1" = calc ]; then
  shift
  exec python3 "$root/calc/run.py" "$@"
fi
if [ "$#" -ge 1 ] && [ "$1" = reference ]; then
  shift
  exec python3 "$root/tools/reference.py" "$@"
fi
if [ "$#" -ge 1 ] && [ "$1" = mutants ]; then
  shift
  exec python3 "$root/tools/test-mutants-all.py" "$@"
fi
if [ "$#" -ge 1 ] && [ "$1" = patches ]; then
  cd "$root" || exit 2
  failed=0
  for file in prototypes/*/*.patch fuzz/copy.patch; do
    if patch -p1 --dry-run --force --fuzz=0 --input="$file" > /dev/null; then result=ok; else result=FAIL failed=1; fi
    printf '%-46s %s\n' "$file" "$result"
  done
  exit "$failed"
fi
if [ "$#" -ge 2 ] && [ "$1" = -C ]; then
  root=$(cd "$2" && pwd) || exit 2
  shift 2
fi
long=
if [ "$#" -ge 1 ] && [ "$1" = long ]; then
  long=1
  shift
fi
cd "$root" || exit 2
logs=$(mktemp -d) || exit 2
failed=0

# The time limits hold for eight cores and grow on fewer. With no program timeout there is no limit.
cores=$(nproc 2>/dev/null || getconf _NPROCESSORS_ONLN)
limited() {
  if command -v timeout >/dev/null; then timeout "$@"; else shift; "$@"; fi
}

# Prints "NAME FOLDER" for each crate of the workspace.
list_crates() {
  cargo tree --workspace --locked --depth 0 --prefix none --format '{p}' |
    sed -n 's/^\([^ ]*\) v[^ ]* .*(\(\/[^)]*\))$/\1 \2/p'
}

# step CRATE NAME SECONDS COMMAND...: runs the command under a time limit, and shows the end of its output if it fails.
step() {
  local crate=$1 name=$2 limit=$3 log start code
  shift 3
  [ "$cores" -ge 8 ] || limit=$((limit * 8 / cores))
  log=$logs/$crate.$name.log
  start=$SECONDS
  limited "$limit" "$@" >"$log" 2>&1 </dev/null
  code=$?
  # A run of tests that ran none, or a benchmark that gave no row, shows nothing.
  if [ $code -eq 0 ] && [[ $name == test* ]] && ! grep -Eq '^test result: ok\. [1-9][0-9]* passed' "$log"; then
    echo "no test ran" >>"$log"
    code=1
  fi
  if [ $code -eq 0 ] && [[ $name == bench* ]] && ! grep -q '^{"design":' "$log"; then
    echo "the benchmark printed no row" >>"$log"
    code=1
  fi
  if [ $code -eq 0 ]; then
    printf '%-18s %-10s pass  %4d s\n' "$crate" "$name" $((SECONDS - start))
  else
    [ $code -eq 124 ] && echo "stopped after $limit s" >>"$log"
    printf '%-18s %-10s FAIL  %4d s\n' "$crate" "$name" $((SECONDS - start))
    { tail -n 30 "$log"; grep -ao 'HARNESS_SEED=.*' "$log" | tail -n 1; } | sed 's/^/    /'
    failed=$((failed + 1))
  fi
}

# listed CRATE KEY: prints a value of [workspace.metadata.check].
listed() { sed -n "s/^$1\.$2 = \"\(.*\)\"\$/\1/p" Cargo.toml; }

# has FOLDER FILE: succeeds if the crate holds the file, or takes it by path from a crate whose source it shares.
has() { [ -f "$1/$2" ] || grep -q "^path = \".*/$2\"\$" "$1/Cargo.toml"; }

# holding CRATE TARGET... [-- FILTER...]: prints the options that name the targets in which cargo finds a test.
# If the list fails or names no target, it asks for all tests, so that the step runs and shows the fault.
holding() {
  local crate=$1
  shift
  [[ " $* " == *" -- "* ]] || set -- "$@" --
  cargo test --locked --color never --config term.quiet=false -p "$crate" "$@" --list 2>&1 </dev/null | awk '
    $1 == "Running" { target = $2; sub(/(\/main)?\.rs$/, "", target); sub(/.*\//, "--test ", target) }
    $1 == "Running" && $2 == "unittests" { target = $3 ~ /main\.rs$/ ? "--bins" : "--lib" }
    /: test$/ && !seen[target]++ { print target == "" ? "--tests" : target }
    /^error/ && !seen[""]++ { print "--tests" }'
}

# Succeeds if this machine has each instruction set of the named processor.
supported() {
  local wanted
  rustc --print target-cpus | grep -E "^ *$1( |\$)" >/dev/null || return 1
  wanted=$(rustc --print cfg -Ctarget-cpu="$1" 2>/dev/null | grep '^target_feature=' | sort) &&
    [ -z "$(comm -23 <(echo "$wanted") <(rustc --print cfg -Ctarget-cpu=native | sort))" ]
}

# feature_sets MANIFEST CRATE: prints the sets of features to check beside the default ones.
feature_sets() {
  local names defaults name
  if grep -q "^$2\.feature-sets = " Cargo.toml; then
    listed "$2" feature-sets
    return
  fi
  names=$(sed -n '/^\[features\]/,/^\[[^]]*\]$/s/^\([a-z0-9_-]*\) = .*/\1/p' "$1")
  defaults=$(sed -n 's/^default = //p' "$1")
  [ -z "$names" ] || echo none
  for name in $names; do
    if [ "$name" != default ] && [[ $defaults != *"\"$name\""* ]]; then
      echo all
      break
    fi
  done
}

# The macro wiped! must be the whole body of a function, and a cleared! that can return must end it. Only there do
# their two forms read a return alike. A scan of lines finds the usual faults, and rarer forms can pass unseen.
whole_bodies() {
  find "$1" -name '*.rs' -exec awk '
    FNR == 1 { open = 0; closed = 0; from = 0; depth = 0 }
    closed { if ($0 != substr(indent, 5) "}") { print FILENAME ":" FNR ": code follows the macro"; bad = 1 } closed = 0 }
    open && index($0, indent "}") == 1 {
      if ($0 !~ /^ *\}\)+$/) { print FILENAME ":" FNR ": code follows the macro"; bad = 1 }
      open = 0; closed = 1
    }
    /(wiped|cleared)! *[[{]/ && !/^ *\/\// { print FILENAME ":" FNR ": the macro takes round brackets"; bad = 1 }
    /wiped!\(/ && !/^ *\/\// {
      match($0, /^ */); indent = substr($0, 1, RLENGTH)
      if ($0 !~ /^ *(ct::)?wiped!\(/ || last !~ /^ *((pub(\([a-z]+\))? )?fn .*|\).*|where.*)?\{$/) {
        print FILENAME ":" FNR ": wiped! does not open a function"; bad = 1
      }
      if ($0 ~ /\{$/) open = 1; else closed = 1
    }
    index($0 " ", substr(body, 5) "} ") == 1 || index($0, substr(body, 5) ")") == 1 && /;$/ { body = outer[length(body)] }
    /^ *(pub(\([a-z]+\))? )?fn / && !/[;}]$/ {
      match($0, /^ */); outer[RLENGTH + 4] = body; body = substr($0, 1, RLENGTH) "    "
    }
    !from && /cleared!\(/ && !/^ *\/\// { from = index($0, "cleared!(") + 8; tail = from == length(body) + 9; held = "" }
    from {
      line = substr($0, from); from = 1
      gsub(/\047\\?.\047|"([^"\\]|\\.)*"|\/\*[^*]*\*\//, "", line); sub(/\/\/.*/, "", line)
      if (line ~ /"|\/\*|cleared!/) { print FILENAME ":" FNR ": cleared! holds a form that this test cannot read"; bad = 1 }
      for (i = 1; i <= length(line); i++) {
        depth += (substr(line, i, 1) == "(") - (substr(line, i, 1) == ")")
        if (!depth) break
      }
      held = held " " substr(line, 1, i)
      if (!depth && held ~ /[?]|[^a-z_]return[^a-z_]/) {
        if (!tail || substr(line, i + 1) ~ /[^ ]/) { print FILENAME ":" FNR ": cleared! does not end a function"; bad = 1 }
        indent = body; closed = 1
      }
      if (!depth) from = 0
    }
    { last = $0 }
    END { exit bad }' {} +
}
export -f whole_bodies

crates=$(list_crates) || { echo "cargo cannot read the workspace, or Cargo.lock is out of date"; exit 1; }
for wanted in "$@"; do
  grep -q "^$wanted " <<<"$crates" || { echo "no crate is named $wanted"; exit 2; }
done

rustc -V
# The flags of .cargo/config.toml must reach the compiler.
case $(uname -m) in
  x86_64) flags=-x86-cmov-converter=false ;;
  aarch64 | arm64)
    flags='-disable-cgp .*-aarch64-select-opt=false'
    ! grep -q '^fastp = ' Cargo.toml || sh ../../000002-fast-p521-p384/code/parts/join.sh || exit 2 ;;
  *) flags= ;;
esac
if [ -n "$flags" ] && ! CARGO_TARGET_DIR=$logs/flags cargo check --locked -v -p ct 2>&1 | grep -- "$flags" >/dev/null; then
  echo "the flags of .cargo/config.toml are not in force"
  exit 1
fi
host=$(rustc -vV | sed -n 's/^host: //p')
wiping="wip eras freed frees leftover no_copy no_secret stack stale stained unset"
while read -r crate folder; do
  if [ "$#" -gt 0 ]; then
    case " $* " in *" $crate "*) ;; *) continue ;; esac
  fi
  if [ -n "$long" ]; then
    files=$(listed "$crate" long-tests)
    [ -n "$files" ] || [ "$#" -eq 0 ] || printf '%-18s %-10s not run\n' "$crate" test:long
    for file in $files; do
      long=ran
      step "$crate" "test:long:$file" 14400 cargo test --locked --release -p "$crate" --test "$file" -- --ignored
    done
    continue
  fi
  step "$crate" format 60 cargo fmt -p "$crate" --check
  ! grep -rqsE '(wiped|cleared)!' "$folder/src" || step "$crate" wiped 60 bash -c 'whole_bodies "$0"' "$folder/src"
  step "$crate" lint 1200 cargo clippy --locked -p "$crate" --all-targets --no-deps -- -D warnings
  step "$crate" build 1800 cargo test --locked -p "$crate" --no-run
  step "$crate" test 1800 cargo test --locked -p "$crate"
  # The optimizer may leave other copies of a secret, so the tests on wiping run in the release profile too: whole files
  # by their names or contents, and single tests by their names. Files that read a feature themselves run again
  # under each set but none.
  files=$(python3 -I -B "$tools/wiping.py" "$crate" </dev/null) || files=--tests
  # shellcheck disable=SC2086
  if [ -n "$files" ] && [ -n "$(holding "$crate" $files)" ]; then
    step "$crate" test:release 1800 cargo test --locked --release -p "$crate" $files
  elif [ -n "$files" ]; then
    printf '%-18s %-10s not run\n' "$crate" test:release
  fi
  # shellcheck disable=SC2086
  named=$(holding "$crate" --tests -- $wiping | grep -vxF -e "$files")
  # shellcheck disable=SC2086
  [ -z "$named" ] || step "$crate" test:release-named 1800 cargo test --locked --release -p "$crate" $named -- $wiping
  for set in $(feature_sets "$folder/Cargo.toml" "$crate"); do
    case $set in
      none)
        # A return may stand before code that only a feature builds.
        step "$crate" lint:none 1200 cargo clippy --locked -p "$crate" --lib --no-default-features --no-deps -- \
          -D warnings -A clippy::needless-return
        if grep -q '^default = ' "$folder/Cargo.toml" && has "$folder" tests/vectors.rs; then
          step "$crate" test:none 1800 cargo test --locked -p "$crate" --no-default-features --test vectors
        fi
        continue
        ;;
      lean:*)
        files=${set#lean:}
        # shellcheck disable=SC2086
        step "$crate" test:lean 1800 cargo test --locked -p "$crate" --test ${files//,/ --test } --target "$host" \
          --config "target.$host.rustflags=['--cfg=lean', '-Cdebug-assertions=off', '-Coverflow-checks=on']"
        continue
        ;;
      all) chosen=(--all-features) ;;
      only:*) chosen=(--no-default-features "--features=${set#only:}") ;;
      *) chosen=("--features=$set") ;;
    esac
    step "$crate" "lint:$set" 1200 cargo clippy --locked -p "$crate" "${chosen[@]}" --all-targets --no-deps -- -D warnings
    step "$crate" "test:$set" 1800 cargo test --locked -p "$crate" "${chosen[@]}"
    gated=$(python3 -I -B "$tools/wiping.py" "$crate" "$set" </dev/null) || gated=--tests
    # shellcheck disable=SC2086
    if [ -n "$gated" ] && [ -n "$(holding "$crate" "${chosen[@]}" $gated)" ]; then
      step "$crate" "test:release:$set" 1800 cargo test --locked --release -p "$crate" "${chosen[@]}" $gated
    fi
  done
  for entry in $(listed "$crate" processors); do
    cpu=${entry%%:*} features=
    [ "$cpu" = "$entry" ] || features=${entry#*:}
    if supported "$cpu"; then
      step "$crate" "test:$cpu" 1800 cargo test --locked -p "$crate" --features="$features" \
        --target "$host" --config "target.$host.rustflags=['-Ctarget-cpu=$cpu']"
    else
      printf '%-18s %-10s not run\n' "$crate" "test:$cpu"
    fi
  done
  if [ "$crate" = glaze ]; then
    if python3 -c 'import mpmath' 2>/dev/null; then
      step "$crate" precision 1800 bash -c 'python3 -B "$0/tests/precision.py" "$(cargo test --locked -p glaze \
        --test precision -- --ignored --nocapture | grep -o "/.*glaze-precision.json$")"' "$folder"
    else
      printf '%-18s %-10s not run\n' "$crate" precision
    fi
  fi
  [ "$crate" != all-live ] || step "$crate" test:fit 1800 cargo test --locked --release -p all-live --lib share_of_sums -- --ignored
  if [ "$crate" = graupel ] || [ "$crate" = graupel-fhe ]; then
    step "$crate" patch 60 patch -p1 --dry-run --force --fuzz=0 --input=prototypes/graupel-acyclic/keyed.patch
  fi
  if has "$folder" examples/demo.rs; then
    step "$crate" demo 1800 cargo run --locked --release -p "$crate" --example demo
  fi
  more=$(sed -n 's/^run-features = "\(.*\)"$/\1/p' "$folder/Cargo.toml")
  # Most examples for ct.sh run on fixed seeds, which a change of a hash can break. Some draw fresh seeds.
  if [ -f "$folder/examples/ct.rs" ]; then
    step "$crate" example:ct 1800 cargo run --locked --release -p "$crate" --features="$more" --example ct
  fi
  if has "$folder" benches/rows.rs; then
    step "$crate" bench 1800 cargo bench --locked -p "$crate" --bench rows -- quick
    [ -z "$more" ] || step "$crate" "bench:$more" 1800 cargo bench --locked -p "$crate" --features="$more" --bench rows -- quick
  fi
done <<<"$crates"

rm -rf "$logs"
[ "$long" != 1 ] || { echo "no long test ran" >&2; exit 2; }
if [ $failed -eq 0 ]; then echo "all steps passed"; else echo "$failed steps failed"; exit 1; fi
