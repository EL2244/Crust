#!/usr/bin/env bash
# Coverage-guided fuzzing with libFuzzer. It needs Linux and: cargo install --locked cargo-fuzz@0.13.2
#
# Use: run.sh targets SECONDS [TARGET...]    the targets in fuzz_targets/
#      run.sh campaigns SECONDS [CRATE...]   each campaign of altered messages in the crates of campaigns.txt
#      run.sh control SECONDS [START]        the faults of planted.tsv (whose line starts so), each of which must be found
# Each target or campaign gets SECONDS on one core, and JOBS of them run side by side. One line is printed for each.
# Corpora, logs and inputs that fail stay in the folder WORK, by default target/work.
set -euo pipefail
cd "$(dirname "$0")"
mode=${1:-} seconds=${2:-60} jobs=${JOBS:-$(nproc)}
[[ $mode == @(targets|campaigns|control) ]] || { sed -n '4,6p' run.sh; exit 2; }
shift $(($# < 2 ? $# : 2))
mkdir -p "${WORK:=target/work}"/{corpus,log,found}
here=$PWD work=$(realpath "$WORK") host=$(rustc -vV | sed -n 's/^host: //p')
export here work host seconds RUST_MIN_STACK=67108864
unset RUSTFLAGS

# one NAME COMMAND...: runs the command, which reads the arguments of libFuzzer from FUZZ_ARGS, and prints its line.
one() {
  local name=$1 log=$work/log/$1 end=pass
  shift
  mkdir -p "$work/corpus/$name"
  export FUZZ_ARGS="-max_total_time=$seconds -timeout=3600 -rss_limit_mb=4096 -len_control=0 -print_final_stats=1 \
-entropic_scale_per_exec_time=1 -artifact_prefix=$work/found/$name- $work/corpus/$name"
  "$@" > /dev/null 2> "$log" && grep -q '^Done [1-9]' "$log" && ! grep -q '^ends: 0 refused, 0 borne' "$log" ||
    end="FAIL $(grep -am1 -A1 'panicked\|^fault\|ERROR' "$log" | tr '|\n' '  ')"
  echo "$name | $(sed -n 's/^campaign [0-9]*: \(.*\), .*/\1 | /p' "$log")$(sed -n 's/^stat::number_of_executed_units: *//p' "$log") inputs" \
    "| $(sed -n '/INITED/,$s/.*cov: \([0-9]*\).*/\1/p' "$log" | sed -n '1p;$p' | paste -sd/) edges | $(sed -n 's/^ends: \(.*\)/\1 | /p' "$log")$end"
}
target() { exec "$1" -max_len=512 $FUZZ_ARGS; }
side_by_side() { xargs -P "$jobs" -L 1 bash -c 'one "$@"' one | sort | awk '{print} /\| FAIL/ {bad = 1} END {exit bad}'; }

# copy FOLDER: copies the workspace and goes there. patched makes harness hand its campaigns to libFuzzer.
copy() {
  mkdir -p "$1/code" && ln -sfn "$here/../../specs" "$1"
  tar -C "$here/.." --exclude=target -c . | tar -C "$1/code" -x
  cd "$1/code"
}
patched() {
  patch -s -p1 < "$here/copy.patch"
  install -D "$here/replay.rs" common/harness/src/hostile/replay.rs
  install -D "$here/src/edit.rs" common/harness/src/hostile/replay/edit.rs
  install "$here/planted.rs" common/harness/tests/hostile_planted.rs
}

# campaigns CRATE FEATURES: prints a job for each campaign of the tests named hostile, and one that fails for a test
# that does not pass with its campaigns left out.
campaigns() {
  local library file program test out
  library=$(ls -t "$here/target/$host"/release/build/libfuzzer-sys-*/out/libfuzzer.a | head -n 1)
  RUSTFLAGS="-Clink-arg=$library -Clink-arg=-lstdc++ -Clink-arg=-lgcc -Awarnings" RUSTC_WORKSPACE_WRAPPER=$here/counters.sh \
    cargo test --locked --release --target "$host" -p "$1" --features="$2" --test '*hostile*' --no-run 2>&1 |
    tee "$work/log/build.$1" | sed -n 's/^ *Executable .*\/\(.*\)\.rs (\(.*\))$/\1 \2/p' | while read -r file program; do
    # A later build under other features may replace the program.
    cp "$program" "../$1.$file" && program=$(realpath "../$1.$file")
    for test in $("$program" --list | sed -n 's/: test$//p'); do
      out=$("$program" --exact "$test" --nocapture 2>&1) || echo "$1.$file.$test false"
      for n in $(sed -n 's/^campaign \(.*\) passed over$/\1/p' <<< "$out"); do
        echo "$1.$file.${test//::/.}.$n env FUZZ_CAMPAIGN=$n $program --exact $test --nocapture"
      done
    done
  done | grep . || echo "$1 false"
}

# plant N: runs line N of planted.tsv on a fresh copy.
plant() {
  local name file old new due text line
  IFS=$'\t' read -r name file old new due < <(sed -n "$1p" "$here/planted.tsv")
  rm -rf "$work/planted/$1" "$work/corpus/planted.$1" && copy "$work/planted/$1"
  if [ "$file" != - ]; then
    text=$(< "$file") && echo "${text/"$old"/"$new"}" > "$file"
  fi
  if [[ $name == *.* ]]; then
    patched && line=$(one "planted.$1" $(campaigns "${name%%.*}" "" | grep "^$name " | cut -d' ' -f2-))
  else
    (cd fuzz && cargo fuzz build -s none --fuzz-dir . "$name" 2> "$work/log/build.$1")
    line=$(one "planted.$1" bash -c "target fuzz/target/$host/release/$name")
  fi
  echo "$name | $file |${line#*|} | $([[ ${line##*|} =~ $due ]] && echo as due || echo MISSED)"
  rm -rf "$work/planted/$1"
}
export -f one target copy patched campaigns plant

cargo metadata --locked --format-version=1 > /dev/null
cargo fuzz build -s none --fuzz-dir . >&2
case $mode in
  targets)
    for name in ${*:-$(cargo fuzz list --fuzz-dir .)}; do
      echo "$name bash -c 'target target/$host/release/$name'"
    done | side_by_side
    ;;
  campaigns)
    copy "$work" && patched
    for crate in ${*:-$(grep -v '^#' "$here/campaigns.txt" | cut -d' ' -f1)}; do
      read -r _ features single < <(grep "^$crate\( \|$\)" "$here/campaigns.txt") || echo "$crate false"
      campaigns "$crate" "${features#-}" | sed "s/ env / env ${single:+FUZZ_SINGLE=1 }/"
    done | side_by_side
    ;;
  control)
    lines=$(grep -n "^${1:-[^#]}" planted.tsv | cut -d: -f1)
    xargs -P $(((jobs + 3) / 4)) -n 1 bash -c 'plant $0' <<< "$lines" | sort |
      awk -v due="$(wc -l <<< "$lines")" '{print} /\| as due$/ {seen++} END {exit seen != due}'
    ;;
esac
