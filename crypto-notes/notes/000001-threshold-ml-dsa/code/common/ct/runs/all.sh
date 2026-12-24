#!/usr/bin/env bash
# Makes the runs of ct.sh over all crates, in code/ and in commonware/, several at a time, and sums their time. For each
# processor there is one run for each crate, on examples/ct.rs or else the demo, and one for each row of further.tsv,
# but that AArch64 leaves out the rows that set flags or levels of optimization.
#
# Use: all.sh part K N [JOBS [NAMES]]       each N-th run from the K-th on, or those of them whose name matches NAMES
#      all.sh altered K N [JOBS [NAMES]]    the same with tools/altered.py, on the one example of each crate
#      all.sh left K N [JOBS [NAMES]]       the one example of each crate, with what steps leave in frames and registers
#      all.sh sum FILE...                   the controls and verdicts of all parts, and their hours
# A line gives the name of the run, processor, verdict, the processor seconds of build and run, and the counts of places
# that are listed apart. Places that fail stand in full. Each form fails if a run fails or does not end, and sum also if
# one is missing or the files are not parts of one whole. A run that did not end gives way to a later one. Each call
# repeats the control, whose time is taken off. A sum errs high, since each part builds the shared crates again, and
# jobs side by side share memory and perhaps cores. The files .out in this folder are such sums.
# CT_KEEP names a folder that keeps the lines of runs that passed, by a hash of what they read (key.py), and gives them again.
set -u -o pipefail
code=$(cd "$(dirname "$0")/../../.." && pwd)
if [ "$1" = sum ]; then
  shift
  # The number before each line sets its place in the output.
  awk '
    /control on/ && !/^ / { sub(/^.*control on/, "control on"); if (!said[$0]++) print 2 "\t" $0 }
    / processors; rustc/ { sub(/, [0-9]+ jobs on [0-9]+ processors/, ""); if (!said[$0]++) print 1 "\t" $0 }
    $1 == "$" { for (i = 2; i < NF; i++) if ($i ~ /all.sh$/) mode = $(i + 1) }
    $1 == "runs:" { all = $4; if (!kinds[mode, all]++) mixed++ }
    /^    / { if (run) text[run] = text[run] "\001" $0; next }
    { run = "" }
    $2 ~ /^(x86-64|aarch64)/ {
      run = $1 " " $2
      if (!machines[substr($2, 1, 3)]++) families++
      twice += verdict[run] ~ /^(pass|FAIL|no-message)$/
      verdict[run] = $3; seconds[run] = $4; text[run] = $0
    }
    END {
      for (run in text) {
        print 3 "\t" text[run]
        n[verdict[run]]++
        if (verdict[run] ~ /^(pass|FAIL|no-message)$/) { ended++; hours += seconds[run] / 3600 }
      }
      for (word in n) print 4 "\t" word, n[word]
      whole = all && ended == all && !twice && mixed == 1 && families == 1
      printf "5\t%d of %d runs ended, %d stand twice\n", ended, all, twice
      printf "6\thours of one core%s: %.1f\n", whole ? "" : ", NOT WHOLE", hours
      exit !whole || n["FAIL"]
    }' "$@" | LC_ALL=C sort | cut -f2- | tr '\001' '\n'
  exit
fi
[[ $1 =~ ^(part|altered|left)$ ]] || { sed -n '6,9p' "$0"; exit 2; }
mode=$1 part=$2 parts=$3 names=${5:-} TIMEFORMAT='%U %S'
width=${4:-$(nproc)}
[ $# -ge 4 ] || [ $mode != altered ] || width=$(((width + 5) / 6))

# call WORKSPACE CRATE PROCESSOR FILE [VARIABLES]: writes the output of the check, and prints the processor seconds.
call() {
  local target= check=(bash "$code/ct.sh")
  [ -z "$kept" ] || target=$kept/$(basename "$1")
  # altered.py keeps one copy of the tree in each target folder, so jobs side by side take a folder each.
  if [ -n "${slot:-}" ] && [ $mode = altered ]; then
    target=${kept:-$code/target}/altered-$slot check=(python3 "$code/tools/altered.py")
  fi
  { time (
    eval "export ${5:-} CT_CPUS=$3"
    [ -z "$target" ] || export CT_TARGET_DIR=$target
    "${check[@]}" -C "$1" "$2" >"$4" 2>&1
  ); } 2>&1 | awk '{ print $1 + $2 }'
}

# one WORKSPACE CRATE PROCESSOR SECONDS NAME VARIABLES: a run, less the seconds of the control.
one() {
  local out seconds mark=
  [ -z "${CT_KEEP:-}" ] || mark=$CT_KEEP/$(python3 -B "$code/common/ct/runs/key.py" "$1" "$2" $mode "$3" "$5" "$6") || return 1
  [ -z "$mark" ] || [ ! -s "$mark" ] || { cat "$mark"; return; }
  out=$(mktemp) || return 1
  seconds=$(call "$1" "$2" "$3" "$out" "$6")
  awk -v crate="$2" -v name="$5" -v cpu="$3" -v seconds="$seconds" -v control="$4" -v mode=$mode '
    $1 == crate && $2 == cpu { verdict = $3 == "NOT" ? "NOT-RUN" : $3 }
    /^control on/ && !/dead frame were seen$/ || /^error/ { more = more "\n    " $0 }
    /^    (outside|freed|handed|held|own) / { n[$1]++; next }
    /^    overflow / { n[$1] = $2; next }
    /^    (stack|registers) / && mode != "left" { next }
    /^    / && !/^    (opened|Blocking) / { more = more "\n" $0 }
    END {
      printf "%s %s %s %d s", name, cpu, verdict ? verdict : "NOT-RUN", seconds - control
      split("overflow outside freed handed held own", kinds)
      for (k = 1; k <= 6; k++) if (n[kinds[k]]) printf ", %s %d", kinds[k], n[kinds[k]]
      print more
      exit verdict !~ /^(pass|no-message)$/
    }' "$out" >"$out.line"
  local ended=$?
  cat "$out.line"
  [ -z "$mark" ] || [ $ended != 0 ] || cp "$out.line" "$mark"
  rm -f "$out" "$out.line"
  return $ended
}

# take WORKSPACE CRATE PROCESSOR SECONDS NAME VARIABLES: counts a run, and lists it if it belongs to this part.
take() {
  [ $((++at % parts)) = $((part % parts)) ] && [[ $5 =~ $names ]] || return 0
  own=$((own + 1))
  printf '%s\0' "$@" >>"$jobs"
}
kept=$(printenv CT_TARGET_DIR)
[ -z "${CT_KEEP:-}" ] || mkdir -p "$CT_KEEP"
export code kept mode TIMEFORMAT
export -f call one

echo "\$ $(env | grep '^CT_' | grep -v '^CT_TARGET_DIR=\|^CT_KEEP=' | sort | tr '\n' ' ')bash common/ct/runs/all.sh $*"
echo "$({ sed -n 's/^model name.*: //p' /proc/cpuinfo; uname -m; } | head -1), $width jobs on $(nproc) processors;" \
  "$(cd "$code" && rustc -V | cut -d' ' -f1,2); $(valgrind --version)"
jobs=$(mktemp) out=$(mktemp) at=0 own=0 cpus="x86-64 x86-64-v3"
[ $mode != left ] || cpus=x86-64
[ "$(uname -m)" != aarch64 ] || cpus=aarch64
for workspace in "$code" "$code/../commonware"; do
  crates=$(cd "$workspace" && cargo tree --workspace --locked --depth 0 --prefix none --format '{p}' |
    sed -n 's/^\([^ ]*\) v[^ ]* .*(\(\/[^)]*\))$/\1 \2/p') || exit 2
  for cpu in $cpus; do
    # On a crate with no secret ct.sh runs the control alone. The first call builds it.
    while read -r crate folder; do
      grep -q '^no-secret = ' "$folder/Cargo.toml" && break
    done <<<"$crates"
    call "$workspace" "$crate" $cpu "$out" >/dev/null
    control=$(call "$workspace" "$crate" $cpu "$out")
    echo "$(basename "$workspace"), $control s: $(grep '^control' "$out")"
    while read -r crate folder; do
      if [ "$(dirname "$folder")" -ef "$code/experiments" ]; then
        continue
      elif grep -q '^no-secret = ' "$folder/Cargo.toml"; then
        [ "$part" != 1 ] || echo "$crate $cpu no-secret"
      elif [ ! -f "$folder/examples/ct.rs" ] && [ ! -f "$folder/examples/demo.rs" ]; then
        [ "$part" != 1 ] || echo "$crate $cpu no-example"
      else
        take "$workspace" "$crate" $cpu "$control" "$crate" ""
      fi
    done <<<"$crates"
    [ $mode = part ] && [ "$workspace" = "$code" ] || continue
    while IFS=$'\t' read -r crate name variables; do
      # The rows that set flags or levels of optimization are about builds for x86-64.
      [ $cpu = aarch64 ] && [[ $variables =~ CT_FLAGS|OPT_LEVEL ]] && continue
      take "$workspace" "$crate" $cpu "$control" "$crate:$name" "$variables"
    done < <(grep -v '^#' "$code/common/ct/runs/further.tsv")
  done
done
echo "runs: $own of $at"
[ $own -gt 0 ] || exit 2
# The runs that took longest in the stored sums start first.
python3 - "$jobs" "$code/common/ct/runs/${mode/part/all}.out" <<'END'
import re, sys
took = {(a, b): int(s) for a, b, s in re.findall(r"(?m)^(\S+) (\S+) \S+ (\d+) s", open(sys.argv[2]).read())}
words = open(sys.argv[1]).read().split("\0")[:-1]
runs = sorted((words[i:i + 6] for i in range(0, len(words), 6)), key=lambda run: -took.get((run[4], run[2].replace("aarch64", "x86-64")), 0))
open(sys.argv[1], "w").write("".join(word + "\0" for run in runs for word in run))
END
xargs -0 -r -n 6 -P "$width" --process-slot-var=slot bash -c 'one "$@"' one <"$jobs"
failed=$?
rm -f "$jobs" "$out"
exit $((failed != 0))
