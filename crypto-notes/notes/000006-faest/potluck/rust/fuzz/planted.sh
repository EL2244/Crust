#!/bin/bash
# planted.sh [DIRECTORY]: plants each fault of DIRECTORY/planted.txt (this directory by default) in a copy of the
# sources. The named target must crash within ten minutes, starting from an empty corpus, on an input that crashes
# it again within nine runs and that the target passes nine times without the fault.
set -euo pipefail
ours=$(cd "$(dirname "$0")/.." && pwd -P)
theirs=$(cd "${1:-$ours/fuzz}/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
copy() {
  for source in "$ours" "$theirs"; do
    mkdir -p "$1/${source##*/notes/}" || return
    tar -C "$source" --exclude target --exclude corpus --exclude artifacts --exclude results --exclude '*.log' -c . |
      tar -C "$1/${source##*/notes/}" -x || return
  done
  cd "$1/${theirs##*/notes/}"
}
plant() {
  IFS='|' read -r target name file change <<< "$1"
  set -o pipefail
  directory=$(mktemp -d -p "$work") && copy "$directory" || { echo "FAIL  not copied: $name"; return; }
  sed -i "$change" "crates/$file"
  ! cmp -s "crates/$file" "$theirs/crates/$file" || { echo "FAIL  not planted: $name"; return; }
  fuzz/run.sh 600 $target > /dev/null 2>&1 || true
  [ -e fuzz/$target.log ] || { echo "FAIL  not built: $name"; return; }
  input=$(find fuzz/artifacts/$target -name 'crash-*' -print -quit)
  program=fuzz/target/x86_64-unknown-linux-gnu/release/$target
  if [ -z "$input" ] || $program "$input" -runs=9 -rss_limit_mb=4096 > again.log 2>&1; then echo "FAIL  missed: $name"
  elif ! "$work/sound/${theirs##*/notes/}/$program" "$input" -runs=9 -rss_limit_mb=4096 > /dev/null 2>&1; then echo "FAIL  not due to the fault: $name"
  else
    found=$(grep -m1 -o 'AddressSanitizer: [a-z-]*\|panicked at [^:]*' again.log | sed 's,at .*/\(crates\|src\)/,at \1/,')
    [ -n "$found" ] || echo "FAIL  found otherwise: $name"
    echo "| $target | $name | $found | $(awk -v n=${WORKERS:-1} '/panicked|ERROR/ {exit} /^#[0-9]/ {runs = substr($1, 2)} END {print n * (runs + 1)}' fuzz/$target.log) |"
  fi
  rm -rf "$directory"
}
(copy "$work/sound" && fuzz/run.sh 1 > run.log 2>&1 || { tail run.log; exit 1; })
export -f copy plant; export ours theirs work
printf '| Target | Planted fault | Found as | After about this many runs |\n| --- | --- | --- | --: |\n'
xargs -d '\n' -a "$theirs/fuzz/planted.txt" -P "${JOBS:-4}" -n 1 bash -c 'plant "$0"' | sort |
  awk -v n="$(wc -l < "$theirs/fuzz/planted.txt")" '{print} /^FAIL/ {rc = 1} END {exit rc || NR != n}'
