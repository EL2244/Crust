#!/bin/bash
# run.sh fuzz | keep | faults SECONDS [PATTERN]   from the folder code; JOBS processes (default 4), AWSLC and OUT as in the Makefile
#   fuzz    runs each fuzzer from its corpus and prints: fuzzer, inputs, edges of the C reached, failures
#   keep    the same, then replaces each corpus by a small set of the inputs found that reaches the same edges and outcomes
#   faults  plants each fault of faults.txt that matches PATTERN and prints: fuzzer, file, change, whether the corpus shows it
#           in make check, and the seconds in which a search from no inputs finds it
set -emo pipefail
case $1$2 in fuzz?* | keep?* | faults?*) ;; *) sed -n 2,6p "$0"; exit 2 ;; esac
out=$(realpath -m "${OUT:-build}") jobs=${JOBS:-4} status=0
export AWSLC=$(realpath "${AWSLC:-../bench/compare/work/src/aws-lc-sys/aws-lc}")
build() { make -s -j"$jobs" "$@" > "$out.txt" 2>&1 || { cat "$out.txt" >&2; exit 1; }; }
plain() { build OUT="$1/test" CFLAGS='-O2 -DFASTPQ_ALL_WIDTHS' "$1/test/$2"; } # as in make check
search() { # program, seconds; in a folder that holds found/
  "$1" -jobs="$jobs" -workers="$jobs" -max_total_time="$2" -max_len=256 -len_control=0 -timeout=120 -entropic_scale_per_exec_time=1 \
    -print_final_stats=1 found > /dev/null 2>&1
}
build fuzz OUT="$out"
if [ "$1" != faults ]; then
  for f in sha3 kem dsa; do
    w=$out/search/$f; rm -rf "$w"; mkdir -p "$w/found" "$w/least"
    while read -r hex _; do printf "$(sed 's/../\\x&/g' <<< "$hex")" > "$w/found/$(sha1sum <<< "$hex" | cut -c1-16)"; done < tests/fuzz/$f.txt
    (cd "$w" && search "$out/fuzz/fuzz_$f" "$2") || status=1
    printf 'fuzz_%s\t%s\t%s\t%s\n' $f "$(cat "$w"/fuzz-*.log | awk '/number_of_executed_units/ { n += $2 } END { print n }')" \
      "$(cat "$w"/fuzz-*.log | grep -ao 'cov: [0-9]*' | sort -k2n | tail -n 1 | cut -c6-)" $((jobs - $(cat "$w"/fuzz-*.log | grep -ac '^Done')))
    [ "$1" = keep ] && [ $status = 0 ] || continue
    "$out/fuzz/fuzz_$f" -set_cover_merge=1 -use_counters=$([ $f = sha3 ] && echo 1 || echo 0) "$w/least" "$w/found" 2> /dev/null
    for x in "$w"/least/*; do od -An -v -tx1 "$x" | tr -d ' \n'; echo; done > "$w/least.txt"
    "$out/awslc/fuzz_$f" - "$w/least.txt" | LC_ALL=C sort -u > "$w/kept.txt"; cp "$w/kept.txt" tests/fuzz/$f.txt
  done
  exit $status
fi
for f in sha3 kem dsa; do plain "$out" fuzz_$f; "$out/test/fuzz_$f"; done
while IFS=$'\t' read -r f file change; do
  case $file in asm/$(uname -m)/* | c/*) ;; *) continue ;; esac
  w=$out/fault; rm -rf "$w"; mkdir -p "$w/found" "$w/build"; cp -a Makefile asm c include tests tools "$w"; cp -a "$out"/{aws-lc,awslc,fuzz,test} "$w/build"
  cd "$w"; sed -i "$change" "$file"; build fuzz FUZZERS=fuzz_$f OUT=build; plain build fuzz_$f
  { build/test/fuzz_$f; } > /dev/null 2>&1 && corpus=no || corpus=yes
  SECONDS=0; search build/fuzz/fuzz_$f "$2" &
  until input=$(compgen -G 'crash-*' | head -n 1) || ! kill -0 $! 2> /dev/null; do sleep 1; done
  found=$SECONDS; sleep 1; kill -- -$! 2> /dev/null || true; wait $! || true
  # The input must fail with the fault and pass without it.
  [ -n "$input" ] && ! build/fuzz/fuzz_$f "$input" 2> /dev/null && "$out/fuzz/fuzz_$f" "$input" 2> /dev/null || { found=none status=1; cat fuzz-*.log >&2; }
  printf 'fuzz_%s\t%s\t%s\t%s\t%s\n' $f "$file" "$change" $corpus $found
  cd - > /dev/null
done < <(grep -e "$3" tests/fuzz/faults.txt)
exit $status
