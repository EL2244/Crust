#!/bin/bash
# record.sh VECTORS SECONDS   from the folder code; JOBS processes for fuzzing and Lean (default 4)
# Writes results/differential-ARCH.txt for this processor: the complete vectors in VECTORS (vectors/README.md) through the C
# and the crate, the comparison with AWS-LC of bench/compare on each target, and SECONDS of each fuzzer. With LEAN=1 it also
# writes results/differential-lean.txt: the vectors through the Lean specifications. Needs compare.py fetch awslc.
jobs=${JOBS:-4} status=0 rows=
export VECTORS=$(realpath "$1") AWSLC=$(realpath "${CMP:-../bench/compare/work}/src/aws-lc-sys/aws-lc")
row() { rows+=$(printf '\n%s\t%s\t%s\t%s\t%s' "$@"); [ "$5" = 0 ] || status=1; }
store() { # NAME PATH..
  (cd .. && echo "test	build	targets	cases	failures$rows" |
    python3 ../../tools/check/record.py write differential results/differential-$1.txt $([ $status = 0 ] && echo PASS || echo FAIL) "${@:2}") || status=1
  rows=
}
lines=$(cat "$VECTORS"/*.txt | wc -l)
mkdir -p build
for cc in gcc clang; do
  for t in check check-sanitize check-portable; do
    { make -s -j2 $t CC=$cc OUT=build/$cc-$t VECTORS="$VECTORS"; echo "status $?"; } > build/$cc-$t.txt 2>&1 &
  done
done
wait
for f in build/{gcc,clang}-check*.txt; do
  while read -r name targets cases bad; do row "$name" "$(basename $f .txt)" $targets $cases $bad; done < <(awk '/^build/ { sub(".*/", ""); t = $0 }
    / cases on / { print t, $4, $1 / (t ~ /fuzz/ ? 1 : $4), $6 } /^status/ { print "all", "-", "-", $2 }' $f)
done
targets=$(awk '/cpu/ { print $3 % 256 }' build/gcc-check/secrets/residue.txt | sort -un | paste -sd,)
[ -n "$targets" ] || status=1
for t in check-rust check-rust-sanitize; do make -s $t > build/log.txt 2>&1; row crate $t 2 $lines $?; done
make -s check-miri > build/log.txt 2>&1; row crate check-miri - 1 $?
make -s check-miri-faults > build/log.txt 2>&1; e=$?; row crate check-miri-faults - $(wc -l < rust/faults.txt) $e
CPU=none ../bench/compare/compare.py build awslc > /dev/null || status=1
FORCE=$targets NDIFF=10000 ../bench/compare/compare.py check ours > build/log.txt || status=1
while read -r _ _ name cases _ bad _; do row diff "${name%:}" 1 $cases $bad; done < <(grep ours@ build/log.txt)
tests/fuzz/run.sh fuzz $2 > build/log.txt || status=1
while read -r name cases edges bad; do row $name "$2 s, $jobs processes, $edges edges" all $cases $bad; done < build/log.txt
store $(uname -m) code/{Makefile,Cargo.toml,Cargo.lock,asm,c,include,rust,tests,tools/loads.awk} vectors/{convert.py,sources.sha256} \
  bench/compare/{diff.c,pq.h,plugs/{awslc,ours}}
if [ -n "$LEAN" ]; then
  export LEAN_NUM_THREADS=$jobs
  (cd ../lean && lake -q build kemvectors dsavectors >&2 && .lake/build/bin/kemvectors "$VECTORS"/*_{kem,sha3}.txt &&
    .lake/build/bin/dsavectors "$VECTORS"/*_dsa.txt) > build/log.txt || status=1
  while read -r name cases _ bad _; do row "$(basename ${name%:})" Lean - $cases $bad; done < build/log.txt
  store lean $(cd .. && lean/tools/under.py KemVectors DsaVectors) vectors/{convert.py,sources.sha256}
fi
exit $status
