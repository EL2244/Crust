#!/bin/bash
# run.sh [NAME..]: proves and verifies with tower/params/NAME.txt (all files by default), and writes runs/NAME.out.
# RUNS sets the number of runs over a preimage (5). Aggregates use five inner proofs of 2 or 3 transactions and one of 128, kept in inner/.
# run.sh inner: only builds the programs and makes those inner proofs.
# run.sh tests: the unit tests, small towers under attack, and a full-size aggregate under attack (runs/tests.out).
# run.sh rounds: checks the program's rounds against the certificate, and gives its peak memory (runs/rounds.out).
cd "$(dirname "$0")" || exit; export RUSTFLAGS="-C target-cpu=native"; mkdir -p runs inner
[ -n "$BIN" ] || { (cd tower && cargo build --release -q) && (cd base-layer && cargo build --release -q) || exit 1; }
P=${BIN:-tower/target/release}/proxy; A=${BIN:-base-layer/target/release}
inner() { for i in 1 2 3 4 5; do [ -f inner/a$i.bin ] || "$A/base-layer" inner $((2 + i % 2)) $i inner/a$i.bin > /dev/null || return; done; [ -f inner/a128.bin ] || "$A/base-layer" inner 128 1 inner/a128.bin > /dev/null; }
[ "$1" != inner ] || { inner; exit; }
set -o pipefail; status=0
for n in ${@:-$(ls tower/params | sed -n 's/\.txt$//p')}; do f=tower/params/$n.txt
  { echo "$(sed -n 's/^model name.*: //p' /proc/cpuinfo | head -1), prover on ${RAYON_NUM_THREADS:-$(env -u OMP_NUM_THREADS nproc)} threads"
    case $n in
      tests) inner && (cd tower && cargo test --release 2>&1 | grep '^test .*\.\.\.' | sort) && "$A/aggregate" tower/params/aggregate-d2.txt --tests inner/a128.bin;;
      rounds) inner && for g in tower/params/*.txt; do echo $(basename $g .txt) $(case $g in */agg*) ROUNDS=1 "$A/aggregate" $g inner/a1.bin;; *) ROUNDS=1 "$P" $g 1;; esac 2> /dev/null | grep '^rounds'); done | python3 agree.py;;
      aggregate*) inner && "$A/aggregate" "$f" inner/a[1-5].bin && "$A/aggregate" "$f" inner/a128.bin | grep -v mean;;
      *) "$P" "$f" "${RUNS:-5}";;
    esac; } > "runs/$n.out" 2>&1 || status=1
done
exit $status
