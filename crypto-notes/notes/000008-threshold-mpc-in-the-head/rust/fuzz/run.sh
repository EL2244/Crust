#!/bin/bash
# run.sh [SECONDS [TARGET...]]: runs the targets in parallel under AddressSanitizer, WORKERS processes each, on the
# corpus of earlier runs. Prints the executions and the edges covered. With MQOM_LIBRARIES
# set to a directory in which code/reference/build_mqom.sh has built mqom-SET.so for both sets, verify and signer
# compare their verdicts with the reference code.
# Needs `cargo install --locked cargo-fuzz@0.13.2`.
set -euo pipefail
cd "$(dirname "$0")"
seconds=${1:-300}; shift || true
# Sanitizers are an unstable compiler option; RUSTC_BOOTSTRAP lets a stable compiler accept it.
export RUSTC_BOOTSTRAP=1 RUSTFLAGS="${RUSTFLAGS:--Ctarget-cpu=native}"
TMPDIR=$(mktemp -d -p /dev/shm); export TMPDIR
trap 'rm -r "$TMPDIR"' EXIT
cargo fetch -q --locked
targets=${*:-$(cargo fuzz list --fuzz-dir .)}
unset TF_SKIP_CHECK
release=x86_64-unknown-linux-gnu/release
for t in $targets; do
  case $t in
    # Tracing comparisons makes these several times slower, and cannot help against fresh randomness.
    keygen | presign)
      cargo fuzz build --fuzz-dir . --no-trace-compares --target-dir target/untraced $t
      install -D target/untraced/$release/$t target/$release/$t ;;
    *) cargo fuzz build --fuzz-dir . $t ;;
  esac
done
[ -n "${MQOM_LIBRARIES:-}" ] || echo "skip  comparison with the reference code: MQOM_LIBRARIES is not set"
fuzz() {
  target/$release/$1 corpus/$1 -artifact_prefix=artifacts/$1/ -max_total_time=$seconds \
    -max_len=512 -len_control=0 -timeout=120 -rss_limit_mb=4096 && echo "exit 0"
}
for t in $targets; do
  mkdir -p corpus/$t artifacts/$t
  (for w in $(seq ${WORKERS:-1}); do fuzz $t 2>&1 & done > $t.log; wait
    awk -v t=$t -v n=${WORKERS:-1} '/exit 0$/ {done++} /DONE/ {runs += substr($1, 2); if ($4 > edges) edges = $4}
      END {if (done == n && runs) print "ok   ", t, runs, "runs,", edges, "edges"; else print "FAIL ", t ": fuzz/" t ".log"}' $t.log) &
done | awk -v n="$(wc -w <<< "$targets")" '{print} /^ok/ {ok++} END {exit !(ok && ok == n)}'
