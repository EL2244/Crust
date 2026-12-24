#!/bin/bash
# usage: Test/Replay/run.sh      (see README.md)
# Rust writes transcripts, and the parties of the Lean definitions must send the same bytes.
# JOBS is the number of parallel jobs.
set -eo pipefail; ulimit -s unlimited; export LEAN_ABORT_ON_PANIC=1 PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")/../.."; export RUST=$PWD/../rust LIST=$PWD/Test/Replay
# Copies in OUT find notes 000006 and 000014 at the same relative paths.
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
OUT=$work/note; mkdir -p "$OUT/signing"; ln -s "$(realpath ../..)"/{000006-faest,000014-standards} "$work"

lake -q build replay-signing; cp .lake/build/bin/replay-signing "$OUT"
transcript() { (cd "$RUST"; cargo run -q --locked --release -p mqom-threshold --example replay_signing "${@:2}") > "$OUT/signing/$1.txt"; }
for scene in one overlap allot external shares pads; do
  transcript 2-of-3-$scene gf16-fast-ct rep3 2 3 $scene; transcript 3-of-5-$scene gf16-fast-ct shamir 3 5 $scene
done
transcript 4-of-7-one gf16-fast-ct shamir 4 7 one; transcript 2-of-3-short gf16-short-ct rep3 2 3 one
printf '%s\n' "$OUT"/signing/*.txt | xargs -P "${JOBS:-4}" -n 1 "$OUT/replay-signing" | sort
python3 ../../000006-faest/lean/Test/Replay/planted.py "$OUT" signing mqom-threshold
echo "passed: signing"
