#!/bin/bash
# serac-run.sh: plays the vectors of the crate serac through the translations of serac, nunatak-cores,
# seed-engine, moulin-core, clmul and mldsa (SeracRun.lean, built by fast/run.py, with the hash calls of the folder moulin-real,
# the stand-ins of serac-edits.txt, AES-256 as SeracRun.lean writes it and ML-KEM of RimeKem.lean). It plays all rows of the three files. Then it flips a bit
# of the seeds of one purpose and party at a time, and each such run must differ in as many values as its line says (none for the noise of the sealed form). CODE names the folder code if it lies elsewhere. It needs what fast/run.py
# needs. The longest row takes ten minutes. Exit 0 is a pass.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
code=$(cd "${CODE:-$here/../../../code}" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export FAST_FIRST=$here/moulin-real FAST_EDITS=$here/serac-edits.txt
vectors=$code/serac/vectors
play() { # play AGREE DIFFER FILE T N [SEED]: the run must end with these counts of values
  local s=0 out
  out=$(python3 "$here/fast/run.py" SeracRun "$vectors/$3.txt" "${@:4}" 2> /dev/null) || s=$?
  echo "${*:3}: exit $s: $out"
  [ $s = $(($2 > 0)) ] && [[ $out == "agree $1 differ $2 "* ]] && echo >> "$work/passed" || touch "$work/failed"
}
play 5 0 keys 2 3
for row in "3 5" "7 10"; do play 5 0 keys $row & done
for row in "2 3" "3 4" "7 10"; do play 3 0 runs $row & done
for row in "2 3" "3 4" "5 5"; do play 3 0 sealed $row & done
play 2 3 keys 2 3 keygen 1 &
play 1 2 runs 2 3 noise 2 &
play 1 2 runs 3 4 salt 0 &
play 3 0 sealed 3 4 noise 2 & # Join reads no fresh bytes
play 0 3 sealed 3 4 lasting 1 &
wait
[ "$(cat "$vectors"/{keys,runs,sealed}.txt | grep -vc '^#')" = 33 ] && [ ! -e "$work/failed" ] && [ "$(grep -c '' "$work/passed")" = 14 ] && echo pass || { echo fail; exit 1; }
