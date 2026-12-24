#!/bin/bash
# flat-run.sh [SETS]: runs the translations of the three builds of aggregate-flat-verify on their published sets of up to 64
# keys (FlatRun.lean, compiled by fast/run.py, whose header names the settings). The two larger sets, 142/digest-small-256 and
# 142/unrounded, run when they are named, in about 1 and 3 minutes. A registered set named with :derive at its end runs the
# translated Derive in place of its changes, in about 100 core-minutes, with the cosets as parallel tasks (fast/cosets.txt).
# Each object, each listed change of one bit and each forged
# object must give the verdict that its row names. SHA-512 is an outside call, so it is first compared with sha512sum.
# As a control, one bit of the table of terms is changed, and the object must then be refused. The permutation of SHAKE
# runs in C (fast/keccak.txt). A set is BUILD/NAME. CODE names the folder code if it lies elsewhere. Exit 0 is a pass.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
code=$(cd "${CODE:-$here/../../../code}" && pwd)/aggregate
export FAST_EDITS=$here/fast/keccak.txt:$here/fast/cosets.txt
run() { python3 "$here/fast/run.py" FlatRun "$@"; }
sets=${*:-142/no-digest-12 142/digest-12 142/no-digest 142/digest 142/no-digest-small 142/digest-small
  203/half-12 203/half 203/whole 203/registered registered/registered-12 registered/registered}
bad=0
part=$(mktemp) || exit 2
trap 'rm -f "$part"' EXIT
for n in 0 1 111 112 127 128 239 240 59418; do
  head -c $n "$code/flat-verify/data/digest.dat" > "$part"
  [ "$(run sha512 "$part")" = "$(sha512sum < "$part" | cut -c1-128)" ] || { echo "SHA-512 differs on $n bytes"; bad=1; }
done
for s in $sets; do
  name=${s#*/}
  case $s in *:derive) run "$code" "${s%/*}" "${name%:derive}" derive ;; *) run "$code" "${s%/*}" "$name" ;; esac || bad=1
done
for s in 142/no-digest-12 203/whole registered/registered-12; do
  got=$(run "$code" "${s%/*}" "${s#*/}" spoil 60000 | head -n 1)
  case $got in fail*'slot table'*) echo "control $s: refused" ;; *) echo "control $s: not seen, $got"; bad=1 ;; esac
done
if [ $bad = 0 ]; then echo pass; else echo fail; exit 1; fi
