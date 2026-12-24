#!/bin/bash
# trial.sh, on AArch64: times trial decapsulation, in microseconds per record, and writes the medians to measured/trial.txt.
set -o pipefail; cd "$(dirname "$0")" || exit 1; T=../../delivery/trial-decapsulation
[ $(uname -m) = aarch64 ] || { echo "needs an AArch64 machine" >&2; exit 1; }
(cd "$T" && bash build.sh n && O=np bash build.sh n -DNOASM && O=every bash build.sh n -DEVERY=1 && bash build.sh nc) || exit 1
row() { # label, program, keys, records, accounts, pairs
  m=$($T/bin/$2 s 2 $3 $4 $5 $6 | sed 's/.*median \([0-9.]*\).*/\1/') || exit 1; echo -e "$1\t$m"
}
{
  for g in 1 8 32 128 256; do row "$g keys, list of 4" n $g 256 1 4; done
  row "eight accounts, list of 4" n 8 256 8 4
  for g in 8 32 128 256; do row "$g keys, list of 4,095" n $g 256 1 4095; done
  row "eight accounts, list of 4,095" n 8 256 8 4095
  row "8 keys, no assembly" np 8 256 1 4
  row "8 keys, plain C" nc 8 256 1 4
  row "8 keys, re-encrypting under every key" every 8 256 1 4
  row "8 keys, a lone record" n 8 1 1 4
  row "8 keys, a lone record, plain C" nc 8 1 1 4
} > measured/trial.txt
