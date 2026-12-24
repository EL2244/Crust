#!/bin/bash
# images.sh [FOLDER]: writes the machine code of each assembly file, as GNU as and ld give it, into Gen/Image or FOLDER.
set -e; cd "$(dirname "$0")/.."; out=${1:-Gen/Image}; mkdir -p "$out"
lake -q build isa/images 2> /dev/null
for f in ../code/asm/*/*.S; do n=$(basename $f .S)
  case $f in */x86_64/*) set -- x86 x86_64-linux-gnu- ;; *) set -- a64 aarch64-linux-gnu- ;; esac
  ../../000015-processor-model/lean/.lake/build/bin/images $1 PQ.Image.$n "$out/$n.lean" $2 -I../code/asm/include -Wa,-I../code/asm/include -- $f
done
