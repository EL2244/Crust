#!/bin/sh
# join.sh: writes ../small/asm/machine_aarch64.S from its two parts, unless it is there, and checks its size and sum.
cd "$(dirname "$0")"; f=../small/asm/machine_aarch64.S
[ -e $f ] && exit 0
cat machine_aarch64.1 machine_aarch64.2 > $f.new && [ "$(cksum < $f.new)" = "348311657 5921265" ] && mv $f.new $f
