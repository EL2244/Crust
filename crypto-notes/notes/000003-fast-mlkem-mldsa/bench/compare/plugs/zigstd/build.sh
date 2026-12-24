#!/bin/bash
# build.sh : Zig 0.16.0 on PATH.  WHAT="x86 arm CPU.." (default: x86 arm); x86 and arm are -mcpu=baseline, CPU gives zigstd-tuned.CPU
set -e; cd "$(dirname "$0")"; Z=zig; D=${CMP:?}/build/zig; mkdir -p "$D"
for w in ${WHAT:-x86 arm}; do
  case $w in x86|arm) a=$w; o=${NAME:-zigstd}; c=baseline;; *) a=x86; [[ $w = neoverse* ]] && a=arm; o=${NAME:-zigstd-tuned}.$w; c=$(echo $w | tr - _)$XCPU;; esac
  [ $w = cascadelake ] && c=x86_64_v3   # faster than cascadelake there
  [ -n "$CPU" ] && c=$CPU
  t=x86_64-linux-gnu.2.39; [ $a = arm ] && t=aarch64-linux-gnu.2.39
  $Z build-obj plug.zig -O${OPT:-ReleaseFast} -target $t -mcpu=$c -lc -fPIC -ffunction-sections -fllvm -fstrip $ZFLAGS --cache-dir $D/cache --global-cache-dir $D/gcache -femit-bin=$D/$o-$a.o
  plug-link $o $a $D/$o-$a.o
done
