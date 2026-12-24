#!/bin/bash
# build.sh SRC [NAME ARCH CC "CFLAGS" "RUSTFLAGS" "ENV"]   SRC: unused. With SRC alone, every build in builds.txt.
set -e; H=$(cd "$(dirname "$0")" && pwd); S=$(cd "$1" && pwd); T=${CMP:?}/cc
one(){ n=$1 a=$2 cc=$3 fl=$4 rf=$5 ev=$6; want $n $a || return 0; b=$CMP/build/$n-$a; t=x86_64-unknown-linux-gnu; [ $a = arm ] && t=aarch64-unknown-linux-gnu; u=$(echo $t | tr - _)
 rm -rf "${b:?}"; (cd "$H"; env CARGO_TARGET_DIR=$b CC_$u=$T/$cc-$a CFLAGS_$u="$fl" RUSTFLAGS="$rf" $ev \
  cargo build -q --release --locked --target $t)
 CC=$T/$cc-$a plug-link $n $a $b/$t/release/libplug.a; rm -rf "${b:?}"; }
if [ -n "$2" ]; then one "$2" "$3" "$4" "$5" "$6" "$7"; else grep -v '^#' $H/builds.txt | while IFS='|' read n a cc fl rf ev; do one $n $a $cc "$fl" "$rf" "$ev" < /dev/null; done; fi
