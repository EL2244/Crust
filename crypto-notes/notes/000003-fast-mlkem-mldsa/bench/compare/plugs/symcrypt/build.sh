#!/bin/bash
# build.sh SRC: the build reads the commit from git, so an unpacked archive is given an empty one
set -e; O=$(dirname $(realpath $0))/one.sh; S=$1
[ -d $S/.git ] || { git -C $S init -q; git -C $S -c user.name=build -c user.email=build@localhost commit -q --allow-empty -m build; }
HX="-fno-stack-protector -fcf-protection=none -fno-stack-clash-protection -U_FORTIFY_SOURCE"; HA="-fno-stack-protector -mbranch-protection=none -fno-stack-clash-protection -U_FORTIFY_SOURCE"
for a in x86 arm; do $O $S symcrypt $a gcc14 ""; $O $S symcrypt-rust $a gcc14 "" -; done
three(){ $O $S symcrypt-tuned.$1 $2 $3 "$4"; $O $S symcrypt-tuned2.$1 $2 clang22 "$4 -flto"; $O $S symcrypt-rust-tuned.$1 $2 clang22 "$4 -flto" $1; }
for c in graniterapids emeraldrapids sapphirerapids icelake-server cascadelake znver5 znver4 znver3; do three $c x86 gcc15 "-march=$c $HX"; done
for c in neoverse-v2 neoverse-v1; do RF=-Ctarget-feature=-sve three $c arm gcc14 "-march=armv8.4-a+crypto+sha3+sm4 -mtune=$c $HA"; done
three neoverse-n1 arm gcc14 "-march=armv8.2-a+crypto -mtune=neoverse-n1 $HA"
