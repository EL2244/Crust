#!/bin/bash
# build.sh SRC: release 2.1.0
set -e; O=$(dirname $(realpath $0))/one.sh
HX="-fno-stack-protector -fcf-protection=none -fno-stack-clash-protection -U_FORTIFY_SOURCE"; HA="-fno-stack-protector -mbranch-protection=none -fno-stack-clash-protection -U_FORTIFY_SOURCE"
$O $1 mld21 x86 clang22 "-mavx2 -mbmi -mbmi2 -mpopcnt" auto
$O $1 mld21 arm gcc15 "" auto
for t in tuned:gcc14 tuned2:gcc15 tuned3:clang22; do
  for c in graniterapids emeraldrapids sapphirerapids icelake-server cascadelake znver5 znver4 znver3; do $O $1 mld21-${t%:*}.$c x86 ${t#*:} "-march=$c $HX" auto; done
  for c in neoverse-v2+sha3 neoverse-v1+nosve+sha3 neoverse-n1; do $O $1 mld21-${t%:*}.${c%%+*} arm ${t#*:} "-mcpu=$c $HA" auto; done
done
