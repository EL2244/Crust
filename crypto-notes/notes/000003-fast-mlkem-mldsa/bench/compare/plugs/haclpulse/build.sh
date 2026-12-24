#!/bin/bash
# build.sh SRC: a checkout of hacl-pulse in which make extract has written dist/ (it needs the F* that .fstar-nightly names)
set -e; H=$(dirname $(realpath $0)); S=$1
HX="-fno-stack-protector -fcf-protection=none -fno-stack-clash-protection -U_FORTIFY_SOURCE"; HA="-fno-stack-protector -mbranch-protection=none -fno-stack-clash-protection -U_FORTIFY_SOURCE"
$H/one.sh $S haclpulse x86 clang22 ""
$H/one.sh $S haclpulse arm clang22 ""
for c in graniterapids emeraldrapids sapphirerapids icelake-server cascadelake znver5 znver4 znver3; do $H/one.sh $S haclpulse-tuned.$c x86 clang22 "-march=$c $HX"; done
for c in neoverse-v2 neoverse-v1+nosve neoverse-n1; do $H/one.sh $S haclpulse-tuned.${c%+*} arm clang22 "-mcpu=$c $HA"; done
