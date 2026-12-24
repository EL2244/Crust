#!/bin/bash
# build.sh SRC
set -e; H=$(dirname $(realpath $0)); S=$1
HX="-fno-stack-protector -fcf-protection=none -fno-stack-clash-protection -U_FORTIFY_SOURCE"; HA="-fno-stack-protector -mbranch-protection=none -fno-stack-clash-protection -U_FORTIFY_SOURCE"
$H/one.sh $S liboqs x86 clang22 ON - no
$H/one.sh $S liboqs arm gcc15 ON - no
XF="$HX" $H/one.sh $S liboqs-tuned.graniterapids x86 clang22 ON graniterapids no lto
XF="$HX" $H/one.sh $S liboqs-tuned.emeraldrapids x86 clang22 ON emeraldrapids no lto
XF="$HX" $H/one.sh $S liboqs-tuned.sapphirerapids x86 clang22 ON sapphirerapids no lto
XF="$HX" $H/one.sh $S liboqs-tuned.icelake-server x86 clang22 ON icelake-server no lto
XF="$HX" $H/one.sh $S liboqs-tuned.cascadelake x86 clang22 ON cascadelake no lto
XF="$HX" $H/one.sh $S liboqs-tuned.znver5 x86 clang22 ON znver5 no lto
XF="$HX" $H/one.sh $S liboqs-tuned.znver4 x86 clang22 ON znver4 no
XF="$HX" $H/one.sh $S liboqs-tuned.znver3 x86 clang22 ON znver3 no
XF="$HX" $H/one.sh $S liboqs-tuned.znver2 x86 clang22 ON znver2 no
XF="$HX" $H/one.sh $S liboqs-tuned.znver1 x86 gcc14 OFF znver1 no lto
XF="$HA" $H/one.sh $S liboqs-tuned.neoverse-v1 arm clang22 OFF neoverse-v1 no lto
XF="$HA" $H/one.sh $S liboqs-tuned.neoverse-n1 arm gcc14 OFF neoverse-n1 no lto
want liboqs-tuned.neoverse-v2 arm || exit 0
T=$(mktemp -d)   # Neoverse V2: the faster compiler differs between the two families
PART=$T/k.o XF="$HA -DONLY_KEM" $H/one.sh $S k arm gcc15 OFF neoverse-v2 no lto
PART=$T/d.o XF="$HA -DONLY_DSA" $H/one.sh $S d arm clang22 OFF neoverse-v2 no lto
plug-link liboqs-tuned.neoverse-v2 arm $T/k.o $T/d.o
