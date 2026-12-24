#!/bin/bash
# builds bin/link_test. Needs gcc, clang, AVX-512 with GFNI, VNNI and VPCLMULQDQ.
cd "$(dirname "$0")" || exit 1; S=../../../shared; C=../common; O=${O:-bin/o}; . $C/objects.sh; mkdir -p bin
clang -O3 -march=native -mprefer-vector-width=512 -ffp-contract=fast -w -c build.c -o "$O/link_build.obj" || exit 1
$P -DHOOKS -mprefer-vector-width=512 -I. -include unistd.h link_test.cc "$O"/*.o -Wl,"$O/link_build.obj" -lm -lpthread -o bin/link_test || exit 1
