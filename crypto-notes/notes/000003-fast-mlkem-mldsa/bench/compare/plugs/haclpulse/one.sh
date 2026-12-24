#!/bin/bash
# one.sh SRC NAME ARCH COMPILER "FLAGS": SRC is a checkout in which make extract has run
set -e; S=$1 NAME=$2 A=$3 C=$4 FL=$5; want $NAME $A || exit 0; H=$(dirname $(realpath $0)); export CC=$CMP/cc/$C-$A; D=$(mktemp -d)
F="-O3 -fPIC -ffunction-sections $FL -I$S/dist -I$S/c"
$CC -std=c11 $F -fvisibility=hidden -c -o $D/hacl.o $S/dist/Hacl.c
$CC $F -c -o $D/plug.o $H/plug.c
plug-link $NAME $A $D/*.o; rm -rf "${D:?}"
