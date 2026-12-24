#!/bin/sh
# usage: lean.sh WORK   Writes lean.out. Needs lean and leanc, 16 GB of memory, gcc and about four core-hours.
cd "$(dirname "$0")"
cargo build -q --release || exit 1
B=${CARGO_TARGET_DIR:-target}/release/prime-rows; mkdir -p $1/tables
$B files $1/files > /dev/null
PROVE=1 SHAPES=1 MATRICES=$1/files TABLES=$1/tables $B chain > /dev/null
sh ../../../../lean/systems/prime-lean-checks/tools/check-files.sh $1/lean $1/files > lean.out
(ulimit -s 1000000; $1/lean/check $1/files tables $1/tables) >> lean.out
m=$(printf '%064x' 2); gcc -O2 -w -o $1/signer ../../../signing/recursive-hash-signer/signer.c
(echo $m; $1/signer vector $(printf '%064x' 1) $m) > $1/signature
$1/lean/check $1/files signature $1/signature >> lean.out
