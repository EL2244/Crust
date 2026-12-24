#!/bin/sh
# Compares the files in this folder with the known answers of the two reference trees.
#
#     sh check.sh MQOM_TREE SDITH_TREE
#
# Needs cc, make and the headers of OpenSSL (libssl-dev), which the generator of MQOM uses.
set -eu
mqom=$(realpath "$1") sdith=$(realpath "$2")
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
# same FILE SOURCE: the file is the start of the source.
same() {
    head -c "$(wc -c < "$1")" "$2" | cmp "$1" - || { echo "FAIL  vectors/$1"; exit 1; }
    echo "ok    vectors/$1"
}
for file in mqom-*.rsp; do
    set=${file#mqom-}
    cp -R "$mqom" "$work/tree"
    (cd "$work/tree" && make -s MQOM3_VARIANT="cat1_$(echo "${set%.rsp}" | tr - _)" kat_gen && ./kat_gen) > "$work/log" 2>&1 || { cat "$work/log"; exit 1; }
    same "$file" "$work"/tree/PQCsignKAT_*.rsp
    rm -rf "$work/tree"
done
for file in sdith-*.rsp; do
    set=${file#sdith-}
    same "$file" "$sdith/kat_r3/SDITH_CAT1_$(echo "${set%.rsp}" | tr a-z- A-Z_)"/PQCsignKAT_*.rsp
done
