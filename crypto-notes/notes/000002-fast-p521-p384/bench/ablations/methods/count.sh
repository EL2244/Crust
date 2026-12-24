#!/bin/sh
# count.sh FILE.c.. > ../results/methods-operations.csv: vector operations in the functions NAME_plain as clang compiles them, without loads, stores and copies,
# and the registers that it spills. For straight-line functions only: the body of a loop counts once
set -eu
cd "$(dirname "$0")"; echo program,form,operations,multiply-adds,spills
for f; do
    clang -O2 -std=gnu11 $(sed -n 's|^// flags:||p' $f) -S -o - $f | awk -v f=${f%.c} '
        /^[a-z0-9_]*_plain:/ { name = $1; sub("_plain:", "", name); n = m = s = 0 }
        name && $1 ~ /^v/ && ($1 !~ /^v(mov|p?broadcast|zero)/ || /\{%k/) { n++; m += $1 ~ /^v(fn?m|pmadd52)/ }
        name && /Spill$/ { s++ }
        name && $1 ~ /^ret/ { if (n) print f "," name "," n "," m "," s; name = "" }'
done
