#!/bin/bash
# dump.sh: what fastp_extend writes under each layout of fastp_init_with that Layouts has: FIELD-LAYOUT.txt, with the programs that differ from Dump/FIELD.txt (needs what Dump/dump.sh needs)
set -eo pipefail; D=$(dirname $(realpath $0)); cd "$D/../../../../../code/small"; t=$(mktemp -d)
src() { ls c/*.c | grep -v curve.c; ls asm/*_$1.S; }
sed 's/fastp_init(&storage, &w, bits, cpu);/fastp_init_with(\&storage, \&w, bits, cpu, atoi(getenv("M")));/; s/#include <stdio.h>/&\n#include <stdlib.h>/' $D/../../Dump/dump.c > $t/d.c
cc -O1 -std=c99 -D_DEFAULT_SOURCE -DFIXED= -Ic -Iasm -o $t/x $t/d.c $(src x86_64); aarch64-linux-gnu-gcc -static -O1 -std=c99 -D_DEFAULT_SOURCE -DFIXED= -Ic -Iasm -o $t/a $t/d.c $(src aarch64)
rm -f "${D:?}"/*-?.txt
for m in 1 2 3 4 5; do (M=$((256 * m)) $t/x && M=$((256 * m)) qemu-aarch64 $t/a) | python3 -c '
import os, re, sys
seen, lines = set(), lambda k, t: re.findall("(?m)^(?:%s)\\b.*\n" % k, t)
for b in re.split("(?m)^field ", sys.stdin.read())[1:]:
    f = b.split()[0]
    if f in seen or not os.path.exists("%s/../../Layouts/%s-%s.txt" % (sys.argv[1], f, sys.argv[2])): continue
    seen.add(f); old = lines("extra", open("%s/../../Dump/%s.txt" % (sys.argv[1], f)).read())
    open("%s/%s-%s.txt" % (sys.argv[1], f, sys.argv[2]), "w").write("".join(x if x != y else "extra\n" for x, y in zip(lines("extra", b), old, strict=True)) + "".join(lines("more|half", b)))
' $D $m & p="$p $!"; done; for x in $p; do wait $x; done; rm -r "$t"
