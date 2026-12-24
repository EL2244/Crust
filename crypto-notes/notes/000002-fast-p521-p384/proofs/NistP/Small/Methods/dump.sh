#!/bin/bash
# dump.sh: for each method of fastp_init_with and each field, what differs from Dump/FIELD.txt: FIELD-METHOD.txt; fails if anything else differs (needs what Dump/dump.sh needs)
set -eo pipefail; D=$(dirname $(realpath $0)); cd "$D/../../../../code/small"; t=$(mktemp -d)
src() { ls c/*.c | grep -v curve.c; ls asm/*_$1.S; }
sed 's/fastp_init(&storage, &w, bits, cpu);/fastp_init_with(\&storage, \&w, bits, cpu, atoi(getenv("M")));/; s/#include <stdio.h>/&\n#include <stdlib.h>/
  s/^    printf("top /    printf("method %x", (int)c->method), list(c->store + c->windows_at - 27, 27);\n&/' $D/../Dump/dump.c > $t/d.c
cc -O1 -std=c99 -D_DEFAULT_SOURCE -DFIXED= -Ic -Iasm -o $t/x $t/d.c $(src x86_64); aarch64-linux-gnu-gcc -static -O1 -std=c99 -D_DEFAULT_SOURCE -DFIXED= -Ic -Iasm -o $t/a $t/d.c $(src aarch64)
rm -f "${D:?}"/[a-gi-z]*[0-9]-[0-9]*.txt
for m in $(seq 10); do (M=$m $t/x; M=$m qemu-aarch64 $t/a) | python3 -c '
import re, sys
def rest(t):      # all but the program of ECDH and its tables
    t = re.sub("(?m)(^table .*\n)+", lambda m: "".join(sorted(m[0].splitlines(True))), re.sub("(?m)^(method|image|residue|public).*\n", "", t)).split("comb\n")
    return [t[0].replace(re.findall("program.*\n", t[0])[1], "", 1)] + t[1:3] + t[4:]
seen = set()
for b in sys.stdin.read().split("field ")[1:]:
    f = b.split()[0]
    if f in seen: continue
    if rest(b.split("\n", 1)[1]) != rest(open("%s/../Dump/%s.txt" % (sys.argv[1], f)).read()): sys.exit("%s: method %s changes more" % (f, sys.argv[2]))
    seen.add(f); w = b.split("comb\n")[3].splitlines(True)
    open("%s/%s-%s.txt" % (sys.argv[1], f, sys.argv[2]), "w").write(re.search("method.*\n", b)[0] + re.findall("program.*\n", b)[1] + "comb\n" + "".join(w[:2] + sorted(w[2:], key=lambda c: int(c.split()[1], 16))))
' $D $m; done; rm -r "$t"
