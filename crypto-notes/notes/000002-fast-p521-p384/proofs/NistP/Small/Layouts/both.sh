#!/bin/bash
# both.sh: fails unless, for each field, the dump under a method and a layout is that of the layout with the program and tables of Methods/FIELD-METHOD.txt (needs what Dump/dump.sh needs)
set -eo pipefail; D=$(dirname $(realpath $0)); cd "$D/../../../../code/small"; t=$(mktemp -d)
src() { ls c/*.c | grep -v curve.c; ls asm/*_$1.S; }
sed 's/fastp_init(&storage, &w, bits, cpu);/fastp_init_with(\&storage, \&w, bits, cpu, atoi(getenv("M")));/; s/#include <stdio.h>/&\n#include <stdlib.h>/
  s/^    printf("top /    printf("method %x", (int)c->method \& 255), list(c->store + c->windows_at - 27, 27);\n&/' $D/../Dump/dump.c > $t/d.c
cc -O1 -std=c99 -D_DEFAULT_SOURCE -DFIXED= -Ic -Iasm -o $t/x $t/d.c $(src x86_64); aarch64-linux-gnu-gcc -static -O1 -std=c99 -D_DEFAULT_SOURCE -DFIXED= -Ic -Iasm -o $t/a $t/d.c $(src aarch64)
for l in 1 2 3 4 5; do seq $((256 * l)) $((256 * l + 10)); done | xargs -P ${J:-8} -I@ sh -c "(M=@ $t/x && M=@ qemu-aarch64 $t/a) > $t/@"
python3 - $D $t <<'E'
import re, sys
def rest(t):      # all but the program of ECDH and its tables
    t = re.sub("(?m)(^table .*\n)+", lambda m: "".join(sorted(m[0].splitlines(True))), re.sub("(?m)^(method|image|residue|public).*\n", "", t)).split("comb\n")
    return [t[0].replace(re.findall("program.*\n", t[0])[1], "", 1)] + t[1:3] + t[4:]
blocks = lambda k: {b.split()[0]: b for b in reversed(open(f"{sys.argv[2]}/{k}").read().split("field ")[1:])}
for l in range(1, 6):
    plain = blocks(256 * l)
    for m in range(1, 11):
        for f, b in blocks(256 * l + m).items():
            w = b.split("comb\n")[3].splitlines(True)
            if rest(b) != rest(plain[f]) or open(f"{sys.argv[1]}/../Methods/{f}-{m}.txt").read() != re.search("method.*\n", b)[0] + re.findall("program.*\n", b)[1] + "comb\n" + "".join(w[:2] + sorted(w[2:], key=lambda c: int(c.split()[1], 16))):
                sys.exit(f"{f}: method {m} and layout {l} do not add up")
E
rm -r "$t"
