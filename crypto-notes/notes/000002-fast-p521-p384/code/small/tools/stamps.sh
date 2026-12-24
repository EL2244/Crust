# stamps.sh [CC [RUN]] : writes the stamps of the fields and sets that run here into c/curve.c
mkdir -p build; sed 's/^  test_stamp();/&return;/; s/FAIL("curves have changed/printf("\\ncurves have changed/' tests/program_test.c > tests/stamps.c
${1:-cc} -O2 -w -static -std=c99 -D_DEFAULT_SOURCE -DFIXED= -Ic -o build/stamps tests/stamps.c $(ls c/*.c | grep -v curve.c) asm/*.S; rm tests/stamps.c
$2 build/stamps | python3 -c '
import re, sys
t = open("c/curve.c").read().split("\n")
for m in re.finditer(r"(\w+)\[(\d+)\](?:\[(\d)\])? in curve.c is now (0x[0-9a-f]{16})", sys.stdin.read()):
    i = [k for k, l in enumerate(t) if l.startswith("static const uint64_t %s[" % m[1])][0] + 1 + int(m[2])
    a = list(re.finditer(r"0x\w+|\b\d+\b", t[i]))[int(m[3] or 0)]
    t[i] = t[i][:a.start()] + m[4] + t[i][a.end():]
open("c/curve.c", "w").write("\n".join(t))'
