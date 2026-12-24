#!/bin/bash
# dump.sh: dumps the programs, constants and tables of ../code/small to FIELD.txt, .img and .pub (needs AVX-512 IFMA, a cross compiler for AArch64 and qemu)
set -e; D=$(dirname $(realpath $0)); cd "$D/../../../../code/small"
src() { ls c/*.c | grep -v curve.c; ls asm/*_$1.S 2> /dev/null || true; }
cc -O1 -std=c99 -D_DEFAULT_SOURCE -DFIXED= -Ic -Iasm -o /tmp/dump.$$ $D/dump.c $(src x86_64); /tmp/dump.$$ > /tmp/dump.$$.txt
aarch64-linux-gnu-gcc -static -O1 -std=c99 -D_DEFAULT_SOURCE -DFIXED= -Ic -Iasm -o /tmp/dump.$$ $D/dump.c $(src aarch64); qemu-aarch64 /tmp/dump.$$ >> /tmp/dump.$$.txt
# calls of table that follow one another write different entries: listed by element, whatever their order in the code
python3 -c 'import re, sys; f = sys.argv[1]; t = open(f).read(); call = r"table .*\n(?:residue.*\n)*"
open(f, "w").write(re.sub("(?m)(^%s)+" % call, lambda m: "".join(sorted(re.findall(call, m[0]), key=lambda c: int(c.split()[1], 16))), t))' /tmp/dump.$$.txt
rm -f "${D:?}"/*.txt "${D:?}"/*.img "${D:?}"/*.pub; awk -v d=$D '/^field/ {f = seen[$2]++ ? "/dev/null" : d "/" $2 ".txt"; g = seen[$2] > 1 ? "/dev/null" : d "/" $2 ".img"; p = seen[$2] > 1 ? "/dev/null" : d "/" $2 ".pub"; next} /^comb/ {c++} /^public/ {$1 = "image"; c = 0; print > p; next} /^residue/ && c == 1 {print > p; next} /^(image|residue)/ {print > g; next} {print > f}' /tmp/dump.$$.txt; rm /tmp/dump.$$*; wc -c $D/*.txt
python3 $D/gen.py
