#!/bin/bash
# taint.sh TOOL [CONFIGURATION...]: follows secrets through the operations of taint.rs, after build.sh.
#   steptaint   x86-64, on a processor with AVX-512 VNNI and VAES: aesni vaes clx icx spr gnr zen4
#   scan        on the processor at hand: native, or configurations that it runs
# ONLY is a regular expression on "configuration set operation", WORKERS the number of cores, LIB another build of whole.so.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd); kit=$here/../../../../tools/ct; tool=$1; shift
arch=$(uname -m)
lib=${LIB:-$here/out/$arch/0/whole.so}
at() { echo $((0x$(nm $lib | awk "/$1/ {print \$1}") - 0x$(nm $lib | awk '/ ct_open$/ {print $1}'))); }
offsets=; [ $arch = x86_64 ] && offsets=,$(at x86_648DETECTED),$(at x86_649MICROARCH)
case $tool in
steptaint) all="aesni vaes clx icx spr gnr zen4" left=--cleared;;
scan) all=native left=;;
esac
# FILE{text} in taint-accept.txt becomes the name of the file and the number of the line.
accept=$(mktemp) || exit; trap 'rm -f "$accept"' EXIT
python3 - $here > $accept << 'END' || exit 2
import re, sys
def place(m):
    (n,) = [i + 1 for i, l in enumerate(open(f"{sys.argv[1]}/../../code/src/{m[1]}")) if m[2] in l]
    return rf"{m[1].split('/')[-1]}:{n}\b"
print(re.sub(r"(\w+/\w+\.rs)\{(.*)\}  #", lambda m: place(m) + "  #", open(sys.argv[1] + "/taint-accept.txt").read()))
END
run() { python3 $kit/$tool/$tool.py "${@:3}" --accept $accept --only "^$1(?=.*${ONLY:-.})" --workers ${WORKERS:-4} | python3 $here/brief.py $2; }
status=0
for c in ${*:-$all}; do
    echo "== $c: keys, seeds and messages are secret"
    run '' cleared $lib:$c$offsets $left || status=1
    [ $tool = scan ] && continue
    echo "== $c: all inputs are secret (as they are above in generate, seed and refuse-seed)"
    run '(?!.*(generate|seed))' '' $lib:$c,all$offsets || status=1
done
[ $status = 0 ] && echo PASS || echo FAIL
exit $status
