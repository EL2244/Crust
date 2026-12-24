#!/bin/bash
# taint.sh LINKS valgrind|steptaint [REGEX]: follows secrets through the builds in LINKS that the tool executes.
# The scanner runs in five public shapes, and its planted leaks have to be reported.  The last line is PASS or FAIL.
here=$(cd "$(dirname "$0")" && pwd); tools=$here/../../../../tools/ct; cd "$1" || exit 2; tool=$2; bad=
case $tool in
valgrind) run=valgrind/taint.py; all=$(ls 0/*.so | grep -v -E 'avx512|sha3') ;;
steptaint) run=steptaint/steptaint.py; all=$(ls 0/*.so | grep -E 'avx|uniform'); path=--one-path ;;
*) exit 2 ;;
esac
cat $here/accept.txt $here/rust/accept.txt > accept.txt
go() {
    python3 $tools/$run --inputs $here/classes.py --accept accept.txt --workers ${JOBS:-8} "$@" > report.txt; local code=$?
    grep -v -E '^not used|^ +accepted (MXCSR|stored)|^ +and [0-9]+ more' report.txt
    return $code
}
all=$(grep -v /heap- <<< "$all" | grep -E "${3:-.}") || { echo FAIL no such build; exit 1; }
scanners=$(grep -E 'scanner-(gcc|clang)' <<< "$all")
shapes=$(for x in $scanners; do echo $x:{16-8-1-1-0,2-8-1-1-1,2-8-8-2-0,2-256-1-1-0}; done)
# Without masked loads, all secrets have to take one path, also where a report is accepted.
rest=$(grep -v -E 'scanner|avx512' <<< "$all"); [ -z "$rest" ] || go $path $rest || bad=1
[ -z "$scanners" ] || go $path $scanners $shapes || bad=1
wide=$(grep avx512 <<< "$all"); [ -z "$wide" ] || go $wide || bad=1
planted=$(grep leak <<< "$all")
[ -z "$scanners" ] || [ $(wc -w <<< "$planted") -ge 6 ] || bad=1
for x in $planted; do
    go $x | grep -E -m1 '^ +(branch|value|address)' | sed "s|^ *|planted in $(basename $x .so): |" | cut -c1-160 | grep . || bad=1
done
[ $bad ] && echo FAIL && exit 1; echo PASS
