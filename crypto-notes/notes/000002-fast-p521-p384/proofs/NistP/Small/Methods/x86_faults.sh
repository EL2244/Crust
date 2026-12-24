#!/bin/bash
# x86_faults.sh: injected faults in DIGITS, SCAN and CHORD on x86-64; under a method, each but the controls has to be refused (in the Lake directory)
[ -d $(dirname $0)/../../../.lake/packages ] || { echo "no .lake/packages: not a Lake directory with its packages" >&2; exit 1; }
export PATH=$PWD/.lake/build/bin:$PATH d=$PWD/NistP/Small
one() { t=$(mktemp) || exit 1; awk -v l="Lu_$4:" -v f="$5" -v g="${6/_/ }" '$0 == l {on = 1} on && !done && sub(f, g) {done = 1} {print}' $d/X86/machine.S > $t
  [ $4 = control ] || ! cmp -s $t $d/X86/machine.S || { echo "$* changes nothing"; return 1; }
  PACES=$3 METHOD=$d/Methods/$1-$2.txt timeout 1800 smallt $t $1 $d/Dump/$1.txt $d/X86/$1.fn 1 17 > /dev/null 2>&1; r=$?; rm "$t"
  echo "$*: status $r"; [ $r = $([ $4 = control ] && echo 0 || echo 1) ]; }
export -f one; xargs -P ${J:-4} -L 1 bash -c 'one "$@"' - <<'E'
mulx384 2 1 control none none
avx2521 3 1 control none none
ifma384 9 1 control none none
ifma521 6 2 control none none
ifma128384 9 1 control none none
mulx384 2 1 digits_tooth vmovq.%xmm1 vmovq_%xmm2
mulx384 2 1 digits leaq.2000 leaq_2002
mulx384 2 1 digits_tooth andl.[$]15 andl_$14
mulx384 2 1 scan384x_half vpsrlw.[$]1 vpsrlw_$2
avx2521 3 1 avx2521scan_pass vpsrlw.[$]1 vpsrlw_$0
ifma384 9 1 digits_tooth vmovq.%xmm1 vmovq_%xmm2
ifma384 9 1 ifma384scan4_block vpsllq.[$]63 vpsllq_$62
ifma384 9 1 ifma384chord4_dx_both vpaddq vpsubq
ifma521 6 2 ifma521scan8_block vpsrlq.[$]1 vpsrlq_$2
ifma521 6 2 ifma521twice8_loop vpaddq vpsubq
ifma128384 9 1 ifma128384scan_block vpsllq.[$]63 vpsllq_$62
ifma128384 9 1 ifma128384chord_dx_both vpaddq vpsubq
ifma128521 6 1 ifma128521scan_block vpsrlq.[$]1 vpsrlq_$2
E
