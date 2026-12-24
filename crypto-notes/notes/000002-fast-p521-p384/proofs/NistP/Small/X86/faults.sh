#!/bin/bash
# faults.sh: injected faults in the units without IFMA; each but the controls has to be refused by a judge, a run or the arithmetic checker (in the Lake directory)
[ -d $(dirname $0)/../../../.lake/packages ] || { echo "no .lake/packages: not a Lake directory with its packages" >&2; exit 1; }
export PATH=$PWD/.lake/build/bin:$PATH d=$PWD/NistP/Small
one() { f=$1; t=$(mktemp -d) || exit 1; mkdir $t/X86; ln -s $d/Check $t/Check; cp $d/X86/{mulx,avx2}.py $d/X86/*.fn $t/X86; cd "$t/X86" || exit 1
  awk -v l="Lu_$2:" -v f="$3" -v g="${4/_/ }" '$0 == l {on = 1} on && !done && sub(f, g) {done = 1} {print}' $d/X86/machine.S > m.S
  [ $2 = control ] || ! cmp -s m.S $d/X86/machine.S || { echo "$* changes nothing"; return 1; }
  inv52x m.S $t/none 2>&1 | grep -q 'no such file' || { echo "$* is not read"; return 1; }      # it reads the text before it misses the dump
  a=$( (timeout 600 smallx m.S $f $d/Dump/$f.txt $f.fn 2 0 1 5 10 12 301; [ $? != 124 ] || touch late; timeout 900 smallt m.S $f $d/Dump/$f.txt $f.fn 1 10 11; case $? in 0) ;; 124) touch late;; *) echo refused;; esac) 2>&1 | grep -v ': 0 refused' | grep -c 'fails\|refused\|: step ')
  [ ! -e late ] || { echo "$* timed out"; return 1; }
  for g in avx2384 avx2521; do [ -e $g.fn.factors ] || rm $g.fn; done; python3 mulx.py; python3 avx2.py; s=$(ls ${f^}/*.stages $f*.stages 2> /dev/null)
  b=$(($(cat $s | grep -c '^stage') - $(for x in $s; do python3 $d/../../tools-machine/stage.py check $x -o $t/out 2>&1; done | grep -c ': PROVED')))
  cmp -s <(sed -n '/ negate /,/^end/p' mulx384.fn) <(sed -n '/ negate /,/^end/p' $d/X86/mulx384.fn) || b=$((b + 1))      # proved by hand for this text
  echo "$*: $([ $((a + b)) -gt 0 ] && echo refused || echo accepted) ($a, $b)"; l=$(ls late 2> /dev/null | wc -l); rm -r "$t"; [ $2 = control ] && return $((a + b + l > 0)); ! cmp -s <(echo $((a + b))) <(echo 0); }
export -f one; xargs -P ${J:-4} -L 1 bash -c 'one "$@"' - <<'E'
avx2384 control none none
avx2521 control none none
mulx384 control none none
mulx521 control none none
avx2384 avx2384set 3[(]%rsi 4(%rsi
avx2384 avx2384get vpsrlq.[$]24 vpsrlq_$23
avx2384 avx2384mul_both vpsubd vpaddd
avx2384 avx2384mul_both vpsllq.[$]48 vpsllq_$47
avx2384 avx2384mul_both vpsrlq.[$]16 vpsrlq_$15
avx2384 avx2384add_four vpslld.[$]8 vpslld_$7
avx2384 avx2384sub_four vpsrad.[$]24 vpsrld_$24
avx2384 avx2384scan_group vpsrad.[$]31 vpsrad_$30
avx2384 avx2384twice_limb1 vpsubd vpaddd
avx2384 avx2384step vpxor.%xmm0,.%xmm0 vpaddq_%xmm1,%xmm1
avx2384 avx2384step_limb1 vpsubd vpaddd
avx2384 avx2384step_limb4 38392[(]%r11 38400(%r11
avx2521 avx2521mul_carries vpsrlq.[$]29 vpsrlq_$28
avx2521 avx2521mul_vector vpsubd vpaddd
avx2521 avx2521sqr vpsubq vpaddq
avx2521 avx2521twice_limb0 vpshufd.[$]0xb1 vpshufd_$0xe4
avx2521 avx2521step_limb1 43368[(] 43360(
avx2521 avx2521scan_pass vpsllw.[$]2 vpsllw_$3
avx2521 avx2521step_limb3 vpaddd vpsubd
avx2521 avx2521sub_four vpsrad.[$]29 vpsrld_$29
avx2521 avx2521get vpsrlq.[$]24 vpsrlq_$23
mulx384 square384x adcq addq
mulx384 product384x adoxq.%rax,.%r12 adcxq_%rax,%r12
mulx384 folds384x sbbq subq
mulx384 plus384x adcq addq
mulx384 minus384x_borrowed sbbq subq
mulx384 scan384x_element btl.[$]0 clc_#
mulx384 twice384x_loop minus384x plus384x
mulx384 step384x_loop leaq.288 leaq_240
mulx384 scan384x_half vpsllw.[$]2 vpsllw_$3
mulx384 scan384x_group vpunpckhdq vpunpckldq
mulx384 scan384x_element vpalignr.[$]8 vpalignr_$0
mulx384 load_sixteen vpand vpor
mulx384 digits_tooth andnq.%r8,.%rax,.%rax xorq_%r8,%rax
mulx521 finish521x_last vpsubq vpaddq
mulx521 product521x vpsllq.[$]3 vpsllq_$4
mulx521 square521x adcq addq
mulx521 carry521xsi vpaddq.%ymm14 vpaddq_%ymm15
mulx521 twice521x_loop vpsubq vpaddq
mulx521 step521x_loop leaq.96[(] leaq_192(
mulx521 step521x_loop vpsubq vpaddq
mulx521 scan521x_element shrq.[$]6 shrq_$5
E
