#!/bin/bash
# invert52_faults.sh: injected faults in invert52; inv52x has to pass the control and refuse each of the others (in the Lake directory, after lake build inv52x)
one() { label=$1 from=$2 to=$3; d=NistP/Small; t=$(mktemp) || exit 1
  awk -v l="Lu_$label:" -v f="$from" -v g="${to//_/ }" '$0 == l {on = 1} on && !done && sub(f, g) {done = 1} {print} END {exit !done}' $d/X86/machine.S > $t || { [ $from = none ] || echo "no $from"; }
  .lake/build/bin/inv52x $t $d/Dump/ifma384.txt 2> /dev/null && .lake/build/bin/inv52x $t $d/Dump/ifma521.txt 2> /dev/null && r=accepted || r=refused
  .lake/build/bin/inv52x $t $t.none 2>&1 | grep -q 'no such file' || r=unread      # it reads the text before it misses the dump
  rm "$t"; echo "$label $from -> $to: $r"; [ $r = $([ $from = none ] && echo accepted || echo refused) ]; }
export -f one; xargs -d '\n' -P ${J:-4} -L 1 bash -c 'set -f; one $1' - <<'E'
invert52 none none
invert52 leal.4[(] leal_0(
invert52 movl.[$]128 movl_$127
split52 vpsllq.[$]1, vpsllq_$2,
invert52 addl.%ecx,.%ecx nop
invert52_pass cmovnc cmovc
invert52_pass vpsraq.[$]33 vpsraq_$32
invert52_pass vpsraq.[$]52 vpsrlq_$52
invert52_pass vpsraq.[$]26 vpsraq_$25
invert52_pass vpmadd52huq vpmadd52luq
invert52_pass rorxq.[$]34 rorxq_$33
invert52_pass negl notl
invert52_pass cmovl cmovg
invert52_pass vpmovq2m.%ymm[0-9]*,.%k2 kmovw_%k1,_%k2
invert52_pass [{]%k6[}] {%k1}
invert52 shrl.[$]4, movl_$1,
join52 shlq.[$]62 shlq_$63
join52 subl.[$]32 subl_$31
join52 adoxq adcxq
join52 shrdq.[$]6 shrdq_$5
invert128_pass vpsraq.[$]52 vpsrlq_$52
invert128_pass cmovnc cmovc
invert128 vpsrlq.[$]3, vpsrlq_$4,
invert128_done subl.[$]32 subl_$31
pair8 movl.[$]80, movl_$160,
pair8 vinserti64x4.[$]1 vinserti64x4_$0
pair8 imulq.[$]-96 imulq_$-192
pair8_pass valignq.[$]4 valignq_$3
pair8_pass vpextrq.[$]1 vpextrq_$0
pair8_pass vpmadd52huq vpmadd52luq
pair8_pass vextracti64x4.[$]1 vextracti64x4_$0
pair4 movl.[$]8, movl_$4,
pair4 vshufi64x2.[$]3 vshufi64x2_$0
pair4_pass vpmadd52huq vpmadd52luq
pair4_pass vpsraq.[$]52 vpsrlq_$52
pair384 vporq vpandq
pair384_pass vpmadd52huq vpmadd52luq
pair384_pass shrq.[$]6 shrq_$5
pair384_pass vpsraq.[$]63 vpsraq_$62
pair8 decl.%ecx nop
invertpair testl.[$]128 testl_$64
invertpair cmpl.[$]7 cmpl_$9
invertpair leaq.240 leaq_232
ifma384divide shrq.[$]58 shrq_$59
ifma384divide adoxq adcxq
ifma384divide addq.[$]80 addq_$72
ifma521divide andl.[$]511 andl_$1023
ifma521divide shldq.[$]28 shldq_$24
ifma521divide movl.[$]28 movl_$27
E
