#!/bin/sh
# seeded_dump.sh PACKAGE_DIR: changes the package's assembly in ways that dump.py must not miss.  Exits 1 if one is missed, or if the unchanged package is not accepted.
here=$(cd "$(dirname "$0")" && pwd); t=$(mktemp -d); export TMPDIR=$t; bad=0; s=$(basename $(grep -l "^TEXT ·move384" "$1"/ifma*.s)); c=$(basename $(grep -l "^TEXT ·cpuModel" "$1"/*.s)); i=$(basename $(grep -l "^TEXT ·implementer" "$1"/*.s)); w=$(basename $(grep -l "^TEXT ·scanThree" "$1"/*.s))
try() { rm -rf $t/p; cp -r "$1" $t/p; (cd $t/p; eval "$5"); python3 $here/dump.py $t/p $2 $t/x.S ${3%.S} > /dev/null 2>&1 && cmp -s $t/x.S $here/$3 && r=accepted || r=seen; echo "$r: $4"; [ $r = ${6:-seen} ] || bad=1; }
try "$1" amd64 ifma.S "no change" true accepted
try "$1" amd64 ifma.S "eight zero bytes" 'sed -i "/^TEXT ·move384/a\\	ADDB AX, (AX)\n	ADDB AX, (AX)\n	ADDB AX, (AX)\n	ADDB AX, (AX)" $s'
try "$1" arm64 neon.S "two zero words" 'sed -i "/^group:/a\\	WORD \$0\n	WORD \$0" $w'
try "$1" amd64 ifma.S "a unit with an underscore" 'printf "\n  TEXT ·leak_it(SB), NOSPLIT, \$0-0\n	RET\n" >> $s; printf "\nfunc leak_it()\nfunc init() { leak_it() }\n" >> ifma_amd64.go'
try "$1" amd64 ifma.S "a unit that tests do not link" 'printf "\nTEXT ·idle(SB), NOSPLIT, \$0-0\n	RET\n" >> $s; printf "\nfunc idle()\n" >> ifma_amd64.go'
try "$1" amd64 ifma.S "no RET at the end" 'sed -i "\$d" $s'
try "$1" amd64 ifma.S "another constant" 'sed -i "0,/^DATA constant.*[0-9]$/s/\(^DATA constant.*\).$/\15/" $s'
try "$1" amd64 ifma.S "two parameters exchanged" 'sed -i "s/^func move384(w \*space, d, b, /func move384(w *space, b, d, /" ifma_amd64.go'
try "$1" amd64 ifma.S "an instruction that init does not ask for" 'sed -i "/^TEXT ·move384/a\\	VPERMB Z1, Z2, Z3" $s'
try "$1" amd64 avx2.S "AVX-512 among the units for AVX2" 'sed -i "/^TEXT ·movePairs384/a\\	VPADDQ Y17, Y18, Y19" avx2_amd64.s'
try "$1" amd64 ifma.S "another leaf of cpuid" 'sed -i "/^TEXT ·cpuModel/,/RET/s/0x00000001/0x00000002/" $c'
try "$1" arm64 neon.S "another register for implementer" 'sed -i "s/MIDR_EL1/MPIDR_EL1/" $i'
try "$1" arm64 neon.S "SVE2 for the other value of the word" 'sed -i "0,/CBNZ R4/s//CBZ R4/" trios_arm64.s'
try "$1" amd64 ifma.S "fewer stores in drain" 'sed -i "0,/MOVQ CX, 8(SP)/{//d}" $c'
try "$1" amd64 ifma.S "fewer stores behind the products" 'sed -i "0,/VMOVDQU64 *Y16, (R8)/{//d}" $s'
try "$1" amd64 ifma.S "no pace behind the products" 'sed -i "0,/TESTQ *R12, R12/s//MOVL \$0, R12\n	TESTQ R12, R12/" $s'
try "$1" amd64 ifma.S "another frame for drain" 'sed -i "/^TEXT ·drain/s/640-8/704-8/" $c'
try "$1" amd64 ifma.S "no last store in drain" 'sed -i "/MOVQ CX, (AX)/d" $c'
try "$1" amd64 slow.S "no change of drainSlowly" true accepted
try "$1" amd64 slow.S "fewer turns of drainSlowly" 'sed -i "s/0x00000040, CX/0x00000020, CX/" $c'
try "$1" amd64 ifma.S "another register for the vendor" 'sed -i "s/MOVL BX, vendor/MOVL CX, vendor/" $c'
try "$1" amd64 ifma.S "no store before the flags are read" 'sed -i "0,/MOVL *.0x00001fbf, (SP)/{//d}" $s'
try "$1" amd64 avx2.S "another value before the flags are read" 'sed -i "0,/MOVL *.0x00001fbf, (SP)/s/0x00001fbf, (SP)/0x00001f80, (SP)/" avx2_amd64.s'
try "$1" amd64 ifma.S "narrower stores behind the products" 'sed -i "s/VMOVDQU64 *Y16, (R8)/VMOVDQU64 X16, (R8)/" $s'
rm -rf $t; exit $bad
