#!/bin/bash
# real.sh NAME [CPU..]: calls in Go's own tests, or (with values of cpu, hexadecimal) the calls of drive.c, followed step by step:
# the main calls under each value, and under those in MORE the further calls and, under those in METHODS, the main calls by each other method and layout.
# On AArch64, NOPAC=1 turns pointer authentication off for the program; PAC=1 leaves x30 to the processor at paciasp and autiasp. TAG ends the name of the folder.
cd "$(dirname "$0")"; [ $(uname -m) = aarch64 ] && u=neon c=ca || u=${U:-ifma} c=cx; J=${J:-$(nproc)}; n=$1; shift
if [ $# = 0 ]; then o=out/$n; tr " " "\n" < real.tests | xargs -P $J -I@ sh -c "{ echo == @; timeout 900 ./hw $u.S $u.map real 50 600000 -- ./$u.bin -test.short -test.run ^@\$; } > $o/real.@ 2>&1"
else o=out/$n-$c$TAG; mkdir -p $o; head -6 out/$n/cpu.txt > $o/cpu.txt; sha256sum hw $c.bin ${c}machine.S >> $o/cpu.txt
  export FLAG=$(nm $c.bin | awk '$3 == "follow" {print $1}')
  { for x in $MORE; do printf "$x %s\n" eight points claims; done; for x in $*; do echo $x 0; done; for x in $METHODS; do printf "$x %s\n" 101 202 303 404 505 106 207 308 409 50a; done; } | sed 's/ / 521 /p; s/ 521 / 384 /' |
    xargs -P $J -L1 sh -c "{ echo == \$0 \$1 \$2; timeout 9000 ./hw ${c}machine.S $c.map real 32 ${BUDGET:-100000000} -- ./$c.bin \$0 \$1 \$2 2>&1 | uniq -w 24 | head -c 2000000; } > $o/real.T\$0.\$1.\$2 2>&1"; fi
cat $o/real.[TE]* > $o/real.txt; rm $o/real.[TE]*; python3 sum.py $o > $o/sum.txt; tail -qn1 $o/ask-* $o/replay-* $o/left-* >> $o/sum.txt 2> /dev/null || :
