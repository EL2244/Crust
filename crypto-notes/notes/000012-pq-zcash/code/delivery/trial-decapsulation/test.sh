# function tests on twelve builds (differ leaves out the kind sealed under J, which only the plain reader accepts); needs clang, g++, lld, the AArch64 cross tools and qemu-user
export LC_ALL=C
cd "$(dirname "$0")"; export A="qemu-aarch64 -cpu max"; P="xargs -P ${J:-2} -I@ bash -c"; bash build.sh c || exit 1; bash build.sh nc || exit 1; L="a s c ga gs gc n n3 nc gn gnc"; for t in $L; do echo $t; done | $P 'bash build.sh @' || exit 1; O=np bash build.sh n -DNOASM || exit 1; L="$L np"
{ F="-std=gnu++17 -O2 -w -fno-strict-aliasing -Wno-narrowing -static -Ibin bounds.cpp"; clang++ $F -DISA=99 -DBOUND -o bin/bd || exit 1; bin/bd; for a in -DISA=99 -march=x86-64-v2 -march=x86-64-v3; do clang++ $F $a bin/cx86.o -o bin/bd || exit 1; bin/bd; done; clang++ $F --target=aarch64-linux-gnu -fuse-ld=lld bin/carm.o -o bin/bd || exit 1; $A bin/bd
 echo "## 23 kinds (J apart) against the plain reader: builds, setting: keys, records, differ"
 for v in "X=1 2 8 32 1" "X=1 16 2 16 1" "LONG=1 2 8 16 1" "NV=3 2 8 4 3" "NV=2 2 4 4 3" "X=1 2 8 2 8" "X=1 2 256 1 1"; do for t in $L; do echo $t $v; done | $P 'set -- @; b=$1; e=$2; shift 2; case $b in *n*) env $e $A bin/$b h $*;; *) env $e bin/$b h $*;; esac' | awk -v v="$v" '{print v":",$6,$7,$10}' | sort | uniq -c; done
 for x in a s ga c gc; do echo $x; done | $P 'echo @: $(bin/@ h 2 8 1000)' | sort; bin/a h 2 8 100 1 v; echo "ARMv8.0: $(qemu-aarch64 -cpu cortex-a53 bin/n h 2 8 2)"
 O=every bash build.sh a -DEVERY=1 || exit 1; echo "re-encrypting under every key: $(bin/every h 2 8 1000)"
 echo "hash calls, NEON, eight keys: $($A bin/n s 2 8 8 | sed 's/.*B; //')"
 echo "## mutants (differ > 0 = caught)"; seq 9 | $P 'O=m@ bash build.sh a -DMUT=@ || exit 255; echo "mutant @: $(bin/m@ h 2 8 60 | cut -d" " -f9-10)"' | sort -k2n
 echo "## 6-bit tags, 1 to 16 pairs: expected miss rate 33.8%"; O=toy bash build.sh a -DTOY=6 || exit 1; bin/toy v 2 8 2 1 0; bin/toy h 2 8 100 1 v | awk '/outside/{s+=$NF} END{print "outputs outside the plain reader:",s}'
 echo "## wipe"; for o in O2 Os; do echo "-$o"; clang++ -std=gnu++17 -w -fno-strict-aliasing -Wno-narrowing -static -I. -Ibin -march=x86-64-v3 -$o wipe.cpp bin/kx86.o bin/cx86.o -o bin/wp || exit 1; bin/wp g > bin/wp.in && bin/wp r bin/wp.in; done; bin/wp v; true; } 2>&1 | sed 's/, rows [0-9a-f]*$//' > test.out; [ "${PIPESTATUS[0]}" = 0 ] || exit 1
