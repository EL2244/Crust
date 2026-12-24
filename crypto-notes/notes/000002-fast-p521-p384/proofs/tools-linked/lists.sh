#!/bin/bash
# lists.sh: the programs and maps that the runs read, for this architecture (needs build.sh, Go, cc, GNU as, ld, nm, objdump and objcopy)
set -eo pipefail; cd "$(dirname "$0")"; note=$(cd -P NistP/../.. && pwd); T=$note/../000015-processor-model/test; cp .lake/build/bin/hw hw; ln -sfn $note/go/testdata testdata
if [ $(uname -m) = aarch64 ]; then
  python3 dumpmap.py NistP/GoSmall/Asm/dump.py $note/go arm64 NistP/GoSmall/Asm/neon.S neon; python3 forms.py mutate neon.S > neon.mut
  python3 lines.py a64 sa NistP/Small/A64/machine.S; python3 forms.py mutate sa.map > sa.mut; python3 filemap.py a64 $note ca
  sve=' [{]\?[zp][0-9]'; { cat $T/a64/hand.txt; python3 $T/a64/lattice.py; grep -v "$sve" $T/a64/used.txt; } > ha.txt; python3 lines.py a64 ha ha.txt
  { cat $T/a64/{sve,any}.txt; grep "$sve" $T/a64/used.txt; } > hs.txt; python3 lines.py a64 hs hs.txt
else
  python3 dumpmap.py NistP/GoSmall/Asm/dump.py $note/go amd64 NistP/GoSmall/Asm/ifma.S ifma; python3 forms.py mutate ifma.S > ifma.mut
  python3 dumpmap.py NistP/GoSmall/Asm/dump.py $note/go amd64 NistP/GoSmall/Asm/avx2.S avx2; python3 forms.py mutate avx2.S > avx2.mut
  python3 lines.py x86 sx NistP/Small/X86/machine.S; python3 forms.py mutate sx.map > sx.mut; python3 filemap.py x86 $note cx
  { python3 $T/x86/scalar_forms.py; python3 $T/x86/vector_forms.py; cat $T/x86/used.txt; } > lx.txt; python3 lines.py x86 lx lx.txt
fi
for m in s[ax].map; do awk -F'\t' '$1 == "d" || !seen[$6]++' $m > ${m%.map}1.map; done      # the first line of each form, for kernel.sh
