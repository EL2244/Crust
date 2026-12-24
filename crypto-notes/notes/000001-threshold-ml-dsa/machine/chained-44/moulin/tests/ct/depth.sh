#!/bin/bash
# depth.sh GEN SCEN WORK BUILDS: the depth of stack that each entry reaches in a copy without the final wipe, against the bytes that the wipe covers
H=$(dirname "$(realpath "$0")"); mkdir -p $3/gen; cp -r $1/c $1/rust $3/gen/; S=$(realpath $2)
sed -i 's/^static PROG_APART void burn(uint64_t n) .*/static PROG_APART void burn(uint64_t n) { __asm__ volatile("" : : "r"(n)); }/' $3/gen/c/prog.c
sed -i 's/fn burn<const N: usize>() .*/fn burn<const N: usize>() { black_box(N); }/' $3/gen/rust/src/lib.rs
NOSIDE=1 $H/run.sh $3/gen $S $3/run --only make --builds $4 --methods residue --runs 0 > /dev/null; ulimit -S -s 1000000
for b in ${4//,/ }; do (cd "$3/run/w/$b" || exit; for s in $S/*.sc; do echo "sc $s"; ./run.plain $s residue 0; done) | python3 -c "
import re, struct, sys
src = open('$1/c/prog.c').read(); burn = dict(zip(re.findall(r'wipe\(&work->(\w+), sizeof work->\w+\);\n  burn', src), map(int, re.findall(r'\n  burn\((\d+)\)', src)))); top = {}
for l in sys.stdin:
    if l.startswith('sc '):
        d = open(l[3:].strip(), 'rb').read(); k = 24; names = []
        while k < len(d):
            fl, n = struct.unpack_from('<Q32s', d, k); k += 40; names.append(n.rstrip(bytes(1)).decode())
            for _ in range(8 if fl & 8 else 4): k += 8 + struct.unpack_from('<Q', d, k)[0]
    elif (m := re.match(r'call (\d+): .*stack used (\d+)', l)): e = names[int(m[1])]; top[e] = max(top.get(e, 0), int(m[2]))
print('$b', ', '.join(f'{e} {v} of {burn[e]}' + ('' if v <= burn[e] else ' OVER') for e, v in sorted(top.items())))"; done
