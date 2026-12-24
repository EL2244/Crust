#!/bin/bash
# dsa.sh CASES WORK: runs dsa.py for each program on printed C (gcc -O2, and under sanitizers), printed Rust with checks and the binary for the processor
# at hand, compares the procedures in the coordinator's prints with those tested, and plants the faults of dsa-plants.txt. WORK is a new folder. JOBS: processes.
T=$(dirname "$(realpath "$0")"); C=$(realpath "$1"); mkdir "$2" && cd "$2" || exit 2
export T C M=$(dirname $T) A=$([ $(uname -m) = aarch64 ] && echo a64 || echo x64) ASAN_OPTIONS=detect_leaks=0 OPENBLAS_NUM_THREADS=1 RUSTUP_TOOLCHAIN=$(cd "$T" && rustc --print sysroot)
ulimit -S -s 1000000
# binary IMG GEN OUT: the driver for printed C with the entries of the binary in the place of the printed ones
binary() { bash $2/../binary/mklib.sh $1 $2 $3.d && gcc -O2 -w -I $3.d/c $T/drv/procs.c $3.d/image.o -o $3; }
run() { local g=$M/$1/moulin/gen; [ $2 = binary ] && binary $M/$1/moulin/binary/gen/$A $g $1/binary || bash $T/build.sh $g $1 $2
  echo "$1 $(python3 -B $T/dsa.py $C $1/$2 2>&1 | tail -n 1)"; }
plant() { local p=$1 n e o; IFS=$'\t' read -r n e <<< "$2"; o=plant/$p-$n; mkdir -p $o; cp -r $M/$p/moulin/gen $M/$p/moulin/binary $M/$p/moulin/tests/lib.c $o; mkdir $o/tests; mv "$o/lib.c" "$o/tests"
  local f=$o/gen/c/prog.c; [ $n != binary ] || f=$o/binary/gen/$A/image.s; cp $f $o/before; sed -i -E "$e" $f
  [ $(diff $o/before $f | grep -c '^>') = 1 ] || { echo "plant $n in $p: not applied"; return; }
  if [ $n = binary ]; then binary $o/binary/gen/$A $o/gen $o/drv; else gcc -O2 -w -I $o/gen/c $T/drv/procs.c -o $o/drv; fi || { echo "plant $n in $p: not built"; return; }
  e=$(FIRST=1 python3 -B $T/dsa.py $C $o/drv 2>&1 | sed -nE '/ no case of /d; s/.*; [1-9][0-9]* fail (.+)/seen, \1/p'); echo "plant $n in $p: ${e:-not seen}"; rm -rf "$o"; }
export -f binary run plant
P="quorum-65 quorum-87 chained-65 chained-44"; mkdir $P
for p in $P; do for v in gcc-O2 gcc-san rust-checked binary; do echo $p $v; done; done | xargs -P ${JOBS:-$(nproc)} -L1 bash -c 'run $0 $1' | sort | tee runs.txt
python3 - $M <<'E' | tee same.txt
import re, sys
procs = lambda f: {m[1]: m[0] for m in re.finditer(r'^static [^\n]*? p_(\w+)\(.*?^}', open(f).read(), re.S | re.M)}
for p in ('quorum-65', 'quorum-87'):
    for g in ('gen-phase', 'gen-batch'):
        a, b = procs(f'{sys.argv[1]}/{p}/moulin/gen/c/prog.c'), procs(f'{sys.argv[1]}/{p}/moulin/{g}/prog.c'); both = a.keys() & b.keys()
        print(f'{p} {g}: {len(both)} procedures also in gen, {sum(a[k] != b[k] for k in both)} differ')
E
for p in $P; do grep -v '^#' $T/dsa-plants.txt | while IFS= read -r l; do printf '%s\0%s\0' $p "$l"; done; done |
  xargs -0 -n2 -P ${JOBS:-$(nproc)} bash -c 'plant "$0" "$1"' | sort | tee plants.txt
N=$(grep -cvE '^(#|key )' $C); S=$(grep -c ': seen, ' plants.txt)
[ $(grep -c ", $N cases: .*; 0 fail$" runs.txt) = 16 ] && [ $(grep -cE ': [1-9][0-9]* procedures .* 0 differ$' same.txt) = 4 ] &&
  [ $S -gt 0 ] && [ $S = $((4 * $(grep -cv '^#' $T/dsa-plants.txt))) ] && echo pass || { echo fail; exit 1; }
