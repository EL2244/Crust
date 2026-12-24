#!/bin/sh
# run.sh MACHINE [build] [time]: writes ../results/MACHINE/orders.csv (RESULTS: another place). Linux on x86-64 or AArch64; gcc, binutils, Go.
# OUT: work directory; BITS: added to the CPU feature word; CORES, PROCESSES, JOBS, WINDOW: see ../turns.sh.
set -eu
cd "$(dirname "$0")"
m=$1; shift; [ $# -gt 0 ] || set -- build time
S=$(cd ../../../code/small && pwd) O=${OUT:-../../build/ablations/orders} R=${RESULTS:-../results}/$m
mkdir -p "$O/plain" "$O/spoilt"; O=$(cd "$O" && pwd) asm=machine_$(uname -m).S
# object NAME ASSEMBLY PREFIX: the C implementation as one object, with its names prefixed
object() {
    make -s -C "$S" OUT="$O/$1.d" ASM="$2" CFLAGS="-O2 -I$S/asm -Wa,-I$S/asm" "$O/$1.d/libfastp.a"
    ld -r -o "$O/$1.o" "$O/$1.d"/o/*.o
    nm -g --defined-only "$O/$1.o" | awk -v p="$3" '{print $3, p $3}' > "$O/names"
    objcopy --redefine-syms="$O/names" "$O/$1.o"
}
link() { gcc -O2 -Wall -Wextra -Wno-unused-function -I"$S/c" -o "$O/$1" orders.c "$O/stored.o" "$O/copy.o" "$O/$2.o"; }
for step; do case $step in
build)
    (cd "$S" && PLAIN=1 go run ./gen "$O/plain")
    sed -E 's/^\tvpaddq/\tvpsubq/; s/^\tadcx/\tadox/; s/^\tadcs/\tsbcs/; s/^\tumlal/\tumlsl/' "$O/plain/$asm" > "$O/spoilt/$asm"
    object stored "$S/asm/$asm" ""; object copy "$S/asm/$asm" copy_; object plain "$O/plain/$asm" plain_; object spoilt "$O/spoilt/$asm" plain_
    link orders plain; link control spoilt
    "$O/orders" test > "$O/test.txt" || { grep -v ' 0 of' "$O/test.txt"; exit 1; }
    "$O/control" test | grep "generator's" > "$O/control.txt"    # additions spoilt: every form has to fail
    test "$(grep -c '64 of 64' "$O/control.txt")" = "$(grep -c "generator's" "$O/test.txt")"
    echo "$(wc -l < "$O/test.txt") forms right, $(wc -l < "$O/control.txt") controls wrong" ;;
time)
    for c in orders cores; do ROUNDS=${ROUNDS:-100} sh ../turns.sh "$O/$c.csv" "$O/orders" $c; done
    mkdir -p "$R"; { cat "$O/orders.csv"; tail -n +2 "$O/cores.csv"; } > "$R/orders.csv" ;;
esac; done
