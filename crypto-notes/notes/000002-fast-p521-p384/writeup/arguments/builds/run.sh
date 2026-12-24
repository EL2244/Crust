#!/bin/sh
# usage: [CCS='gcc-13 clang-18'] [JOBS=8] sh run.sh [park gathers clearing]   on x86-64 Linux; writes out/
# CCS: the compilers; by default those of gcc 11 to 15 and clang 16 to 22 that are installed.
. "$(dirname "$0")/../../keep.sh"
needs
CCS=${CCS:-$(for c in gcc-{11..15} clang-{16..22}; do ! command -v $c > /dev/null || echo $c; done)}
[ -n "$CCS" ] || { echo "no compiler found; CCS names the compilers" >&2; exit 1; }
for c in $CCS gcc; do command -v $c > /dev/null || { echo "$c is not installed; CCS names the compilers" >&2; exit 1; }; done
export T=$B S=../../../code/small
version() { $1 --version | sed -n 1p | grep -o -E '[0-9]+\.[0-9]+\.[0-9]+' | sed -n 1p; }
each() { xargs -P ${JOBS:-8} -L 1 sh -c "$1" - | sort -V; }

# Places where a loaded word reaches an address or a jump in a chain of doublings (park.c, which also tests its result), by compiler and flags.
park() {
    echo "compiler, flags: places, with addresses in vector registers and without"
    for s in $S/c/*.c; do [ ${s##*/} = p384.c ] || gcc -O2 -fPIC -D_DEFAULT_SOURCE -DFASTP_NO_ASM -c -o $T/${s##*/}.o $s; done
    for c in $CCS; do for f in -O2 -O3 -Os '-O2 -mbmi2 -madx' '-O2 -fno-omit-frame-pointer' '-O2 -fstack-protector-strong'; do echo $c $(version $c) $f; done; done |
      each 'c=$1 v=$2; shift 2; o=$T/$$; for p in "" -DNO_PARK; do $c -fno-stack-protector "$@" $p -DFASTP_NO_ASM -I$S/c -o $o$p park.c $T/*.c.o && $o$p || exit 1; done
        with=$(python3 loaded.py $o doublings) && without=$(python3 loaded.py $o-DNO_PARK doublings) && echo "${c%-*} $v, $*: $with, $without"'
}

# Gathers, and other masked memory operands, in the portable C of the C implementation, by target.
gathers() {
    echo "compiler, flags: gathers / masked loads, masked stores and scatters, in the files that have any"
    for c in $CCS; do for o in -O2 -Os; do for a in x86-64-v3 skylake x86-64-v4 icelake-server znver3 znver4 'x86-64-v4 -mno-gather' 'znver4 -mno-gather'; do echo $c $(version $c) $o -march=$a; done; done; done |
      each 'c=$1 v=$2; shift 2; o=$T/$$.s; found=; echo | $c "$@" -S -o $o -x c - 2> /dev/null || { echo "${c%-*} $v, $*: flags not accepted"; exit; }
        for f in $S/c/*.c; do $c "$@" -std=c99 -fno-jump-tables -D_DEFAULT_SOURCE -DFASTP_NO_ASM -S -o $o $f || exit 1
          g=$(grep -c -E "^\s*vp?gather" $o); m=$(grep -E "^\s*v(p?maskmov|.*\{%k[1-7]\})" $o | grep -v gather | grep -c "("); [ $g$m = 00 ] || found="$found ${f##*/} $g / $m;"; done
        echo "${c%-*} $v, $*:${found:- none}"'
}

# What a call leaves in memory under flags that change where frames lie (left.c), with the assembly and in the portable code.
# machine.h refuses -fsanitize=safe-stack; these builds take a copy without that line.
# libgcc sizes the segments of -fsplit-stack by sysconf(_SC_SIGSTKSZ), which AMX makes large (47,808 bytes). The stored run is from such a processor, with CCS='gcc-13 clang-18'.
clearing() {
    echo "compiler, flags: bytes that depend on the key after fastp_ecdh and fastp_sign on P-384, and on P-521 (flags that a compiler lacks are not listed)"
    cp -r $S/c $S/asm $T; sed -i '/^#error .*safe-stack/d' $T/c/machine.h
    gcc -O2 -I$T/c -c -o $T/left.o left.c
    for c in $CCS; do for o in -O2 -O3 -Os; do for f in '' -fsanitize=safe-stack -fsplit-stack; do for a in '' -DFASTP_NO_ASM; do echo $c $(version $c) $o $f $a; done; done; done; done |
      each 'c=$1 v=$2; shift 2; o=$T/$$; echo "int main(void) { return 0; }" | $c "$@" -o $o -x c - 2> /dev/null || exit 0
        $c "$@" -std=c99 -fno-jump-tables -D_DEFAULT_SOURCE -Wl,-z,now -o $o $T/left.o $T/c/*.c $T/asm/machine_x86_64.S || exit 1
        echo "${c%-*} $v, $*: $($o || { s=$?; [ $s -gt 128 ] && echo "killed by SIG$(kill -l $s)" || echo "failed with status $s"; })"'
}

for w in ${*:-park gathers clearing}; do vary $w.txt $w; done
