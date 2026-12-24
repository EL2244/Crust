#!/bin/sh
# build.sh [FORM]...: builds the C implementation in several forms, each from a changed copy of code/small. For each backend, form
# and curve: build/tuning/BACKEND__FORM-pBITS.so, the adapter ../small.c, and key-BACKEND__FORM-pBITS.so, key generation alone (key.c).
#
#   built          as it is; copy: the same once more, as a control
#   no_ahead       without the prefetches of code, tables and stack, and without the loads of text ahead of [k]G
#   no_loads       with prefetches in the place of these loads
#   no_addresses   addresses and counts are loaded by mov, not through a vector register (as no-rule in ../ct)
#   plain_loads    so are single words of numbers, and loads lose the indexes that serve the rule alone
#   no_drain       without the runs of 64 stores (drain in c/curve.c)
#   no_fences      without the two fences of the MXCSR guard
#   no_room        clears 512 bytes of stack where the code clears 16 KiB for the frame of a signal; under a routine, 3 or 4 pages fewer
#   bare           no_ahead, no_drain and no_fences together; waits: the same with 16 fences at the entry of the assembly
#   gcc, clang     by that compiler; gcc_no_intrinsics, clang_no_intrinsics: carries by 128-bit sums
# On AArch64: built, copy, no_ahead and no_loads.
set -eu
cd "$(dirname "$0")/.."
L=$PWD/${BUILD:-build} B=$PWD/${BUILD:-build}/tuning
# backend:bits set:bits cleared in the CPU feature word
BACKENDS='detected:0:0 programs:0:FASTP_TUNED' FORMS='built copy no_ahead no_loads' S=asm/machine_$(uname -m).S
if [ $(uname -m) = x86_64 ]; then
    BACKENDS="$BACKENDS ifma128:FASTP_NARROW:0 avx2:FASTP_AVX2:FASTP_IFMA|FASTP_TUNED mulx:0:FASTP_IFMA|FASTP_AVX2|FASTP_TUNED
        mulx_routines:FASTP_TUNED:FASTP_IFMA|FASTP_AVX2|FASTP_SPACED portable:0:~0u"
    FORMS="$FORMS no_addresses plain_loads no_drain no_fences no_room bare waits gcc gcc_no_intrinsics clang clang_no_intrinsics"
fi
[ $# -gt 0 ] || set -- $FORMS
change() { perl -0pi -e '$n = '"$2"'; $n or die "nothing to change in $ARGV\n"' "$d/$1"; }
for form; do
    d=$B/$form; rm -rf "$d"; mkdir -p "$d"; cp -a ../code/small/. "$d"; cc=cc
    case $form in no_ahead | bare | waits)
        change $S 's/^(\w+):\n(\tprefetch.*\n)+\tsubq \$-128, %\w+\n\tdecl %\w+\n\tjne \1\n|\tcbnz x10, Lroutine_ahead\n//gm' # their loops
        change $S 's/^\t(prefetch|prfm).*\n//gm'
        change c/curve.c 's/(ahead\[SETS\]\[2\] = )\{.*?\};/$1\{{0}};/s'
        change c/curve.c 's/__builtin_prefetch/(void)/g'; change c/comb.c 's/__builtin_prefetch/(void)/g' ;;
    esac
    case $form in no_drain | bare | waits) change c/curve.c 's/\.rept 64/.rept 0/' ;; esac
    case $form in no_fences | bare | waits) change $S 's/(vldmxcsr 68\(%rsp\)\n)\tlfence\n/$1/'; change $S 's/\tlfence\n(\tvldmxcsr 56\(%rsp\))/$1/' ;; esac
    case $form in
    no_loads) change $S 's{^L(ahead_pair|routine_load):.*?\t(jne|cbnz) }{$& =~ s/vmovd (.*), %xmm0/prefetcht1 $1/gr =~ s/ldr x11,/prfm pldl2keep,/gr}mse' ;;
    waits) change $S 's/^\tvstmxcsr /\t.rept 16\n\tlfence\n\t.endr\n$&/gm' ;;
    no_addresses) change $S 's/\tvmovq (-?\d*\(%r(?:14|15|sp|bx)\)|952\(%rsi\)), %xmm0\n\tvmovq %xmm0, (%r\w+)\n/\tmovq $1, $2\n/g' ;;
    plain_loads) change $S 's/\tvmovq (-?\d*\(.*?\)), (%xmm\d+).*\n\tvmovq \2, (%r\w+)/\tmovq $1, $3/g'
        change $S 's/\(,(%r\w+),1\)/($1)/g'; change $S 's/(movq -?\d*\(%r(?:si|cx)),%r(?:bp|10),1(\), %rdx)/$1$2/g' ;;
    no_room) change $S 's/\tmovl \$63, %ecx(\n\tmovq %rsp, %r14)/\tmovl \$1, %ecx$1/g'; change $S 's/(shll \$4, %ecx\n\tsubl) \$63,/$1 \$1,/g'
        change $S 's/leaq -16384\(%r14/leaq -512(%r14/g'; change c/curve.c 's/64 \+ 16384 \+ 4095/64 + 512 + 4095/' ;;
    gcc* | clang*) cc=${form%%_*} ;;
    esac
    case $form in *_no_intrinsics) change c/p384.c 's/^#(if|elif) .*/#$1 0/gm' ;; esac
    make -s -C "$d" CC=$cc OUT="$d/out" "$d/out/libfastp.a"
    for x in $BACKENDS; do
        b=${x%%:*} drop=${x##*:} add=${x#*:}
        case $b:$form in portable:gcc* | portable:clang*) ;; portable:* | *:gcc* | *:clang*) continue ;; esac
        for p in 384 521; do
            so="-O2 -shared -fPIC -Wl,-Bsymbolic,--gc-sections,--wrap=fastp_cpu -I$d/c -DBITS=$p -DADD=${add%%:*} -DDROP=$drop clock/bits.c"
            cc $so -Wl,--version-script=baselines/export.map -isystem "$L/aws-lc/include" -DNAME="\"small-${b}__$form\"" -DSOURCE="\"$form\"" \
                -o "$B/${b}__$form-p$p.so" small.c "$d/out/libfastp.a" "$L/aws-lc/libcrypto.a" -lpthread
            cc $so -o "$B/key-${b}__$form-p$p.so" tuning/key.c "$d/out/libfastp.a"
        done
    done
    rm -rf "$d"
done
