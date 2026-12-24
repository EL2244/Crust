#!/bin/bash
# builds.sh WORK N: the generated C under other compilers, levels and sanitizers, each against the binary on the calls of corpus.py for N keys.
H=$(dirname "$(realpath "$0")"); export H W=$(realpath -m "$1"); wide=$([ $(uname -m) = x86_64 ] && echo gcc-v3 clang-v3); bad=0
B="gcc-O0 gcc-O1 gcc-O3 gcc-Os gcc-san clang-O0 clang-O2 clang-O3 clang-Os clang-san clang-msan $wide"
one() { G=$H/../$1; o=$W/builds/$1/$2; cc=${2%-*}; mkdir -p $o.d; case ${2#*-} in
    v3) f="-O3 -march=x86-64-v3";; san) f="-O1 -fsanitize=address,undefined -fno-sanitize-recover=all";; msan) f="-O1 -fsanitize=memory";;
    *) f=-${2#*-};; esac
  $cc -Wall -Wextra -Wconversion -Werror -Wno-unused-function $f -I$G/c $H/driver.c $G/c/mldsa.c -o $o; }; export -f one
for s in 44 65 87; do for b in $B; do echo $s $b; done; done | xargs -P $(nproc) -L 1 bash -c 'one $*' _ || exit 2
for s in 44 65 87; do SET=$s python3 $H/diff.py $2 $W/$s/bin.so $(printf "$W/builds/$s/%s " $B) > $W/builds/$s.txt & done
for s in 44 65 87; do wait -n || bad=1; done
for s in 44 65 87; do echo "builds $s: $(cut -d' ' -f1,2 $W/builds/$s.txt | grep calls), equal in $(grep -c 'differ: 0$' $W/builds/$s.txt) of $(wc -w <<< $B) builds"; done; exit $bad
