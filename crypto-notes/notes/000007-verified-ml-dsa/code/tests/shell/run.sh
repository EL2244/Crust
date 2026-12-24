#!/bin/bash
# run.sh WORK [c|edges|api]..: tests of the shell. c: link, host, back and state, with controls. api: needs Python's cryptography and WORK/shell-*.so (../libs.sh).
H=$(dirname "$(realpath "$0")"); C=$H/../..; W=$(realpath -m "$1"); O=$W/shell; shift; mkdir -p $O; A=$([ $(uname -m) = aarch64 ] && echo a64 || echo x64); bad=0
for stage in "$@"; do case $stage in
c) for k in $A c; do make -s -C $C/shell CODE=$k OUT=$O/$k && gcc -O2 -I$C/shell $H/link.c $O/$k/libmldsa.a -o $O/link-$k && $O/link-$k || bad=1; done
  for k in $A c; do nm -g --defined-only $O/$k/libmldsa.a | awk 'NF == 3 && $3 !~ /^mldsa(44|65|87)_/ {exit 1}' && gcc -O2 -I$C/shell $H/host.c $O/$k/libmldsa.a -o $O/host && $O/host || bad=1; done
  for x in -U__linux__ -U__LP64__ -D__BYTE_ORDER__=4321 "-U__x86_64__ -U__aarch64__"; do gcc -w $x -E $C/shell/shell.c 2>&1 | grep -q 'error.*The shell is for' || { bad=1; echo "builds with $x"; }; done
  python3 $H/linked.py $O/link-$A $C/{44,65,87}/$A || bad=1
  for s in 44 65 87; do for x in 0 1; do gcc $(sed -n "s/^HARDEN = //p" $C/shell/Makefile) -DCONTROL=$x -DSET=$s -I$C/shell -I$C/$s/$A $H/back.c $O/$A/code$s.o -o $O/back || bad=1
    if [ $x = 0 ]; then $O/back || bad=1; else $O/back | sed "s/FAILED/caught/; s/^/control /" | grep caught || bad=1; fi; done; done
  for s in 44 65 87; do for k in $A c; do for x in "" -DCONTROL; do
    gcc -w $(sed -n "s/^HARDEN = //p" $C/shell/Makefile) $x -DSET=$s -I$C/shell -I$C/$s/$k $H/state.c $O/$k/code$s.o -o $O/state || bad=1
    if [ -z "$x" ]; then echo -n "$k "; $O/state || bad=1; else $O/state | sed "s/FAILED/caught/; s/^/$k control /" | grep ' [1-9][0-9]* register and [1-9].*caught' || bad=1; fi; done; done; done;;
edges) for s in 44 65 87; do gcc -O2 -w -fsanitize=address,undefined -fno-sanitize-recover=all -DSET=$s -I$C/shell -I$C/$s/$A $H/edges.c -o $O/edges && $O/edges || bad=1; done;;
api) for s in 44 65 87; do for k in bin c; do SET=$s python3 $H/api.py $W/shell-$k.so || bad=1; done; done;;
esac; done; exit $bad
