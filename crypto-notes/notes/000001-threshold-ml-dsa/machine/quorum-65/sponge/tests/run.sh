#!/bin/bash
# run.sh MOULIN WORK [CASES]: MOULIN is the folder moulin of one parameter set, WORK a new folder; CASES among scan twin 9 0 1 2 3 wide (default: scan twin 9 0 3)
set -e; trap '[ $? = 0 ] && echo PASSED || echo FAILED' EXIT; [ $# -ge 2 ]; H=$(cd "$(dirname "$0")" && pwd); T=$(cd "$1" && pwd)
for c in "${@:3}"; do case $c in scan|twin|wide|[01239]) ;; *) exit 2;; esac; done
mkdir "$2"; O=$(cd "$2" && pwd); shift 2; case $H$T$O in *[!A-Za-z0-9_./-]*) exit 2;; esac
export ARCH=$([ $(uname -m) = aarch64 ] && echo a64 || echo x64) LEVEL=$(sed -n 's/.*"pair ML-DSA-\(..\) v1".*/\1/p' $T/caller/coord_math.h) NUMBA_CACHE_DIR=$O/numba
F="-O2 -w -fPIC"
gcc -O3 -fPIC -shared $H/perm.c -o $O/libperm.so; bash $T/binary/mklib.sh $T/binary/gen/$ARCH $T/gen $O & a=$!
# the coordinator, compiled, with its five texts of Keccak-f replaced
for g in gen/c gen-phase gen-batch; do mkdir -p $O/r/$g; cp $T/$g/prog.h $O/r/$g/
  sed 's/^static void p_keccak_f(.*/void pi(uint64_t *); static void p_keccak_f(uint64_t *a) { pi(a); } static void old(uint64_t *a) {/' $T/$g/prog.c > $O/r/$g/prog.c; done
cp $T/caller/*.[ch] $O/r/
sed -i 's/^static void keccak(u64 .*/static void keccak(u64 *a) { pi(a); }/; s/^static void keccak4(.*/static void keccak4(v4 *a) { for (int k = 0; k < 4; k++) { u64 w[25]; for (int i = 0; i < 25; i++) w[i] = a[i][k]; pi(w); for (int i = 0; i < 25; i++) a[i][k] = w[i]; } }/' $O/r/coord_math.h
gcc $F -I$O/r/gen-phase -c $O/r/core.c -o $O/core.o & b=$!; gcc $F -I$O/r/gen-batch -c $O/r/batchcoord.c -o $O/batchcoord.o & c=$!
gcc $F -I$O/r/gen/c -c $O/r/coord.c -o $O/coord.o; wait $a; wait $b; wait $c; gcc -shared $O/coord.o $O/core.o $O/batchcoord.o -o $O/coord.so
ulimit -S -s 262144; echo ML-DSA-$LEVEL, binary for $ARCH; J=
for c in ${@:-scan twin 9 0 3}; do case $c in
  scan) python3 -I -B $H/scan.py $T $O;;
  twin) for a in x64 a64; do G=binary/gen/$a; mkdir -p $O/twin/$G      # control: the bytes of keccak_f once more, at the end
      { grep -E ':$|\.byte|\.text' $T/$G/image.s; echo m_twin:; sed -n '/^m_keccak_f:/,/^m_[^k]/p' $T/$G/image.s | grep byte; } > $O/twin/$G/image.s
      python3 -I -c "import sys; sys.stdout.buffer.write(bytes(int(x) for l in sys.stdin if '.byte' in l for x in l.split()[1].split(',')))" < $O/twin/$G/image.s > $O/twin/$G/image.bin; done
    [ $(python3 -I -B $H/scan.py $O/twin $O/twin | grep -c "m_twin.: 58.*LOOK$") = 2 ]; echo 'a second text is seen in both binaries';;
  9) PERM=9 python3 -I -B $H/play.py $T $O;;
  wide) PERM=3 python3 -I -B $H/play.py $T $O alone;;
  *) PERM=$c python3 -I -B $H/play.py $T $O > $O/$c.log 2>&1 & J="$J $!:$c";; esac; done
bad=0; for j in $J; do wait ${j%:*} || bad=1; cat $O/${j#*:}.log; done; exit $bad
