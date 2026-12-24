#!/bin/bash
# seam.sh ROUNDS TARGET..: builds Seam.lean without Mathlib, links it with the library, and runs it, then the controls on the first target; without targets it only builds.
# The sizes and offsets of all named structures, as parsed, are also compared with clang's.
# With CROSS=aarch64-linux-gnu- and RUN='qemu-aarch64 -cpu max', the routines and functions of the AArch64 targets run under that emulator.
# SIGS names the output of SeamSigs.lean, LIB the library. With COVER=1 the C of the library is compiled from Gen/Text, broken into
# a line for each statement and without unused functions, and the lines that the runs do not reach are listed.
set -e; cd "$(dirname "$0")/.."; here=$PWD; w=${WORK:-.lake/seam}; mkdir -p $w/TCB; w=$(realpath $w); n=$1; shift
[ -n "$SIGS" ] || { lake build Proof.Kem.Targets Proof.Dsa.Targets > /dev/null; SIGS=$w/sigs; lake env lean --run tests/SeamSigs.lean > $SIGS; }
python3 tools/expand.py --check; [ -n "$LIB" ] || { LIB=$w/lib/libfastpq.a; make -s -C ../code OUT=$w/lib; }
if [ -n "$COVER" ]; then
  rm -rf "${w:?}/cover"; mkdir $w/cover; cp $LIB $w/cover/lib.a; LIB=$w/cover/lib.a; more=", \"$(gcc -print-file-name=libgcov.a)\""
  cover() { sed -E 's/__attribute__\(\(noinline, unused\)\)/inline/g; s/([;{}]) /\1\n/g' Gen/Text/$1.c > $w/cover/$2.c; (cd "$w/cover"; gcc -O0 -w -fwrapv -fPIC --coverage -c $2.c; ar r lib.a $2.o); }
  for t in "$@"; do cover $t target_$t; [ $t != portable ] || for u in {keccak,kem,dsa,dsa_sample}_portable; do cover $u $u; done; done
fi
lists() { # library, directory
  nm $1 | awk '$2 == "T" && $3 ~ /^fastpq_/ {print "F(" $3 ")"}' > $2/symbols.inc
  sed -nE 's/F\((.*(dsa_sample.*|kem_sample_portable))\)/SHORT(\1, d)/p; s/F\((.*dsa_eta.*)\)/SHORT(\1, c)/p; s/F\((.*dsa_challenge.*)\)/SHORT(\1, 0)/p' $2/symbols.inc > $2/short.inc
  wrap=$(sed -E 's/SHORT\((\w+),.*/--wrap=\1/' $2/short.inc | paste -sd,)
}
if [ -n "$CROSS" ]; then
  make -s -C ../code OUT=$w/cross CC=${CROSS}gcc AR=${CROSS}ar; lists $w/cross/libfastpq.a $w/cross; export SERVER="$RUN $w/cross/serve"
  ${CROSS}gcc -DSERVE -O1 -w -static -I$w/cross -I../code/tests -o $w/cross/serve tests/seam.c $w/cross/libfastpq.a -Wl,$wrap
fi
lists $LIB $w
cp tests/Seam.lean lean-toolchain $w; cp TCB/Standins.lean TCB/Link.lean $w/TCB; ln -sfn $(realpath base/NistP) $w/NistP; ln -sfn $(realpath ../../000015-processor-model/lean/Isa) $w/Isa
printf 'name = "seam"\n[[lean_lib]]\nname = "Isa"\n[[lean_lib]]\nname = "NistP"\n[[lean_lib]]\nname = "TCB"\n[[lean_exe]]\nname = "seam"\nroot = "Seam"\nmoreLinkArgs = ["seam.o", "%s", "-Wl,%s"%s]\n' $(realpath $LIB) $wrap "$more" > $w/lakefile.toml
(cd "$w"; cc -std=gnu17 ${COVER:+-DCOVER} -O1 -fPIC -w -c -I. -I$here/../code/tests -I$(lean --print-prefix)/include $here/tests/seam.c; rm -f .lake/build/bin/seam; lake build seam > build.log || { cat build.log; exit 1; })
[ $# -gt 0 ] || exit 0
seam=$w/.lake/build/bin/seam; ulimit -s 1000000; e=0
run() { env $2 $seam $1 $SIGS $n $SEED > $w/$1$2.out && grep -q ' of 63 functions' $w/$1$2.out; }
for t in "$@"; do
  run $t & run $t SHORT=1 || e=1; wait $! || e=1; cat $w/$t.out; sed 's/$/, samplers failing/' $w/$t"SHORT=1.out"
done
if [ -n "$COVER" ]; then
  cd "$w/cover"; for o in *.gcda; do gcov -t $o | awk -F: -v f=${o%.gcda} '$1 ~ /[0-9#]/ && $2 > 0 && !seen[$2]++ {n++; if ($1 ~ /#/) {m++; l = l "\n  " substr($0, 17, 100)}}
    END {print f ":", n - m, "of", n, "lines reached" l}'; done
  exit $e
fi
for t in "$@"; do
  for f in $t $([ $t != portable ] || echo {keccak,kem,dsa,dsa_sample}_portable); do python3 tests/layouts.py $f $seam || e=1; done
done
# Controls: a change of a signature (in SIGS) or of the C text that the model reads has to be reported.
t=$1
alter() { sed -E "$1" $SIGS > $w/s; sed -E "$2" Gen/Text/$t.c > $w/t.c; }
judge() { if [ -n "$2" ]; then echo "control $1: $2" | cut -c1-160; else echo "control $1: MISSED"; e=1; fi; }
try() { alter "$1" "$2"; judge "$1$2" "$(TEXT=$w/t.c $seam $t $w/s 1 | grep -m1 "^FAULT.*$3")"; }
if [ $t = portable ]; then # file, edit, report; these runs are long and go side by side
  apart() { d=$w/files$1; rm -rf "${d:?}"; mkdir $d; cp Gen/Text/*portable.c $d; sed -Ei "$3" $d/$2.c
    judge "$2 $3" "$(TEXT=$d/portable.c FILES=$d $seam $t $SIGS 1 | grep -m1 "^FAULT.*$4")" > $w/control$1; }
  SHORT=1 apart 1 portable 's/\(memset\(a, 0, 1024\), a\)/a/' 'key_row.* is stuck' &
  apart 2 portable 's/(wipe_portable\(&w->s, )sizeof w->s/\1 320/' 'wipe_portable is stuck' &
  apart 3 keccak_portable s/0x8000000080008008/0x8000000080008009/ &
  apart 4 kem_portable 's/opaque\(15\)/opaque(10)/' &
  apart 5 dsa_sample_portable s/8380417/8300000/ &
  wait; cat $w/control[1-5]; ! grep -q MISSED $w/control[1-5] || e=1
  exit $e
fi
try '/dsa_key_row/s/b:416:1::0-416/b:416:1::0-408/' '' 'writes outside'
try '/dsa_ntt_small/s/:0-256,/:0-248,/' '' 'other bytes'
try '/dsa_mask_ntt/s/:0-576,/:0-568,/; /dsa_mask_ntt/s/:0-640,/:0-632,/' '' 'not local: a result'
try '/dsa_sample/s/b:1088:4:0-1024:/b:1088:4::/' '' 'not local: a result'
try '/kem_unpack12/s/0-384/0-376/' '' 'not local'
try '/dsa_aim/s/b:128:1:0-128/b:128:1:0-64,64-128/' '' 'not local'
try '/dsa_key_row/s/b:416:1::0-416:/b:416:1:::0-416/; /dsa_key_row/s/0-256,256-320/0-248,256-320/' '' 'not local: a clobbered byte'
try '/dsa_prepare_t0/s/b:416:1:/b:416:64:/' '' 'does not fit'
try '/dsa_aim/s/0-312/0-304/' '' 'writes outside'
try '' 's/(edge_copy_[a-z0-9]+\(key, w->g), 32/\1 + 1, 32/' 'other bytes'
try '' 's/0x1f0001/0x1f0002/' 'other bytes'
try '' 's/^  fastpq_edge_copy_[a-z0-9]+\(key->z, seed \+ 32, 32\);//' 'keygen_prepared.* leaves a result unset'
try '' 's/return !above;/return 1;/' 'returns another value'
alter '' '0,/typedef struct \{/s//typedef struct { uint8_t more;/'; judge 'a byte more in a structure' "$(TEXT=$w/t.c python3 tests/layouts.py $t $seam | grep -v ' 0 differ')"
sed -i 's/(addresses τ 2)/(addresses τ 1)/' $w/TCB/Standins.lean; (cd "$w"; lake build seam > build.log)
judge 'another step in the stand-in hintC' "$($seam $t $SIGS 1 | grep -m1 '^FAULT.*another address')"
exit $e
