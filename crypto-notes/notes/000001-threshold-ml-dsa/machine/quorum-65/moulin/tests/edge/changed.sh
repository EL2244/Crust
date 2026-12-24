#!/bin/bash
# changed.sh PRINT OUT TRACES: changed calls (run.c) on printed C and Rust, then on the reference. PRINT has c/, rust/, lib.so, coord.so.
H=$(dirname "$(realpath "$0")"); G=$(realpath $1); mkdir -p $2; O=$(realpath $2); TR=$(realpath $3); cd "$O" || exit 2; ulimit -S -s 1000000; export LIB=$O/p-rust/lib.so
mkdir -p p; cp -r $G/c $G/rust $G/lib.so $G/coord.so p/; touch p/inplace; bash $H/../variants.sh p rust; bash $H/build.sh p r gcc-O1 rust
python3 $H/cut.py $TR/hears.bin hears.bin 25; python3 $H/cut.py $TR/reshare-3of9-2of7.bin reshare.bin; python3 $H/cut.py $TR/pre-2of6-gaps.bin batch.bin
for t in hears reshare batch; do for b in gcc-O1 rust; do DUMP=dump r/$b $t.bin 6 3 > c-$t.$b 2>&1; done
  cmp -s c-$t.gcc-O1 c-$t.rust || echo "DIFFERS $t"; grep -l 'FAULT\|DIFFERS\|BAD\|ERROR\|panicked' c-$t.* | sed 's/^/FAULT in /'; echo "$t: $(tail -1 c-$t.gcc-O1)"; python3 $H/pycheck.py dump; done
