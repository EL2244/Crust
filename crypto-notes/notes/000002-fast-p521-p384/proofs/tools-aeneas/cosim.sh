#!/bin/bash
# cosim.sh CODE DIR: runs rust/src/cases.rs and more.rs as rustc compiles it and as Aeneas translates it, over FunsExternal and Aeneas's library.
# The two halves can run apart: cosim.sh CODE DIR rust (cargo, Charon, Aeneas), then cosim.sh - DIR lean (in a tree with .lake).
# cosim.sh CODE DIR cases writes rustc's outcomes alone, for a host of another architecture.
set -euo pipefail; export LC_ALL=C
here=$(cd "$(dirname "$0")/.." && pwd); t=$here/tools-aeneas; dir=$(mkdir -p $2 && cd $2 && pwd); part=${3:-both}
if [ $part != lean ]; then
  rm -rf $dir/lines* $dir/code; mkdir $dir/code; cp -r $1/{rust,asm,testdata,Cargo.toml} $dir/code; python3 $t/more.py $dir/code/rust/src
  (cd $dir/code; FASTP_COSIM=$dir/lines RUSTFLAGS='--cfg cosim -Coverflow-checks -Cdebug-assertions' cargo test -q --release --target-dir $dir/target --lib -- cosim::cosim)
  [ $part = cases ] && exit
  bash $t/translate.sh $dir/code --to $dir --cfg cosim
  lost=$(comm -23 <(python3 $t/items.py $here/Fastp) <(python3 $t/items.py $dir/Fastp))
  [ -z "$lost" ] || { echo "not the proved translation: $lost" | cut -c1-300; exit 1; }
fi
[ -s $dir/lines ] || { echo 'no cases'; exit 1; }
[ $part = rust ] && exit
cd $here; path=${LEAN_PATH:-$(lake env printenv LEAN_PATH)}; cd $dir; cp $here/lean-toolchain $t/Cosim.lean .
sed -i 's/^noncomputable section//' Fastp/Funs.lean
sed "s/^opaque arch.code .*/def arch.code (_ words : Usize) : Std.Array U64 words := Std.Array.repeat words 0#u64/; s/^opaque arch.offered : U32$/def arch.offered : U32 := $(cat lines.offered)#u32/; s/^opaque system.line : .*/def system.line (s : Slice U64) : Fin 8 := .ofNat 8 s.length/" $here/Fastp/FunsExternal.lean > Fastp/FunsExternal.lean
export LEAN_PATH=$dir:$path; rm -f Cosim.o Fastp/*.o
for m in Fastp/Types Fastp/Steps Fastp/FunsExternal Fastp/Funs Cosim; do lean -o $m.olean -c $m.c $m.lean || exit 1; leanc -c -O2 -w $m.c -o $m.o & done; wait
python3 $t/native.py ${OBJECTS:-$dir/objects} Aeneas
leanc -o cosim Cosim.o Fastp/*.o ${OBJECTS:-$dir/objects}/deps.a -rdynamic
rm -f part.*; split -n r/${JOBS:-$(nproc)} lines part.
ulimit -s 4000000
ls part.* | xargs -P0 -n1 ./cosim > result || true
grep -A2 differs result | cut -c1-2000 || true
awk '$1 == "case" {e[$2] += $3; p[$2] += $4; d[$2] += $5; n += $3 + $4} END {for (k in e) print "case", k, e[k], "equal", p[k], "panic in both", d[k], "differ"; exit n != '$(wc -l < lines)'}' result | sort -nk2
