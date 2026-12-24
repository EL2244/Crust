#!/bin/bash
# forge.sh DIR : strikes two constraints from a registered circuit, forges a block under the struck files, and shows which
# checks refuse it (after run.sh DIR fast four-layer-fast).
D=$(realpath "$1"); cd "$(dirname "$0")/.."; F=bin/struck; C=block/close-input/target/release/close-input; W=bin/run-block
digest() { b3sum --no-names $1 2> /dev/null || python3 -c "import blake3,sys; print(blake3.blake3(open('$1','rb').read()).hexdigest())"; }
[ -x $C ] || { echo "build $C first (cargo build --release)" >&2; exit 1; }
[ -x bin/block-check ] || { echo "run build.sh first" >&2; exit 1; }
rm -rf "$F"; $C forge $D $F
for n in fast four-layer-fast; do cp $W/$n.files $W/$n.true-files; done
echo "under the struck files:"; STEP=0 bash block/run.sh $F fast four-layer-fast
echo "under the true files:"
for n in fast four-layer-fast; do
  X=; [ $n = fast ] || X=-four-layer
  echo "  $n: $(bin/block-check$X check $W/$n.true-files $(digest $W/$n.true-files) $F/list $W/$n.string)"
done
echo "admission:"
for d in $D $F; do
  [ $d = $D ] && w=true || w=struck
  [ $($C key $d) = $(xxd -p -c 32 $D/key) ] && echo "  the $w circuit files give the ledger's key" || echo "  the $w circuit files give another key"
done
echo "  struck tables against the true circuit files: $(../recursive-backend-block-proof/bin/master-table check $D $W/tables | head -1)"
