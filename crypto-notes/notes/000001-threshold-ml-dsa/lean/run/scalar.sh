#!/bin/bash
# scalar.sh: compares the reading of chain-handshake's map to scalars in Channels/Statement/Scalar.lean with the code. The lines that it
# quotes and its table are those of src/ext.rs, and Scalar.lean prints vectors/scalar.txt. The script prints pass and exits with 0 if all agree.
set -uo pipefail
cd "$(dirname "$0")/.." || exit 2
model=Channels/Statement/Scalar.lean crate=../commonware/handshake
log=$(lake build +Channels.Statement.Scalar 2>&1) || { tail <<<"$log"; echo fail; exit 1; }
bad=0
quoted=$(sed -n 's/^ *0x/0x/; s/^\(0x.*\)[],]$/\1/p; s/^ *-- > //p' $model)
[ "$(wc -l <<<"$quoted")" = 18 ] || bad=1
diff <(echo "$quoted") <(sed -n '/^const ORDER_LESS_ONE/,/^];/s/^ *\(0x.*\),$/\1/p; /^fn scalar/,/^}/{/^ *\/\//d; s/^ *//p}' $crate/src/ext.rs) || bad=1
lake env lean --run run/Scalar.lean | cmp - $crate/vectors/scalar.txt || bad=1
if [ "$bad" = 0 ]; then echo pass; else echo fail; exit 1; fi
