#!/bin/sh
# tower.sh wallet|admit|block|verify DIR : the programs of the four levels, on the files that src/backend.rs puts in DIR.
# IMAGE is the folder of the circuit file "image" and its parts, and CIRCUITS that of the witness programs. The programs' messages go to DIR/log.
C=$(cd "$(dirname "$0")/../.." && pwd)
W=$C/shared/wallet-proof
T=$C/short-proofs/short-tower-block/bin/block-proof
D=$(cd "${2:?tower.sh COMMAND DIR}" && pwd) || exit 2
cd "${IMAGE:?}" || exit 2
exec >> "$D/log" 2>&1
echo "== $1"
statement() { python3 -c "
import os, struct, sys
d, n = sys.argv[1], int(sys.argv[2])
l, t = (open(d + '/' + f, 'rb').read() for f in ('list', 'table'))
open(d + '/statement', 'wb').write(struct.pack('<2Q', len(l) // 32, len(t) // 32) + l + t + os.urandom(n))" "$D" "$1"; }
case $1 in
wallet) # The host has tested its own witnesses, so the provers run on whatever they are given.
  ulimit -s 65536
  CARELESS=1 "$C/systems/tower-specification/proofs/bin/pay4096" "$CIRCUITS" . "$D" 0 $(($(stat -c %s "$D/items") / 128)) "$D/pairs.out";;
admit) # One record, which starts with the two items.
  [ $(stat -c %s "$D/pairs") = $(od -An -tu4 -j12 -N4 union.prog) ] && cmp -n 64 "$D/items" "$D/pairs" && "$W/batch/bin/prove" batch.kf "$D/pairs";;
block) # Batches of 1,024 groups. Each slot is followed by its cell: H_V(X(0)), the anchor and its place in the table.
  n=$(($(stat -c %s "$D/index") / 8))
  rm -f "${D:?}"/part.* "${D:?}"/batch.*
  split -b $(($(stat -c %s "$D/pairs") / n * 1024)) "$D/pairs" "$D/part." || exit 1
  for p in "$D"/part.*; do "$W/batch/bin/prove" batch.kf "$p" "$D/batch.${p##*.}" || exit 1; done
  python3 - "$D" $n << 'EOF' || exit 1
import glob, struct, sys
d, n = sys.argv[1], int(sys.argv[2])
l, t, ix, pairs = (open(d + '/' + f, 'rb').read() for f in ('list', 'table', 'index', 'pairs'))
cell = {}
for g, (j,) in enumerate(struct.iter_unpack('<Q', ix)):
    at = g * (len(pairs) // n)
    cell[pairs[at:at + 32]] = l[64 * g:64 * g + 32] + t[32 * j:32 * j + 32] + struct.pack('<H', j)
for f in glob.glob(d + '/batch.*'):
    b = open(f, 'rb').read()
    open(f, 'ab').write(b''.join(cell[b[64 * i:64 * i + 32]] for i in range(1024)))
EOF
  statement 32 && "$T" prove image "$D/statement" "$D/proof.out" "$D"/batch.*;;
verify)
  statement 0 && "$T" verify image "$D/statement" "$D/proof";;
*) exit 2;;
esac
