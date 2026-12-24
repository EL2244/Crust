#!/bin/sh
# either.sh admit|block|verify DIR : the aggregator's and the validator's programs, on the files that the tower ledger's backend puts in DIR.
# IMAGE is the folder of the circuit file "image" and its parts, which ../lane/files.py writes. An upload is item V, item S, value proof, link, two rows.
C=$(cd "$(dirname "$0")/../../.." && pwd); L=$C/keys/either-order-signing/lane/bin; T=$C/short-proofs/short-tower-block/bin/block-proof
D=$(cd "${2:?usage: either.sh admit|block|verify DIR}" && pwd) && cd "${IMAGE:?}" || exit 2; export D L; exec >> "$D/log" 2>&1; echo "== $1"; ulimit -s 65536
statement() { python3 -c "
import os, struct
os.chdir(os.environ['D'])
l, t = (open(f, 'rb').read() for f in ('list', 'table'))
open('statement', 'wb').write(struct.pack('<2Q', len(l) // 32, len(t) // 32) + l + t + os.urandom($1))"; }
slots() { # from n uploads to the records of n slots: the rows are verified and replaced by the witnesses of their signatures
  python3 -c "
import os, struct, subprocess
D = os.environ['D'] + '/'
n, b, v = $1, open(D + 'pairs', 'rb').read(), struct.unpack_from('<I', open('V.prog', 'rb').read(24), 12)[0] - 32
u = [b[i * len(b) // n:(i + 1) * len(b) // n] for i in range(n)]
open(D + 'links', 'wb').write(b''.join(x[32:64] + x[64 + v:-14464] for x in u))
open(D + 'rows', 'wb').write(b''.join(x[-14464:] for x in u))
subprocess.run([os.environ['L'] + '/slot_records', 'one', 'S.prog', D + 'links', D + 'rows', D + 'odd'], check=True)
s = open(D + 'odd', 'rb').read()
open(D + 'slots', 'wb').write(b''.join(x[:64 + v] + s[i * len(s) // n + 32:(i + 1) * len(s) // n] for i, x in enumerate(u)))"; }
case $1 in
admit) cmp -n 64 "$D/items" "$D/pairs" && slots 1 && "$C/shared/wallet-proof/batch/bin/prove" batch.kf "$D/slots";;
block) # One batch. Each slot is followed by its cell: H_V(X(0)), the anchor and its place in the table.
  n=$(($(stat -c %s "$D/index") / 8))
  slots $n && "$L/prove" top batch.kf "$D/slots" "$D/batch" || exit 1
  python3 -c "
import os, struct
os.chdir(os.environ['D'])
l, t, ix, s, b = (open(f, 'rb').read() for f in ('list', 'table', 'index', 'slots', 'batch'))
cell = {s[g * len(s) // $n:][:32]: l[64 * g:64 * g + 32] + t[32 * j:32 * j + 32] + struct.pack('<H', j) for g, (j,) in enumerate(struct.iter_unpack('<Q', ix))}
open('batch', 'ab').write(b''.join(cell[b[64 * i:64 * i + 32]] for i in range(1024)))" || exit 1
  statement 32 && "$T" prove image "$D/statement" "$D/proof.out" "$D/batch";;
verify) statement 0 && "$T" verify image "$D/statement" "$D/proof";;
*) exit 2;;
esac
