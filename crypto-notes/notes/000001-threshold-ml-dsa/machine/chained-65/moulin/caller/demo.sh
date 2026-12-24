#!/bin/bash
# demo.sh BUILD WORK [T F N K KAPPA W]: key generation, its test signature, a resharing to 3 of 5, its test signature, retiring (one new party can then stop all batches: D9 asks for consent); each party is a process on a socket pair
set -eo pipefail; B=$(cd "$1" && pwd); H=$(cd "$(dirname "$0")" && pwd); mkdir "$2"; cd "$2"; T=${3:-3}; F=${4:-1}; N=${5:-5}; K=${6:-32}; KAP=${7:-2}; W=${8:-3}
place() { { printf 'owner demo\nuse trial, no orders\nfamily 1\nnumber %s\nsizes %s\nkey %s\n' $1 "$2 $3 $4" $5; for ((i = 0; i < $4; i++)); do echo "$i operator $1-$i"; done; } > $1.text
  for ((i = 0; i < $4; i++)); do mkdir -p m$1-$i; cp $1.text m$1-$i; $B/moulin make m$1-$i $1 $i; done
  $B/moulin committee $1 $2 $3 $(for ((i = 0; i < $4; i++)); do echo m$1-$i/$1.ek; done) > $1.committee; }
# In use each party starts serve itself, and the coordinator only dials it.
# Operators compare these lines in person; here a script does. A true APPROVE also tests MOULIN_SIGNERS. Other messages are approved like the test text.
same() { [ $(sort -u | wc -l) = 1 ] || { echo "lines differ"; exit 1; }; }
cat > approve <<'E'
if [ "$MOULIN_KEY" = run ]; then grep -sqxF "$(cat)" allowed && rm allowed && sync .
else cat > /dev/null; grep -sqxF "$MOULIN_KEY $MOULIN_COMMITTEE $MOULIN_NAME $MOULIN_TEXT $MOULIN_HASH" allowed; fi
E
links() { L=(); for ((i = $2; i < $3; i++)); do L+=("$i=ulimit -s 8192; exec $B/moulin serve m$1-$i - 'sh ../approve'"); done; }
Z=$(printf '0%.0s' {1..128}); hash() { $B/moulin show m$1-0 $1 | cut -d' ' -f8; }; mark() { $B/moulin show m$1-0 $1 | cut -d' ' -f9-; }
name() { $B/moulin report m$1-0 $1 | cut -d' ' -f10; }; put() { for d in m$1-*; do echo "$2" > $d/new; sync $d/new; flock $d/lock mv $d/new $d/allowed; sync $d; done; }
sha() { python3 -c "import hashlib; print(hashlib.sha3_512(open('$1', 'rb').read()).hexdigest())"; }
allow() { echo "test of sharing $1 $(name $1) $(sha $1.text)" > msg$1; put $1 "$PK $1 $(name $1) $(sha $1.text) $(sha msg$1)"; }
check() { [ $($B/moulin hash $1) = $PK ] && [ -s $3 ] && python3 - "$@" <<'E'
import sys
from cryptography.hazmat.primitives.asymmetric import mldsa
k, m, s = (open(f, 'rb').read() for f in sys.argv[1:4])
for i in range(0, len(s), 3309): mldsa.MLDSA65PublicKey.from_public_bytes(k[64:2016]).verify(s[i:i + 3309], m)
print(len(s) // 3309, 'signatures pass the stock verifier')
E
}
place 1 $T $F $N -; for d in m1-*; do cp 1.committee $d; done
for d in m1-*; do $B/moulin show $d 1; done | same
links 1 0 $N; for t in 1 2 3; do put 1 "keygen 1 0 - $(hash 1) $Z $Z $(mark 1)"; $B/coord keygen 1.committee key1 "${L[@]}" && break; [ -z "$(find m1-* -name '*.key')" ]; done; for d in m1-*; do $B/moulin report $d 1; done | same
PK=$($B/moulin report m1-0 1 | cut -d' ' -f12); allow 1; $B/coord sign key1 msg1 sig1 $K $KAP $W 1 "${L[@]}"; check key1 msg1 sig1
place 2 3 1 5 $PK; for d in m1-* m2-*; do cp 1.committee 2.committee 1.text 2.text $d; done
for d in m2-*; do $B/moulin show $d 2; done | same; for d in m1-*; do [ "$($B/moulin show $d 2)" = "NO PARTY $($B/moulin show m2-0 2)" ]; done
put 1 "leave 1 2 $(name 1) $Z $(hash 2) $PK $(mark 2)"; put 2 "join 2 1 $(name 1) $(hash 2) $(hash 1) $PK $(mark 1)"
links 1 $((N - T)) $N; O=("${L[@]}"); links 2 0 5; $B/coord reshare key1 2.committee key2 $T "${O[@]}" "${L[@]}"
put 1 none; for d in m2-*; do $B/moulin report $d 2; done | same; [ $($B/moulin report m2-0 2 | cut -d' ' -f12) = $PK ]
allow 2; $B/coord sign key2 msg2 sig2 32 2 3 2 "${L[@]}"; check key2 msg2 sig2
for d in m1-*; do $B/moulin retire $d 1 2 $($B/moulin report m2-0 2 | cut -d' ' -f10,14); done; echo "the old parties have retired"
