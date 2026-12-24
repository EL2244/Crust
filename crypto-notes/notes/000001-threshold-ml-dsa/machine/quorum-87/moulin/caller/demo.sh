#!/bin/bash
# demo.sh BUILD WORK [T F B N]: key generation (3 of 4, b = 2), its test (D9) in a stream, at which the last party falls silent after the batch, a resharing to 2 of 4, its test, retiring; each link is a process on a socket pair
set -eo pipefail; umask 077; B=$(cd "$1" && pwd); mkdir $2; cd "$2"; T=${3:-3}; F=${4:-1}; O=${5:-2}; N=${6:-4}; M=$((T > 2 * F ? T : 2 * F + 1))
place() { { printf 'owner demo\nuse trial, no orders\nfamily 1\nsizes 2 1 4 3, %s\nnumber %s\nkey %s\n' "$T $F $N $O" $1 $6; for ((i = 0; i < $5; i++)); do echo "$i operator $1-$i"; done; } > $1.text
  for ((i = 0; i < $5; i++)); do mkdir -p m$1-$i; cp $1.text m$1-$i; $B/moulin make m$1-$i $1 $i; $B/moulin link m$1-$i $1 hub; cp m$1-$i/$1.hub.link link$1-$i; done
  $B/moulin committee $1 $2 $3 $4 $(for ((i = 0; i < $5; i++)); do echo m$1-$i/$1.ek; done) > $1.committee; }
# In use each party starts serve itself, under its own account, and the coordinator only dials it.
# Operators compare these lines in person; here a script does. A true APPROVE may also test MOULIN_SIGNERS. Other messages are approved like the test text.
same() { [ $(sort -u | wc -l) = 1 ] || { echo "lines differ"; exit 1; }; }
cat > approve <<'E'
if [ "$MOULIN_ASK" = run ]; then grep -sqxF "$(cat)" allowed && rm allowed && sync .
else cat > /dev/null; [ -e slow ] && [ "$MOULIN_ASK" = begin ] && sleep 3 && exit 1; grep -sqxF "$MOULIN_KEY $MOULIN_COMMITTEE $MOULIN_NAME $MOULIN_TEXT $MOULIN_HASH" allowed; fi
E
links() { L=(); for ((i = $2; i < $3; i++)); do L+=("$i=link$1-$i=ulimit -s 8192; exec $B/moulin serve m$1-$i $1 hub - 'sh ../approve'"); done; }
Z=$(printf '0%.0s' {1..128}); hash() { $B/moulin show m$1-0 $1 | cut -d' ' -f10; }; mark() { $B/moulin show m$1-0 $1 | cut -d' ' -f11-; }
name() { $B/moulin report m$1-0 $1 | cut -d' ' -f12; }; put() { for d in m$1-*; do echo "$2" > $d/new; sync $d/new; flock $d/lock mv $d/new $d/allowed; sync $d; done; }
sha() { python3 -c "import hashlib; print(hashlib.sha3_512(open('$1', 'rb').read()).hexdigest())"; }
allow() { [ $($B/moulin report m$1-0 $1 | cut -d' ' -f22) = $(sha $1.text) ]; echo "test of sharing $1 $(name $1) $(sha $1.text)" > msg$1; put $1 "$PK $1 $(name $1) $(sha $1.text) $(sha msg$1)"; }
check() { [ $($B/moulin hash $1) = $PK ] && [ -s $3 ] && python3 - "$@" <<'E'
import sys
from cryptography.hazmat.primitives.asymmetric import mldsa
k, m, s = (open(f, 'rb').read() for f in sys.argv[1:4])
for i in range(0, len(s), 4627): mldsa.MLDSA87PublicKey.from_public_bytes(k[64:2656]).verify(s[i:i + 4627], m)
print(len(s) // 4627, 'signatures pass the stock verifier')
E
}
place 1 $T $F $O $N -; for d in m1-*; do cp 1.committee $d; done
for d in m1-*; do $B/moulin show $d 1; done | same
links 1 0 $N; for t in 1 2 3; do put 1 "keygen 1 0 - $(hash 1) $Z $Z $(mark 1)"; $B/coord keygen 1.committee key1 "${L[@]}" && break; [ -z "$(find m1-* -name '*.key')" ]; done; for d in m1-*; do $B/moulin report $d 1; done | same
PK=$($B/moulin report m1-0 1 | cut -d' ' -f14); allow 1; touch m1-$((N - 1))/slow; echo msg1 sig1 | $B/coord sign key1 - - - 1 "${L[@]}"; check key1 msg1 sig1
place 2 2 1 3 4 $PK; for d in m1-* m2-*; do cp [12].committee [12].text $d; done
for d in m2-*; do $B/moulin show $d 2; done | same; for d in m1-*; do [ "$($B/moulin show $d 2)" = "NO PARTY $($B/moulin show m2-0 2)" ]; done
put 1 "leave 1 2 $(name 1) $Z $(hash 2) $PK $(mark 2)"; put 2 "join 2 1 $(name 1) $(hash 2) $(hash 1) $PK $(mark 1)"
links 1 0 $M; P=("${L[@]}"); links 2 0 4; $B/coord reshare key1 2.committee key2 $M "${P[@]}" "${L[@]}"
put 1 none; for d in m2-*; do $B/moulin report $d 2; done | same; [ $($B/moulin report m2-0 2 | cut -d' ' -f14) = $PK ]
allow 2; $B/coord sign key2 msg2 sig2 0,3 1 "${L[@]}"; check key2 msg2 sig2
for d in m1-*; do $B/moulin retire $d 1 2 $($B/moulin report m2-0 2 | cut -d' ' -f12,16); done; echo "the old parties have retired"
