#!/bin/bash
# bash count.sh > count.out, after bash ../toy-build/build.sh key
# Counts the operations of the wallet provers, of Check, of a validator's share and of ML-KEM-768. The speed of the permutation goes to stderr.
set -e; H=$(cd "$(dirname "$0")"; pwd); cd "$H/../toy-build"; . ./config.sh key; W=$OUT/count; mkdir -p $W; SIX=$H/../../../systems/flat-ledger-theorems/payment-proof
ARCH="-march=icelake-server -mprefer-vector-width=512"   # a fixed target, so that the counts do not depend on the machine
S="-S -mstringop-strategy=libcall -fno-asynchronous-unwind-tables"
# count NAME FOLDER K INSTANCE FLAGS : compiles to assembly, adds the counters, links and runs
count(){ local X="g++ -I$TK -I$TK/../flat-oracles -I$2 -I$H $CF $ARCH $5 -mno-vzeroupper -fno-exceptions -DKS=$3 -DBLD=\"00000000000000000000000000000000\" -DSRC=\"$SRC\" $S"
  $X $H/count_wallet.cpp -o $W/a.s; $X $2/circuit.cpp -o $W/b.s; for f in a b; do $PY $H/opcount.py $W/$f.s $W/$f.n.s; done; g++ $W/a.n.s $W/b.n.s -o $W/wallet; $W/wallet "$1" $4.stm $4.wit; }
for k in 128 256 512; do count W $P $k $OUT/d/k$k "$FL -DNIN=2"; done
count "W on the BLAKE2b chain" $P 512 $OUT/d/k512 "$FL -DNIN=2 -DBLAKE2B_CHAIN"
for k in 128 256 512; do (cd "$SIX"; $PY instance.py $k $W/k$k 5 $k 1 1 1 0 40 > /dev/null); count base $SIX $k $W/k$k -DSIX_ROUNDS; count middle $SIX $k $W/k$k "-DSIX_ROUNDS -DMIDDLE"; done
(cd "$SIX"; $PY instance.py 512 $W/four 5 512 1 1 1 1 1 0 40 7 90 > /dev/null); count "base with four inputs" $SIX 512 $W/four "-DSIX_ROUNDS -DNIN=4"
edits() { s=$1; shift; for e; do sed -e "$e" $s | cmp -s - $s && { printf '%s: no match for %s\n' $s "$e" >&2; exit 1; }; set -- "$@" -e "$e"; shift; done; sed "$@" $s || exit 1; }   # sed, and each edit must take
edits $H/../../../delivery/trial-decapsulation/mlkem_plain.c 's/KK 4/KK 3/' 's/DU 11/DU 10/' 's/DV 5/DV 4/' > $W/mlkem768.c
gcc -I$W -I$H -O2 -w -march=x86-64-v2 $S $H/count_kem.c -o $W/kem.s; $PY $H/opcount.py $W/kem.s $W/kem.n.s; gcc $W/kem.n.s -o $W/kem; $W/kem
