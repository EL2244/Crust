#!/bin/bash
# run.sh size|rows|proof|model "K.." SET SIGNER MU [tape] [wide] [long] ; K = eras. Needs g++ with AVX-512, GFNI, VBMI, VPCLMUL; Python with blake3, pycryptodome; OPENSSL = a program with SLH-DSA
cd "$(dirname "$0")"; part=$1; KL=$2; shift 2; echo "== $part $*"; . ./config.sh "$@"
keep(){ grep -oE '^K .*|^prove . .*|^forcing.*|fold = definition .|differs on .|routes to W equal .|^(packed )?wire .*|^fast.*' | sed 's/; init.*//; s/ unpack [^,]*,//'; }
small(){ unset LIVE; inst 64 a 1; inst 64 b 2 40 0 1 0 41 0; inst 64 c 3 0 1 0 0 0 0; inst 64 e 4 63 0 0 1 0 62; }
case $part in
size) for k in $KL; do inst $k k$k 5; pay demo $k "" demo.cpp circuit.cpp || exit 1; ./demo 1 k$k.stm k$k.wit | keep; done;;
rows) small; for t in fill flips idle; do pay $t 64 "" test_$t.cpp || exit 1; done; ./fill a b c e; ./idle; for x in a b c e; do ./flips $x 10 1; done
  for k in $KL; do pay census $k "" test_census.cpp || exit 1; ./census; done
  [ $RO = 1 ] && { pay tape 64 "" test_tape.cpp || exit 1; ./tape a; }; [ $SG = 2 ] && { pay pooled 64 "" test_pooled.cpp || exit 1; ./pooled; };;
proof) small; pay proof 64 "$QUICK4" test_proof.cpp circuit.cpp || exit 1; ./proof 1 a.stm a.wit 1000; ./proof 2 b.stm b.wit 8; FALSE_A=1 inst 64 f 6; ./proof 16 f.stm f.wit; ./proof 12 c.stm c.wit
  pay modulus 64 "$QUICK4" test_modulus.cpp circuit.cpp || exit 1; ./modulus a 1; echo random tables; pay random 64 "$QUICK4" demo.cpp random_tables.cpp || exit 1; ./random 1 | keep;;
model) unset LIVE; pay librows.so 64 "-fPIC -shared" rowlib.cpp || exit 1; $PY ../checks/compare.py 1;;
esac; true
