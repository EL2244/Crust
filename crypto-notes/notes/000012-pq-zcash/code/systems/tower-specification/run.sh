#!/bin/bash
# run.sh [part..] : rewrites the .out files of the parts tests, attacks, payments, compare, chains and blocks. SCRATCH is a folder for large files.
# compare builds with ../proof-tower-machine-checks/build.py, from MATHLIB (the note's folder lean) into LEAN_OUT, with LEAN_FLAGS.
# chains and blocks need the provers and the files of proofs/shared.sh; IMAGE and CIRCUITS name other files, as tower.sh takes them.
set -e; cd "$(dirname "$0")"; S=${SCRATCH:-data}; B=target/release; mkdir -p "$S"
export IMAGE=${IMAGE:-$PWD/proofs/work/files} CIRCUITS=${CIRCUITS:-$PWD/proofs/work/circuits}
MATHLIB=${MATHLIB:-../../../lean}; LEAN_OUT=${LEAN_OUT:-$S/lean}
cargo build --release -q
for part in ${@:-tests attacks payments compare chains blocks}; do case $part in
tests) $B/tests > tests.out;;
attacks) $B/attacks > attacks.out;;
payments) $B/payments "$S/payments" > payments.out;;
compare)
  $B/payments "$S/vectors" payments=16 epochs=3 offset=600 filler=60 > /dev/null
  $B/vectors "$S/vectors"
  python3 ../proof-tower-machine-checks/build.py "$MATHLIB" "$LEAN_OUT" $LEAN_FLAGS lean/Compare.lean > /dev/null
  "$LEAN_OUT/bin/compare" "$S/vectors" > compare.out;;
chains)
  $B/chain epochs=1017 full=1 script=tower.sh scratch="$S/ten" > chain_10_years.out & ten=$!
  $B/chain epochs=1336 old=3 full=1 script=tower.sh scratch="$S/thirteen" > chain_13_years.out
  wait $ten;;
blocks) # bytes of blocks of 75 and 910 payments, and the relay rule
  for n in 75 910; do
    d="$S/block$n"
    $B/payments "$d" payments=$n > /dev/null
    bash proofs/wallets.sh "$CIRCUITS" "$IMAGE" "$d" $n "$d/pairs" > /dev/null
    sh tower.sh block "$d"; cp "$d/proof.out" "$d/proof"; sh tower.sh verify "$d"
    p=$(stat -c %s "$d/proof"); b=$(($(stat -c %s "$d/block") + 1 + p))
    echo "$n payments: wallet proofs $(($(stat -c %s "$d/pairs") / n)) bytes each, salt and block proof $p bytes, block $b bytes, $((b / n)) a payment"
    proofs/bin/relay "$IMAGE" "$d/pairs"
  done > blocks.out;;
*) echo "unknown part $part" >&2; exit 2;;
esac; done
