#!/bin/bash
# usage: Test/Potluck/run.sh [python] [rust] [static] [attacks] [probes] [reductions] [mpc]      (default: all; see TESTS.md)
# RUST is the folder of the Rust implementation, which is copied and not changed. OUT is the build folder.
set -eo pipefail; ulimit -s unlimited; export LEAN_ABORT_ON_PANIC=1 PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")/../.."; T=Test/Potluck; OUT=${OUT:-$PWD/.lake/test}; RUST=${RUST:-../potluck/rust}; mkdir -p "$OUT"
Q=\"$OUT\" # for xargs

part_python() {
  python3 $T/build.py "$OUT" vectors
  python3 $T/python_vectors.py "$OUT"
  "$OUT/vectors" sign "$OUT/python.json"
}
part_rust() {
  python3 $T/build.py "$OUT" vectors
  python3 $T/rust_vectors.py "$OUT" "$RUST"
  "$OUT/vectors" tables "$OUT/tables.json"
  "$OUT/vectors" sign "$OUT/rust.json"
}
part_static() {
  python3 $T/build.py "$OUT" static
  mkdir -p "$OUT/rust/crates/tf-threshold/examples"; cp -R "$RUST/." "$OUT/rust"
  cp $T/dump_sketch.rs "$OUT/rust/crates/tf-threshold/examples"
  (cd "$OUT/rust"; cargo run -q --release -p tf-threshold --example dump_sketch) > "$OUT/sketch.txt"
  [ "$(wc -l < "$OUT/sketch.txt")" -eq 6 ]
  "$OUT/static" vectors "$OUT/sketch.txt"
  "$OUT/static" games
  "$OUT/static" probes
}
real() { "$OUT/attacks" "$@"; }
mutated() { MUTANT=$1 "$OUT/attacks-mutated" "${@:2}"; }
attack() { for m in "${@:2}"; do mutated $m $1 wins 0 1 2; done; real $1 loses 0 1 2; }
probe() { real $1 wins 0; for m in "${@:2}"; do mutated $m $1 loses 0; done; }
part_attacks() {
  python3 $T/build.py "$OUT" attacks attacks-mutated
  attack reuse singleUse; real reuseIsValid wins 0
  attack otherMessage mac macMu
  attack otherA macA
  attack oneVote masks
  attack twoQuorums maskQ
  attack twoSessions maskSid
  attack extrapolate-norecords maskMu
  attack split maskMu
  attack shiftKey keyCheck
  attack readCheck omega
  attack transplant mu
}
part_probes() {
  python3 $T/build.py "$OUT" attacks attacks-mutated
  real honestIsValid wins 0
  for name in replay replayTwice replayWithJunk keyAfterAll late secondDigest ownerSignsSame ownerSignsSameOne; do real $name loses 0; done
  for name in secondDigest-norecords ownerSignsOther ownerSignsSameTwo; do real $name wins 0; done
  mutated off keyAfterOthers wins 0; mutated off lateIsValid wins 0   # with no switch on, the copy behaves as the game
  probe keyAfterOne anyMember useNoVotes
  probe keyAfterSplit anyMember useCountsVotes
  probe keyAfterTwoQuorums anyQ
  probe keyAfterTwoSessions anySid
  probe keyAfterOthers anyMessage anyMember useNoVotes useCountsVotes useIgnoresSid
  probe keyAfterRetry countRequests
  probe lateIsValid seeds pairKeys
  probe ownCoins coins
  probe ownShare shares
  probe checkValues checkValue
  probe ownA givenA
}
part_reductions() {
  python3 $T/build.py "$OUT" attacks static
  {
    echo "$Q/static reductions"
    for name in simulatedHonestIsValid simulatedLateIsValid keyAfterSplit keyAfterRetry reuse thief collide; do
      echo "$Q/attacks reduction $name"
    done
  } | xargs -L 1 -P "${JOBS:-4}" env
}
part_mpc() {
  python3 $T/build.py "$OUT" party game
  {
    for case in a b c d callers late ctr; do echo "$Q/game $case"; done
    echo "$Q/party honest right"
    for c in 0 1 2; do
      echo "CHEAT=$c $Q/party plain right"
      for bit in 135,0 135,2 135,5 135,70 5,1 5,4 20608,300 256,5 640,5 384,3; do echo "CHEAT=$c,$bit $Q/party plain stops"; done
      for name in equivocate share; do echo "CHEAT=$c $Q/party $name stops"; done
      echo "CHEAT=$c,135,5 $Q/party fixup stops"
      echo "CHEAT=$c,135,70 $Q/party early stops"; echo "MUTANT=pad CHEAT=$c,135,70 $Q/party early wrong"
    done
    echo "MUTANT=eq CHEAT=0,135,5 $Q/party plain wrong"; echo "MUTANT=H CHEAT=0 $Q/party equivocate wrong"
    echo "MUTANT=tag CHEAT=0 $Q/party share wrong"; echo "MUTANT=line CHEAT=0,135,5 $Q/party fixup wrong"
  } | xargs -L 1 -P "${JOBS:-4}" env
}
[ $# = 0 ] && set -- python rust static attacks probes reductions mpc
for part in "$@"; do "part_$part"; echo "passed: $part"; done
