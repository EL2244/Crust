#!/bin/bash
# run.sh MATHLIB WORK [files|checks|faults|tests|times].. : the value proof with and without the child. With no step named, all five run.
# MATHLIB is a Lake project with Mathlib built, and WORK an empty directory. files must come first; tests and times need only what it leaves in WORK.
# PIN is a prefix for each timed command (default: taskset -c 0). LEAN_FLAGS=--skip-proofs compiles the same code faster.
set -e; here=$(cd "$(dirname "$0")"; pwd); code=$here/../../..; ML=$1; mkdir -p "$2"; cd "$2"; shift 2
T=$code/systems/proof-tower-machine-checks; L=$code/systems/tower-specification; P=$code/shared/wallet-proof; H=$L/circuits/history/bin
ulimit -s 1000000; export OMP_NUM_THREADS=1
# name, text, options of the compiler, blocks, words, options of the shape search
CIRCUITS="V0:V0:words=28:300:28:grind=15 V:V:blocks=2512:2512:34:grind=13 V16384:graded-V:blocks=3096:3096:34:grind=13
  S:S:blocks=2720:2720:28:id=10 inline64:inline64:words=28:2488:28:grind=15 inline96:inline96:words=30:3468:30:instances=13"
# reads, blocks and bits of the index for the circuits in wide shapes, which the verifier checks on field elements
WIDE="309:10496:14 412:13895:15 1545:51284:17 2060:68279:17 2876:95207:18 4120:136259:18"
for w in $WIDE; do IFS=: read k blocks bits <<< $w; CIRCUITS+=" inline$k:inline$k:words=30,lanes=0:$blocks:30:wide=1,instances=$bits,rounds=1"; READS+=" $k"; done
files() {
  python3 $T/build.py $ML tower $LEAN_FLAGS $T/History.lean $here/InlineReads.lean
  python3 $T/build.py $ML two $LEAN_FLAGS --unit sets/pruned-epoch-nonspend/two-sizes $here/TwoSizes.lean
  sh $L/circuits/make.sh . > make.log; bash $L/circuits/history/build.sh; bash $P/build.sh $PWD/wallet
  cargo build --release -q --manifest-path $L/Cargo.toml; $L/target/release/payments pay payments=16 > pay.log
  tower/bin/history id | head -1 > id
  for k in 64 96 $READS; do tower/bin/inlinereads text $k inline$k.txt; tower/bin/inlinereads witness $k pay/v.vars 16 inline$k.in; done
  {
    for c in $CIRCUITS; do
      IFS=: read name text option blocks words search <<< $c
      echo "== $name"; ./compile $text.txt $name ${option//,/ } | head -1
      python3 $P/shapes.py $blocks $words ${search//,/ } > $name.search; head -2 $name.search; awk 'NR == 1 { print $NF }' $name.search > $name.shape
      case $name in
        V) $H/history4096 $(cat id) inputs pay V.vars 16 V.in; inputs="pay/v.vars V.in" ;;
        V16384) $H/history16384 $(cat id) inputs pay V16384.vars 16 V16384.in; inputs="pay/v.vars V16384.in" ;;
        V0) inputs=pay/v.vars ;;
        S) inputs="pay/s.vars pay/s.sig:2" ;;
        *) inputs=$name.in ;;
      esac
      ./fill $name.wit $name.tab $inputs 2> /dev/null
      wallet/prove $name.circ $(cat $name.shape) $name.tab 8 $name.rec > /dev/null
      if [[ $search == wide* ]]; then
        wallet/emit $name.circ $(cat $name.shape) - $name.exp
        wallet/verify $name.circ $(cat $name.shape) $name.rec > $name.verdicts; tail -1 $name.verdicts | cut -d, -f1-2; grep -o '^accept\|^refuse' $name.verdicts | sort | uniq -c
      else
        wallet/emit $name.circ $(cat $name.shape) $name.prog $name.exp | cut -d, -f1-2
        wallet/check $name.prog $name.rec | cut -d' ' -f1 | sort | uniq -c
      fi
    done
  } > $here/proofs.out
}
checks() {
  {
    for k in 0 1 2; do $H/history4096 $(cat id) pay pay $k honest$k 2> /dev/null; done
    python3 -c "
import array
v = array.array('Q', open('honest0.values', 'rb').read())
for name, i in ('statement', 200), ('message', 256 * 40 + 168), ('column', 256 * 600 + 170), ('inverse', 256 + 193):
    v[i] ^= 1; open('changed-' + name, 'wb').write(v.tobytes()); v[i] ^= 1"
    echo "Lean's verifier of the history proof:"; tower/bin/history verify honest?.values changed-*
    for set in test std; do for name in S V4096 V16384; do
      file=$name; [ $name = V4096 ] && file=V
      two/bin/twosizes text $set $name again.txt; cmp -s again.txt ${file/V16384/graded-V}.txt && echo -n "same text; "
      two/bin/twosizes check $set $name $file.circ $file.exp $file.adv
    done; done
    for k in 64 96 $READS; do echo -n "inline$k "; tower/bin/inlinereads check $k inline$k.circ inline$k.exp inline$k.adv; done
    for k in 64 309; do for kind in LINEAR PRODUCTS; do
      cp inline$k.circ cut.circ; PYTHONPATH=$T python3 -c "from mutants import *; drop_row('cut.circ', single($kind), 0.5)"
      wallet/emit cut.circ $(cat inline$k.shape) - cut.exp
      echo -n "inline$k without one constraint (${kind,,}) "; tower/bin/inlinereads check $k cut.circ cut.exp inline$k.adv || true
    done; done
  } > $here/checks.out
}
faults() {
  for rows in 4096 16384; do
    name=V${rows/4096/}; echo "== $rows rows"; $H/history$rows $(cat id) faults pay $name.vars $name.wit 1
  done > $here/faults.out
}
parts() { echo honest retry cheats flips chi patched; case $1 in 309 | 1545) echo masks ranks decoder ;; esac; }
tests() {
  for k in $READS; do for part in $(parts $k) rounds; do
    echo "wallet/test inline$k.circ $(cat inline$k.shape) inline$k.tab - $part > inline$k.$part 2> /dev/null"
  done; done | tac | xargs -d '\n' -n 1 -P ${JOBS:-8} sh -c
  for k in $READS; do
    name=inline$k; echo "== $k reads"
    for part in $(parts $k); do cat $name.$part; done
    [ "$(head -1 $name.rounds)" = "$(tail -1 $name.search)" ] && echo "the verifier grinds each round as shapes.py says"
    for p in prove prove-threads prove-avx2 prove-sse; do wallet/$p $name.circ $(cat $name.shape) $name.tab 1 $name.$p > /dev/null; sha256sum < $name.$p; done | sort | uniq -c |
      awk '{ print $1 " builds give the same record" }'
  done > $here/tests.out
}
times() {
  bash $P/build.sh $PWD/wallet
  {
    echo "processor:$(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2); one core; $(g++ --version | head -1)"
    echo "circuit prover bytes least median    (ms)"
    for c in $CIRCUITS; do for prover in prove prove-avx2 prove-sse; do
      name=${c%%:*}; runs=21; [[ $c != *wide* ]] || runs=5
      ${PIN:-taskset -c 0} wallet/$prover $name.circ $(cat $name.shape) $name.tab $runs /dev/null | tail -1 | tr -d ',;' | awk -v h="$name $prover" '{ print h, $2, $10, $12 }'
    done; done
    echo "circuit, peak memory of the prover (MB), median time of the verifier on field elements (ms)"
    for name in V $(printf 'inline%s ' $READS); do
      peak=$(/usr/bin/time -f %M wallet/prove $name.circ $(cat $name.shape) $name.tab 5 $name.rec 2>&1 > /dev/null)
      echo "$name $((peak / 1000)) $(${PIN:-taskset -c 0} wallet/verify $name.circ $(cat $name.shape) $name.rec | awk 'END { print $NF }')"
    done
  } > ${TIMES:-$here/times.out}
}
for step in ${@:-files checks faults tests times}; do $step; done
