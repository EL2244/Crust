#!/bin/bash
# run.sh MATHLIB WORK [STEP ..] : builds the circuit files and the host in WORK, and writes the .out files of circuits/ and host/
set -e; H=$(cd "$(dirname "$0")"; pwd); C=$H/../..; T=$C/systems/tower-specification; M=$C/systems/proof-tower-machine-checks
L=$(realpath $1); mkdir -p $2; cd "$2"; shift 2; export JOBS=${JOBS:-$(nproc)}; ulimit -s 1000000
three=lean3/bin/three; two=lean2/bin/two
image() { DRIVER=$1 python3 $H/circuits/image.py $H/circuits/$2.txt $3 ${4:-$2} | grep -v "^section\| ok$"; }
for step in ${@:-build images tests controls blocks host baseline}; do case $step in images|tests|controls|blocks) [ -x $three ] && [ -x $two ] && [ -x $H/host/bin/host ] && [ -x $H/circuits/bin/compile ] || { echo "run.sh: run the build step first" >&2; exit 1; };; esac; case $step in
  build) python3 $M/build.py $L lean3 $PROOFS --unit keys/hash-key-blinding $H/circuits/Three.lean
    mkdir -p lean2; [ -e lean2/libmathlib.a ] || cp lean3/libmathlib.a lean2; python3 $M/build.py $L lean2 $PROOFS --unit keys/hash-key-blinding/two-level $H/circuits/Two.lean $C/short-proofs/graded-tower-seal/proofs/lean/GradedParts.lean
    bash $M/image/tools.sh; bash $T/proofs/build.sh; bash $H/circuits/build.sh; bash $H/host/build.sh; sh $T/circuits/make.sh circuits > /dev/null
    for x in V W; do mkdir -p graded-$x; for e in circ adv wit vars; do cp circuits/graded-$x.$e graded-$x/V.$e; done; done;;
  images) { echo "== three"; image $three three circuits; echo "== two"; image $two two graded-W; echo "== three-bound"; BOUND=1 image $two three-bound graded-V
    echo "== direct"; image $two direct graded-W; for r in 3 4; do echo "== three, $r key proofs"; R=$r image $three three circuits three$r; done; } > $H/circuits/images.out;;
  tests) $three test 2 three/image three > t.1 & $two seal 2 two/image two > t.2 & $two tower 2 three-bound/image three-bound > t.3 & $two direct 2 direct/image direct > t.4 &
    for r in 3 4; do $three test $r three$r/image three$r checkE exact wires formats link.c{2,3,4,5} row.{agree,layout} {link,row}.idle{1,2} > t.$((r + 2)) & done
    wait; cat t.[1-6] > $H/circuits/tests.out;;
  controls) python3 $H/circuits/controls.py $three circuits controls > $H/circuits/controls.out;;
  blocks) $H/host/bin/plans three.pay > /dev/null; $H/host/bin/plans-graded bound.pay payments=256 bind=$($H/host/bin/rowtool format two/row) > /dev/null
    { echo "== three"; python3 $H/host/block.py three circuits 2 three.pay three.run
      for x in "two W" "three-bound V"; do set -- $x; echo "== $1"; BIND=1 ROWS=16384 python3 $H/host/block.py $1 graded-$2 2 bound.pay $1.run; done
      for r in 3 4; do echo "== three, $r key proofs"; $H/host/bin/plans pay$r payments=16 signers=$r shared=2 > /dev/null; $H/host/bin/host run three$r $r pay$r/plans S$r.rec | head -1
        $C/shared/wallet-proof/bin/check three$r/S.prog S$r.rec | cut -d' ' -f1 | uniq -c; done
      echo "== direct"; python3 $H/host/direct.py direct 16 direct; for x in rec forged; do $C/shared/wallet-proof/bin/check direct/S.prog direct.$x | cut -d' ' -f1 | uniq -c; done
      echo "spend proof with 34 more calls: $(python3 $C/shared/wallet-proof/shapes.py 2546 34 grind=13)"
      for r in 3 4; do echo "== baseline, $r signatures"; $three signatures $r S.txt; b=$($H/circuits/bin/compile S.txt S | head -1); echo $b
        python3 $C/shared/wallet-proof/shapes.py $(echo $b | cut -d' ' -f3) 28 id=10 wide=1; done; } > $H/host/blocks.out;;
  host) python3 $H/host/test_row.py > $H/host/test_row.out
    for x in "plans 0 three" "plans-graded 1 two"; do set -- $x
      for n in 1 6; do $H/host/bin/$1 s$n payments=2 shared=2 outputs=$n $([ $2 = 0 ] || echo bind=$($H/host/bin/rowtool format two/row)) > /dev/null; done
      cat s1/plans s6/plans > plans; echo "== $3"; env $([ $2 = 0 ] || echo BIND=1) $H/host/bin/host sessions $3 2 plans; done > $H/host/sessions.out;;
  baseline) python3 $M/image/compile.py $M/image/main.txt circuits baseline > /dev/null; $T/target/release/payments baseline.pay payments=1024 > /dev/null
    bash $T/proofs/wallets.sh circuits baseline baseline.pay 1024 baseline.rec $JOBS 2> /dev/null
    python3 $T/proofs/blocks.py baseline baseline.pay baseline.rec baseline.run 1 > /dev/null
    for x in "baseline statement.1024 batch.0" "three statement batch.cells"; do set -- $x
      for i in $(seq 24); do FRESH=$i $C/short-proofs/short-tower-block/bin/block-proof prove $1/image $1.run/$2 /dev/null $1.run/$3; done |
        awk -v n=$1 '{ s += $9; if (!l || $9 < l) l = $9; if ($9 > m) m = $9 } END { print n ": bytes of 24 block proofs for 1,024 groups: least", l, "mean", int(s / NR), "most", m }'
    done > $H/host/block_sizes.out;;
  times) bash $H/host/times.sh . > $H/host/times.out;;
esac; done
