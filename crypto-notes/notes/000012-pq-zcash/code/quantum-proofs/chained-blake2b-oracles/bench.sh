#!/bin/bash
# bash bench.sh build; for i in 1 2 3 4 5; do bash bench.sh run; done > bench_runs.out; python3 summary.py < bench_runs.out > bench.out
# bench.sh build|run [reps] : builds every wallet prover on both oracles, then times them one after another on one core (PIN: the command that pins them). Times in ms, a try in ns, memory in MB
cd "$(dirname "$0")"; H=$PWD; C=$H/../..; O=$H/build; mkdir -p $O; ulimit -s 262144
BW="-march=x86-64-v4 -mpclmul -mprefer-vector-width=512"; A2="-march=x86-64-v3 -mpclmul -DA2"
base(){ # NAME K FLAGS INSTANCE.. : the six-round prover
  local n=$1 k=$2 x=$3 P=$C/systems/flat-ledger-theorems/payment-proof; shift 3; python3 $P/instance.py $k $O/$n "$@" || exit 1
  for f in 0 1; do export BLAKE2B_CHAIN=$f; SOURCE=$H/bench.cpp OUTPUT=$O/$n-gfni-$f sh $P/build.sh bench $k "$x" || exit 1
    [ ! $PORT ] || for a in avx512bw avx2; do DIR=$O/port-base/$a ARCH=$([ $a = avx2 ] && echo $A2 || echo $BW) SOURCE=$H/bench.cpp OUTPUT=$O/$n-$a-$f sh $P/build.sh bench $k "$x" || exit 1; done; done; }
W(){ # NAME K key|pins
  for f in 0 1; do (export BLAKE2B_CHAIN=$f; cd "$C/quantum-proofs/quantum-ledger-reductions-set/toy-build" || exit; . ./config.sh $3; cd "$OUT" || exit; $PY ../chain/params.py . > /dev/null || exit 1; $PY $P/instance.py $2 $O/$1-$f 6 || exit 1
    pay $P $O/$1-gfni-$f $2 -I. $H/bench.cpp circuit.cpp || exit 1
    [ ! $PORT ] || for a in avx512bw avx2; do ARCH=$([ $a = avx2 ] && echo $A2 || echo $BW); pay $O/port-W/$a $O/$1-$a-$f $2 -I. $H/bench.cpp circuit.cpp || exit 1; done) || exit 1; done; }
A(){ # NAME K LIVE CONFIG.. : LIVE tops in each epoch tree
  local n=$1 k=$2 l=$3; shift 3; for f in 0 1; do (export BLAKE2B_CHAIN=$f; cd "$C/short-proofs/shorter-proofs-priced/payment-build" || exit; . ./config.sh "$@"; LIVE=$l $PY $TOP/instance.py $k $O/$n-$f 5 || exit 1; OUT=$O; pay $n-gfni-$f $k -I. $H/bench.cpp circuit.cpp || exit 1) || exit 1; done; }
case $1 in
build) for s in "base systems/flat-ledger-theorems/payment-proof ." "W quantum-proofs/quantum-ledger-reductions-set/toy-build payment"; do set -- $s; mkdir -p $O/port-$1; (cd "$O/port-$1" || exit; python3 $C/shared/tower-kernels/portable/port.py $C/$2/$3 $C/$2/portable) || exit 1; done
  { for k in 128 256 512; do echo "PORT=1 base base-$k $k '' 5 $k 1 1 1 0 40"; echo "PORT=1 W W-$k $k key"; echo "PORT=1 base middle-$k $k -DMIDDLE 5 $k 1 1 1 0 40"; echo "A A-$k $k 38 A stock 8"; done
    echo "base base-four-inputs-512 512 -DNIN=4 5 512 1 1 1 1 1 0 40 7 90"; for k in 128 256; do echo "ALG=SLH-DSA-SHA2-128f base base-sha2-$k $k -DSHA2 5 $k 1 1 1 0 40"; done
    echo "W W-pins-256 256 pins"; echo "A A-full-tables-256 256 342 A stock 8"; echo "A A-tape-256 256 38 A stock 8 tape"; echo "A A-S0-256 256 38 A S0 4"; echo "A A-S0-wide-256 256 38 A S0 4 wide"; } > $O/jobs
  export H C O BW A2; export -f base W A; xargs -d '\n' -P ${JOBS:-8} -n 1 bash -c < $O/jobs || exit 1;;
run) [ -x $O/base-128-gfni-0 ] || { echo "run bash bench.sh build first" >&2; exit 1; }; grep -m1 'model name' /proc/cpuinfo; for b in $(cd "$O" || exit; ls ${ONLY}*-[01] | sort -V); do n=${b%-*-*}; f=${b##*-}; i=$O/$n-$f; [ -f $i.stm ] || i=$O/$n
    echo "$n $(echo $b | rev | cut -d- -f2 | rev) $([ $f = 1 ] && echo chain || echo BLAKE3) $(${PIN:-taskset -c 0} $O/$b ${2:-21} $i.stm $i.wit)"; done;;
esac
