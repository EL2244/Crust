#!/bin/bash
# releases.sh base|middle|w|pins|a|a-s0|SHAPE-WORD-WIDTH K N OUT : N distinct payments, proved by the set's wallet prover; writes OUT/tables, OUT/records (Rec | body) and OUT/records.in, and for set A OUT/records.tops
# SHAPE-WORD-WIDTH: base or middle, key or pins, narrow or wide (the six-round proof on set W's circuits)
# BLAKE2B_CHAIN=1 takes the oracles as BLAKE2b chains; JOBS: processes; TOPS: tops in each epoch tree of set A
H=$(cd "$(dirname "$0")"; pwd); C=$H/../..; S=$1 K=$2 N=$3; mkdir -p $4/d; O=$(cd "$4" && pwd); J=${JOBS:-4}; ulimit -s 262144; export FORM=1
L="-fPIC -shared -fvisibility=hidden"; G="-O2 -w -march=native -mprefer-vector-width=512 -fno-strict-aliasing -fopenmp -I$C/shared/flat-oracles $([ "${BLAKE2B_CHAIN:-0}" = 0 ] || echo -DBLAKE2B_CHAIN)"
case $S in
base|middle) P=$C/systems/flat-ledger-theorems/payment-proof R=$P/../block-proof X=$([ $S = middle ] && echo -DMIDDLE) SET=0; sh $P/build.sh lib $K "$X -DTEST" r$$; sh $P/build.sh tables $K "$X" r$$; mv "$P/build/libpay${K}r$$.so" "$O/libpay.so"; $P/build/tables${K}r$$ $O/tables; rm "$P/build/tables${K}r$$";;
w|pins) cd "$C/quantum-proofs/quantum-ledger-reductions-set/toy-build" || exit; . ./config.sh $([ $S = w ] && echo key || echo pins); R=$TOP/records X="$RF -DPAY" SET=1; cd "$OUT" || exit; $PY ../chain/params.py . > /dev/null
  pay $P $O/libpay.so $K "$L" prover.cpp circuit.cpp; pay $P $O/dump $K "" tables.cpp circuit.cpp; PID=pid.bin $O/dump $O/tables;;
a|a-s0) cd "$C/short-proofs/shorter-proofs-priced/payment-build" || exit; . ./config.sh A $([ $S = a ] && echo stock 8 || echo S0 4); P=$TOP R=$TOP/records X="-DC_OM=$OM -DMU=$MU8 -idirafter $C/quantum-proofs/quantum-ledger-reductions-set/toy-build/records" SET=2 OUT=$O; export LIVE=${TOPS:-$LIVE}
  pay libpay.so $K "$L" prover.cpp circuit.cpp; pay dump $K "" tables.cpp circuit.cpp; PID=pid.bin $O/dump $O/tables;;
*-*-*) . $C/quantum-proofs/quantum-ledger-reductions-segments/six-round/config.sh ${S//-/ }; X="$RF -DPAY" SET=1 IN=$TW/payment
  pay $O/libpay.so $K "$L" prover.cpp circuit.cpp; pay $O/dump $K "" tables.cpp circuit.cpp; PID=pid.bin $O/dump $O/tables;;
esac > /dev/null
gcc $G $X -DSET=$SET -I$P $H/release.c $O/libpay.so -o $O/release; gcc $G $X -O3 -I$R -c $R/words.c -o $O/words.o; g++ -std=gnu++17 -fpermissive $G $X -I$R -I$P $R/make_records.cpp $O/words.o $O/libpay.so -o $O/make_records
seq $N | xargs -P $J -I@ sh -c "python3 ${IN:-$P}/instance.py $K $O/d/@ @ $K \$((@%4==0)) 1 1 \$((@*7%$K)) \$((@*29%$K))"
ls $O/d/*.wit | sed 's/.wit//' | xargs -P $J -n $(((N+J-1)/J)) $O/release | awk '{n+=$1; b+=$3} END{print n " proved, " b " bad"}'; $O/make_records $O/tables $O/d $O/records || exit 1; [ $KEEP ] || rm -r "${O:?}/d"
