# . config.sh base|middle key|pins narrow|wide : flags and the build folder OUT. narrow: digests of 52 bytes and commitments of 57; wide: 59 and 60
SX=$(cd "$(dirname "${BASH_SOURCE[0]}")"; pwd); C=$SX/../../..; TK=$C/shared/tower-kernels; FO=$C/shared/flat-oracles; TW=$C/quantum-proofs/quantum-ledger-reductions-set/toy-build
FB=$([ "${BLAKE2B_CHAIN:-0}" = 0 ] || echo -DBLAKE2B_CHAIN); OUT=$SX/build/$1-$2-$3${FB:+-b}; P=$OUT/proof R=$OUT/records; M=$([ $1 = middle ] && echo -DMIDDLE)
RT=$([ $2 = key ] && echo 1 || echo 2); KR=$((2-RT)) LK=0 NS=1; if [ $3 = wide ]; then WD=59 OM=60; else WD=52 OM=57; fi; MU=$OUT/mu.bin; export RT KR LK NS WD OM MU
python3 $SX/assemble.py $OUT || exit 1; cd "$OUT" || exit 1; python3 $TW/chain/params.py . > /dev/null || exit 1; ulimit -s 262144; export OMP_STACKSIZE=64M
FL="-DRT=$RT -DWD=$WD -DOM=$OM -DLK=$LK -DKR=$KR $M $FB"; RF="-DROUTE=$RT -DC_WD=$WD -DC_OM=$OM -DC_LK=$LK -DC_KR=$KR $M"
SRC=$( (export LC_ALL=C; echo $FL; cat $TK/*.h $FO/*.h $P/*.h $P/prover.cpp $P/circuit.cpp | g++ -fpreprocessed -dD -E -P -w -xc++ -) | sha256sum | cut -c1-64)
# pay OUTPUT K "FLAGS" SOURCES..
pay(){ local o=$1 k=$2 x=$3; shift 3; (cd "$P" || exit; g++ -I$TK -I$FO -std=c++17 -O2 -march=native -mprefer-vector-width=512 -fno-strict-aliasing -fno-aggressive-loop-optimizations -mno-vzeroupper -w $FL -DKS=$k -DBLD=\"$(echo $SRC $k $x | sha256sum | cut -c1-32)\" -DSRC=\"$SRC\" $x "$@" -o $o || exit 1) || exit 1; }
