# run.sh build|model|mutants|proofs|attacks|sha|middle|block : build, then model; the stages write the .out files (NAME-chain.out under BLAKE2B_CHAIN=1; build again after a change of oracle)
export LC_ALL=C
cd "$(dirname "$0")"; P=python3; L=../payment-proof/build; ulimit -s 262144; S=$([ "${BLAKE2B_CHAIN:-0}" = 0 ] || echo -chain); export TABLES=$L/dump64; G="-DGS=4,4,4,4,4,4 -DTEST"
[ "$1" = build ] || [ -f build/libprim.so ] || { echo "run run.sh build first" >&2; exit 1; }
par(){ o=$1; shift; for k in 0 1 2 3; do "$@" $k 4 > build/$o.$k & done; wait; cat build/$o.? > $o; rm build/"$o".?; }
each(){ o=$1; f=$2; shift 2; for x in "$@"; do $f $x > build/$o.$x & done; wait; for x in "$@"; do cat build/$o.$x; rm "build/$o.$x"; done > $o; }
pick(){ mkdir -p $2; for f in $(ls $1/*.stm | awk 'NR%5==0' | head -10); do cp ${f%stm}* $2; done; }
case $1 in
build) mkdir -p build; gcc -O2 -shared -fPIC prim.c -o build/libprim.so $(pkg-config --cflags --libs libcrypto) || exit 1; p=; b(){ sh ../payment-proof/build.sh "$@" & p="$p $!"; }
  b lib 64; b lib 64 -DTEST t; b lib 64 "$G" q; b rows 64; b dump 64; b lib 64 -DSHA2 s; b dump 64 -DSHA2 s; for i in $p; do wait $i || exit 1; done;;
model) rm -rf build/neg; mkdir build/neg; DUMP=build/neg par attacks$S.out $P attacks.py; ROWS=$L/librows64.so par attacks-rows$S.out $P attacks.py; $P flood.py > flood$S.out
  w(){ ROWS=$L/librows64.so $P walk.py $1 1010 .5; }; each walk-rows$S.out w 81 82 83 84;;
mutants) m(){ a="32 330"; case $1 in hold|inblk) a="31 330";; plate) a="32 500";; esac # a random walk does not always reach the case that a rule guards; for these three rules the seed or length is chosen so that it does
  echo $1 $(OFF=$1 $P walk.py $a 1 | grep -o 'FAULTS [^}]*}'); }; each walk-mutants$S.out m file first hold inblk last life plate sdet sort test0 test1;;
proofs) rm -rf build/ex build/good build/bad; mkdir build/ex build/bad; PAY=$L/libpay64.so $P walk.py 91 1010 .08 build/ex > walk-proofs$S.out; $P test_abi.py $L/libpay64.so build/ex > test_abi$S.out
  export PAY=$L/libpay64q.so; par false-witnesses$S.out $P real.py neg build/neg -
  pick build/ex build/good; $P real.py cut build/good - 0 3 > out-of-range$S.out; PAY=$L/libpay64t.so $P real.py bad build/good build/bad 0 1
  unset PAY; par checker-good$S.out $P real.py two build/good -; par checker-bad$S.out $P real.py two build/bad -;;
attacks) $TABLES $(ls build/neg/*.stm | head -1) build/t.txt f > build/families.txt; PAY=$L/libpay64q.so FAMS=build/families.txt par attacks-proofs$S.out $P attacks.py;;
middle) sh ../payment-proof/build.sh lib 64 -DMIDDLE m || exit 1; rm -rf build/exm; mkdir build/exm; PAY=$L/libpay64m.so $P walk.py 91 400 .08 build/exm > walk-middle$S.out;;
block) sh ../../../shared/keccak-block-proof/build.sh base build/block || exit 1; build/block/program 15 build/block/program.bin > /dev/null; sh ../payment-proof/build.sh tables 64 || exit 1; $L/tables64 build/block/tables > /dev/null
  PAY=$L/libpay64t.so BLOCK=build/block ENTRY=base-16,base-32,base-64 $P walk.py 91 200 .1 > walk-block$S.out;;
sha) export ALG=SLH-DSA-SHA2-128f TABLES=${TABLES}s; rm -rf build/exs build/goods; mkdir build/exs; PAY=$L/libpay64s.so $P walk.py 23 500 .12 build/exs > walk-sha$S.out
  pick build/exs build/goods; par checker-sha$S.out $P real.py two build/goods -;;
esac
