# . ./config.sh [key|pins] : parameters, compiler flags, the build folder OUT, and SRC, a SHA-256 hash of the flags and sources, which enters the proof's type
# RT 1 searched key, 2 pins; WD, OM bytes of digests and of cm; LK long signer keys (sw holds kd); KR key read; NS seed memos; TQ points, SWD stratum width, MM degree of the multipliers; BLAKE2B_CHAIN=1 takes the oracles as BLAKE2b chains
FORM=${1:-key}; TOP=$PWD; FB=$([ "${BLAKE2B_CHAIN:-0}" = 0 ] || echo -DBLAKE2B_CHAIN); OUT=$TOP/build-$FORM${FB:+-b}; FO=$TOP/../../../shared/flat-oracles; P=$TOP/payment; TK=$TOP/../../../shared/tower-kernels; PY=${PY:-python3}
if [ $FORM = key ]; then RT=1 LK=${LK:-1} KR=${KR:-1}; else RT=2 LK=0 KR=0; fi
WD=${WD:-59} OM=${OM:-60} NS=${NS:-1} TQ=${TQ:-62} SWD=${SWD:-1024} MM=${MM:-1679} MU=$OUT/mu.bin; export OUT RT WD OM LK KR NS TQ SWD MM MU
FL="-DRT=$RT -DWD=$WD -DOM=$OM -DLK=$LK -DKR=$KR -DTQ=$TQ -DSWD=$SWD -DMD=$MM${FB:+ $FB}"
bare(){ (export LC_ALL=C; cat $TK/*.h $FO/*.h $1/*.h $1/prover.cpp $1/circuit.cpp) | g++ -fpreprocessed -dD -E -P -w -xc++ -; }      # the sources without comments
bare $P >/dev/null || exit 1
SRC=$( (echo $FL; bare $P) | sha256sum | cut -c1-64)
RF="-DROUTE=$RT -DC_WD=$WD -DC_OM=$OM -DC_LK=$LK -DC_KR=$KR -DC_MM=$MM -DC_TQ=$TQ $FB -I$FO"
# The code casts between pointer types, and indexes across the rows of multidimensional arrays. The two -fno flags keep GCC from assuming otherwise.
CF="-std=c++17 -O2 -fno-strict-aliasing -fno-aggressive-loop-optimizations -w"; ARCH="-march=native -mprefer-vector-width=512"; QUICK4="-DGS=4,4,4,4,4,4,4 -DTEST"
# pay DIR OUTPUT K "FLAGS" SOURCES.. : compiles sources of DIR; BLD names sources and flags
pay(){ local d=$1 o=$2 k=$3 x=$4 b; shift 4; b=$( (bare $d; echo $ARCH $k $FL $x) | sha256sum | cut -c1-32); (cd "$d" || exit; g++ -I$TK -I$FO $CF $ARCH $FL -mno-vzeroupper -DKS=$k -DBLD=\"$b\" -DSRC=\"$SRC\" $x "$@" -o $o || exit 1) || exit 1; }
ulimit -s 262144; export OMP_STACKSIZE=64M; mkdir -p $OUT
