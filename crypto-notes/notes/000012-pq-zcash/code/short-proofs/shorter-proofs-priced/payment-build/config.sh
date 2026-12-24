# . ./config.sh SET SIGNER MU [tape] [wide] [long] : parameters, compiler flags, the build folder OUT and SRC, the name of flags and sources that enters the type
# SET: A (59-byte digests), U (40, keyed files), C (29-31); SIGNER: stock, S0, R13, A18, P0, Z (R13 under a digest); MU: 4 or 8
# tape: signature chains of the stock signer on a tape; wide: 32-bit symbols (MU 4, 61-byte commitments); long: eras of 2^16 blocks (set A); BLAKE2B_CHAIN=1 takes the oracle as a BLAKE2b chain
SET=$1; SIGNER=$2; MU8=$3; TOP=$PWD; TK=$TOP/../../../shared/tower-kernels; FO=$TOP/../../../shared/flat-oracles; FB=$([ "${BLAKE2B_CHAIN:-0}" = 0 ] || echo -DBLAKE2B_CHAIN); OUT=$TOP/build-$(echo $* | tr ' ' -)${FB:+-b}; PY=${PY:-python3}
SALT=0 LK=2 KR=0 OM=60 NW_=32 FL_=12 SG=0 FK=22 SS=16 ZF=0 TNB=64 TNR=64 TNI=0 TNK=0 TWD=0 RO=0 X32=0 GB1=18 SWD=1024
case $SET in A) WD=59 KR=1 FA=1 FL_=19 TN_=342 LIVE=38;; U) WD=40 FA=3 NW_=43 TN_=337 LIVE=38;;
 C) WD=31 LK=0 FA=4 FL_=10 TN_=171 LIVE=19 TNB=62 TWD=30292929292931;; esac
case $SIGNER in S0) SG=1;; R13) SG=2;; A18) SG=3 SS=18 FK=25;; P0) SG=1 FK=28 SS=21;; Z) SG=2 ZF=1 LK=2;; esac
if [ $MU8 = 4 ]; then TQ=40 MM=640 TH_=20 KD=40 SB_=16 XS=2 SC=1; else TQ=59 MM=860 TH_=16 KD=44 SB_=32 XS=0 SC=0; fi
case "$*" in *tape*) RO=1;; esac; case "$*" in *long*) FL_=20;; esac; case "$*" in *wide*) X32=1 TQ=29 SWD=2048 MM=680 TH_=16 KD=44 GB1=19 OM=61;; esac
export OM SALT LK FA NW_ TN_ FL_ SG FK SS ZF LIVE RO
FL="-DTNZ=4 -DTWD=$TWD -DTNB=$TNB -DTNT=$TNB -DTNH=0 -DTNR=$TNR -DTSB=32 -DTNI=$TNI -DTNK=$TNK -DFL_=$FL_ -DFA=$FA -DNW_=$NW_ -DTN_=$TN_ -DRTE=$RO -DSG_=$SG -DFK=$FK -DZF=$ZF -DSV_=$SS -DWD=$WD -DOM=$OM -DSALT=$SALT -DLK=$LK -DKR=$KR -DTQ=$TQ -DSWD=$SWD -DMD=$MM -DGB1=$GB1 -DX32=$X32 -DSC=$SC -DTH_=$TH_ -DSTS=1 -DKD=$KD -DXS=$XS -DPN=1 -DZS=1 -DTM3=1 -DMU8=$MU8 -DSB_=$SB_${FB:+ $FB}"
SRC=$( (export LC_ALL=C; echo $FL; cat $TK/*.h $FO/*.h *.h prover.cpp circuit.cpp | g++ -w -fpreprocessed -dD -E -P -xc++ -) | sha256sum | cut -c1-64)
CF="-I$TK -I$FO -std=c++17 -O2 -march=native -mprefer-vector-width=512 -fno-strict-aliasing -fno-aggressive-loop-optimizations -mno-vzeroupper -w"; QUICK4="-DGS=4,4,4,4,4,4,4 -DTEST"
# pay OUTPUT K "FLAGS" SOURCES.. : BLD names sources and flags
pay(){ local o=$1 k=$2 x=$3 b; shift 3; b=$(echo $SRC $k $x | sha256sum | cut -c1-32); (cd "$TOP" || exit; g++ $CF $FL -DKS=$k -DBLD=\"$b\" -DSRC=\"$SRC\" $x "$@" -o $OUT/$o) || exit 1; }
# inst K NAME SEED [e p re0 re1 b0 b1] : a made-up instance
inst(){ local k=$1 o=$2; shift 2; [ -f $o.wit ] || $PY $TOP/instance.py $k $o $*; }
ulimit -s 262144; mkdir -p $OUT; cd "$OUT" || exit; $PY $TOP/params.py . > /dev/null || exit 1
