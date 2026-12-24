#!/bin/sh
# runs every test with the binaries in $1 (default bin); prints run.out
cd "$(dirname "$0")"; B=${1:-bin}
export BUILD=test
FAST="XC=0 TH=51 HB=80 ARS=42 TO=232 GB=5"
echo "== hash vectors"; $B/hash_test
echo "== main set"; LV=1 $B/proof 40
echo "== faster set"; env $FAST LV=1 $B/proof 40
echo "== main set with a 96-byte mask row"; HB=96 $B/proof | tail -1
echo "== input flips against the constraints"; for m in 0 1 2 6 13 20; do FLIPS=$m $B/proof; done
echo "== step errors at toy coins"; for s in 2 1 3 4 5 6 7 8 9 10 11 12 13 14; do STEP=$s TRIALS=300 $B/cheater; done
ROWS=1 $B/columns 3144 4
TS=1 TH=2 GB=0 TO=60 $B/columns 3144 -1000
echo "== table check"; TABLE=1 $B/proof; LOCATE=1 $B/proof
echo "== control: table check without blinding"; UNBLINDED=1 TABLE=1 $B/proof | tail -2; UNBLINDED=1 LOCATE=1 $B/proof
echo "== one nonce under four grinding parameters"; rm -f "$B/cols"; for g in 7 6 5 4; do GB=$g REPLAY=$B/cols $B/proof; done
echo "== control: the same with the parameters left out of the seed"; rm -f "$B/cols"; for g in 7 6 5 4; do NOPAR=1 GB=$g REPLAY=$B/cols $B/proof; done
echo "== rank of the view, faster set"; for m in 0 2; do env $FAST ZK=$m $B/rank; done
echo "== control: pad 38 set to zero"; env $FAST ZK=2 ZP=38 $B/rank
echo "== rank of the row opening: random weights, zero weights, zero diagonal weight"; for z in 0 1 2; do ZW=$z $B/columns_rank 3144 0; done
