# . config.sh M|Q : compiler flags F and include path I of the payment proof for stage 2 (M) or stage 1 (Q); SRC names the proof type
if [ $1 = Q ]; then S="-DC6=1 -DKR=1 -DDN_=13" C6=1; else S="-DC6=0 -DKR=0 -DDN_=12" C6=0; fi
export C6 LIVE=38 FL_=19 TN_=342; SRC=$(echo pq logged payment | sha256sum | cut -c1-64)
FL="$S -DTNZ=4 -DTWD=0 -DTNB=64 -DTNT=64 -DTNH=0 -DTNR=64 -DTSB=32 -DTNI=0 -DTNK=1 -DFL_=19 -DFA=1 -DNW_=32 -DTN_=342 -DRTE=0 -DNS_=1 -DNI_=2 -DRING=1 -DWR_=0 -DSD_=3 -DMS_=1 -DSG_=1 -DFK=22 -DZF=0 -DSV_=16 -DRT=1 -DWD=60 -DOM=62 -DSALT=0 -DLK=2 -DTQ=40 -DSWD=1024 -DMD=640 -DSGT=31 -DDIAL=0 -DCAPB=11 -DGB1=18 -DX32=0 -DSC=1 -DTH_=20 -DSTS=1 -DKD=40 -DXS=2 -DPN=1 -DZS=1 -DTM3=1 -DMU8=4 -DSB_=16"
I=$(cd "$(dirname "${BASH_SOURCE[0]}")"; pwd); SH=$I/../../../../shared; I="-I$I -I$SH/group-proof -I$SH/tower-kernels"
F="$FL -std=c++17 -O2 ${ARCH:--march=native -mprefer-vector-width=512 -mno-vzeroupper} -fno-strict-aliasing -fno-aggressive-loop-optimizations -w -fvisibility=hidden -fno-gnu-unique -fPIC -DSRC=\"$SRC\""
