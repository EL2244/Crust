#!/bin/bash
# run.sh N LIVE REPS SW1 [CONTROLS JOBS] : class of N groups (a power of two from 128), LIVE live groups, REPS honest proofs, SW1 1 for one-row switches.
# CONTROLS > 0 adds the slow tests: the check of the tables on changed tables, JOBS at a time, and at N = 128 every misrouted source.
# CONTROLS = -1 makes the honest proofs only. Times go to stderr
cd "$(dirname "$0")"; N=$1; S=$4; C=${5:-0}; T=$(mktemp -d) || exit; ulimit -s 262144
read PB PD PS <<< $(python3 -c "
N=$N;S=$S;l=N.bit_length()-1;s=(2*l+1)*N//64+(2*l-1)*N//128;b=96+32*S;print(N//128+(s+b-1)//b,123*N//128+s+(s+2)//3*(1-S),max(544,8*s+13*N//64+44*N//128+4*max(1,N//128)+8))")
bash ../../../shared/group-proof/build.sh $T/pile -DKS=64 -DFL_=19 -DLIST=1 -DGN_=$N -DQPB=$PB -DQPD=$PD -DQPS=$PS -DSW1=$S && [ -x $T/pile ] || { rm -r "$T"; exit 1; }
python3 generate.py $N $2 5 $T/data && { [ $C -lt 0 ] || $T/pile tables $C ${6:-1}; } && $T/pile $T/data $3 $C; s=$?; rm -r "$T"; exit $s
