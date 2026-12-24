# worlds.sh [K] : hostile worlds under all rules, 80 K in all, over nine settings (default K = 20)
set -e; cd "$(dirname "$0")"; export PYTHONHASHSEED=0; K=${1:-20}
b(){ n=$(($1*K)); shift; python3 run.py base $n "$@" j=${J:-2}; }
b 30 s0=0
b 9 s0=1000 m=v.pool
b 9 s0=2000 P.SD=2
b 6 s0=3000 P.RB=2:4:6 P.HN=11 P.DF=5
b 6 s0=4000 P.RB=0:2:3 P.HN=9
b 6 s0=5000 P.HM=0 P.RS=1 P.E=5 P.LAG=2 P.DEL=3 P.DF=5 P.MAT=3
b 3 s0=6000 P.HM=30 P.HN=40
b 2 s0=7000 fam=thf sub=name P.NMB=17
b 9 s0=8000 P.SG=1
