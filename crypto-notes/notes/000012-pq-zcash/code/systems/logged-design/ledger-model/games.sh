# games.sh : the games in six settings, then controls with one premise or one test deleted
set -e; cd "$(dirname "$0")"; export PYTHONHASHSEED=0
p(){ python3 games.py "$@" j=${J:-2}; }
p 80 s0=0 ct=1
p 40 s0=1000 ct=1 P.RB=2:4:6 P.HN=9 P.DF=5 P.SR=4
p 40 s0=2000 ct=1 P.RB=0:2:3 P.HN=9 P.SR=3 P.LISTS=4
p 40 s0=3000 ct=1 P.HM=30 P.HN=40 P.SR=4 P.LISTS=2 P.GR=6 P.TP=4
p 40 s0=4000 ct=1 P.HM=0 P.RS=1 P.E=5 P.LAG=2 P.DEL=3 P.DF=5 P.MAT=3 P.TM=35:15:31:85:2:50:80:7:3:5:37:29:4:700
p 160 s0=5000 ct=1 P.SR=5
p 20 s0=6000 cut=pre.nonempty,pre.body,pre.seeds,h.s,h.dist,l.din,l.bal,l.acct,l.hand
