#!/usr/bin/env python3
# On-chain bytes per payment at 910 and 75 per block, for each count of bad folds, at the coding cost of the base set's block proof; and the exact errors of W's levels.
# Counts: U is (u), P is (c), J is (j), T is (j'), and O is the format with values and slopes. seeded 1 ends on polynomial multipliers. coins: bytes of a challenge.
import os,sys
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../shared/ledger-readings'))
import list_proof as Z,classical as D
from flat_bound import show
LANES={'base':(D.L0,566),'middle':(D.leaf(151,8)['lanes'],566),'W':(73051,673)}   # lanes of a body, bytes of form and stub
def job(a):
    reg,sd,wd,nm,lam,nb,ab=a;ln,fs=LANES[nm];x=[Z.price(reg,sd,ln,n,lam,nb,wd,ab) for n in(1024,128)]
    return '%s seeded %d, coins %d B, %s, -lg error %d, nodes %d B, cost x%g: '%a+'; '.join(str(round(fs+y[0]/c)) if y else '-' for y,c in zip(x,(910,75)))
if __name__=='__main__':
    lv=[]
    for R,k,N,t,g,m in((7,1159168,14942208,61,23,32),(3,144896,7077888,40,22,256),(3,18112,3276800,30,22,48),(3,2264,2068480,23,21,256),(3,283,737792,20,21,32)):
        A=Z.cnt('J',k,N,m)[0];lv.append((R,k,N,A,t,0,g,Z.lst(N,k,A),m))
    print('levels at 1,024 slots: list sizes',[x[7] for x in lv],'bits (value, unground folds, points)',Z.exact('J',32,lv),flush=True)
    show([(job,(*w,nm,lam,32,1)) for w in(('U',0,16),('U',0,20),('P',0,16),('P',0,20),('J',0,32),('T',0,20),('O',1,16)) for nm,lam in(('base',116),('middle',130),('W',134))])
