# calm pad breaks by the measured record counts: share of passes with trip 1, trip 2 over 4 records; gaps fixed (288 blocks) or uniform 96-480; chance rows a day o .87, d .33, n .02 (10 a second)
import random,math
r=random.Random(1)
def po(m):
    k=0; p=r.random(); e=math.exp(-m)
    while p>e: k+=1; p*=r.random()
    return k
for nm,P in (('ledger 2',((1,2),(2,3))),('ledger 1',((1,1),(2,2)))):
    for gap in ('fixed','varied'):
        o=[]
        for a in (1,3,10):
            b1=b2=0; n=200000
            for _ in range(n):
                t=.25 if gap=='fixed' else r.uniform(96,480)/1152; w=lambda:r.random()<.095; f=lambda:r.random()<.19
                b1+=sum(P[1][w()] for _ in range(po((.33+.2*a)*t)))>4; b2+=sum(P[0][w()] for _ in range(po((.02+.8*a)*t)))+sum(P[f()][w()] for _ in range(po(.87*t)))+sum(P[f()][1]+P[f()][1] if r.random()<.05 else P[f()][0] for _ in range(po(a*t)))>4
            o.append('%.1f / %.1f%%'%(100*b1/n,100*b2/n))
        print(nm,gap,'acts 1, 3, 10:',o)
