# extra bits a print and pieces a range for window ladders: sizes base^i (x mults), starts at multiples of size/sigma; best tiling by DP; ranges are cut at epoch ends (4096)
from math import log2
import random
def tile(a,W,fam):
    b=[0]+[None]*W; p=[0]*(W+1)
    for x in range(1,W+1):
        b[x],p[x]=min((b[x-s]+s/W*log2(W/s)+1e-4,s) for s,st in fam if s<=x and (a+x-s)%st==0 and (a+x-s)//4096==(a+x-1)//4096)
    o=[];x=W
    while x: o.append(p[x]); x-=p[x]
    return o
def fam(base,sig,mul=(1,)):
    f=set();s=1
    while s<=4096:
        for m in mul:
            if s*m<=4096: f.add((s*m,max(1,s//sig)))
        s*=base
    return sorted(f)
if __name__=='__main__':
    random.seed(1)
    for nm,f in (('8',fam(8,1)),('4',fam(4,1)),('2',fam(2,1)),('2 stride/2',fam(2,2)),('2 stride/4',fam(2,4)),('4 x1,2,3',fam(4,1,(1,2,3))),('8 x1..7',fam(8,1,range(1,8))),('16 x1..15',fam(16,1,range(1,16)))):
        r=[]
        for W0 in (48,384,1152):
            t=[(lambda W:(W,tile(random.randrange(4096),W,f)))(int(W0*random.uniform(.75,1.25))) for _ in range(60)]; r.append('%d: %.2f bits, %.1f pieces'%(W0,sum(sum(s/W*log2(W/s) for s in o) for W,o in t)/60,sum(len(o) for W,o in t)/60))
        print('%-11s placements an item %.0f, placements a block %.2f;'%(nm,sum(s/st for s,st in f),sum(1/st for s,st in f)),'; '.join(r))
