#!/usr/bin/env python3
# Eleven merge-and-cut cases under the rank rule (narrow bundles; only stamps named in the case are held)
from math import ceil, log2
from itertools import combinations
# a case: name, merge tree over input stamps (a letter is a group of bundles), letters taken by the block; case 8 keeps no inputs
R=[('1',(('A','X'),'Y'),'X'),('2',((('A','X'),'Y'),'Z'),'XYZ'),('3',('A',('GX','Y')),'GXY'),('4',('A',('GX','Y')),'X'),('5',(('A','X'),'Y'),'XY'),('6',('A',('GX','YZ')),'GX'),('7',('A','GXYZ'),'X'),('8',(((('A','X'),'Y'),'Z'),'U'),'YZ'),('9',('A','GXYZ'),'AXYZ'),('10',('AXY','GYZ'),''),('11',((('AXY','ZG'),('TU','NP')),'QR'),'XZTNQ')]
lv=lambda t:set(t) if type(t) is str else lv(t[0])|lv(t[1])
def rk(s): return 5 if s==1 else 16 if s>1800 else min(16,6+ceil(log2(-(-s//4))))
def ok(out,ins,sz,r=None):
    n=lambda S:sum(map(sz,S)); r=r or rk(n(out))
    if not out<=set().union(*ins) or r==5: return False
    lone=[i for i in ins if n(i)==1]; ls=[rk(n(i)) for i in ins if n(i)>1]
    if r==6: return not ls and len(lone)<=4
    ls+=[6]*(-(-len(lone)//4))
    return all(x<r for x in ls) and sum(2**x for x in ls)<=2**r and sum(map(n,ins))<=1800
def score(sz):
    tot=[0]*5
    for nm,t,gone in R:
        kept=[]; fl=[]
        def mk(t):
            if type(t) is not str:
                a,b=mk(t[0]),mk(t[1]); fl.append(ok(lv(t),[a,b],sz))
            kept.append(lv(t)); return lv(t)
        W=mk(t); kept.pop(); held=kept*(nm!='8')+[W]; rest=W-set(gone)
        fresh=any(ok(rest,list(c),sz) for k in range(1,len(held)+1) for c in combinations(held,k))
        tot=[x+y for x,y in zip(tot,[all(fl),ok(rest,[W],sz),fresh,not fresh and rest in held,ok(rest,[W],sz,19)])]
    return tot
print('least, most: each step; fresh from W; fresh with kept inputs; else a held stamp resent; close from W')
A=[score(lambda c:m) for m in range(1,41)]; print('every letter m = 1..40',[(min(c),max(c)) for c in zip(*A)])
A=[score(lambda c:a if c=='A' else 1) for a in range(1,1001)]; print('A = 1..1000, others lone',[(min(c),max(c)) for c in zip(*A)],'zero at',sum(x[0]==0 for x in A),sum(x[2]==0 for x in A))
