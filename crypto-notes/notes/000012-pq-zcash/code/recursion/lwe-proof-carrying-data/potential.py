# The potential max(0,1-ask/n,[bad]/n) on 4,000 random trees with exact leaf counts: it does not fall in the mean.
import random, itertools
from fractions import Fraction as F
random.seed(1)
def tree(p,D,q):
    if len(p)==D or random.random()<q: return (p,None,None,1)
    a=tree(p+'0',D,q); b=tree(p+'1',D,q); return (p,a,b,a[3]+b[3])
def leaves(t): return [t[0]] if t[1] is None else leaves(t[1])+leaves(t[2])
worst=F(10)
for it in range(4000):
    D=random.randint(2,9); j=''.join(random.choice('01') for _ in range(D))
    t=tree('',D,random.choice([0,.1,.3,.45])); L=leaves(t)
    bad=lambda p: j.startswith(p)
    allp=[''.join(x) for k in range(D+1) for x in itertools.product('01',repeat=k)]
    good=[p for p in allp if not bad(p)]
    mode=random.random()
    asked=set(p for p in L if not bad(p)) if mode<.4 else set(random.sample(good,random.randint(0,min(len(good),12))))
    if mode<.2: asked|=set(random.sample(good,min(len(good),5)))
    Q=max(1,len(asked))
    def pot(n):
        a=sum(1 for x in asked if x.startswith(n[0]))
        return max(F(0),1-F(a,n[3]),F(1 if bad(n[0]) else 0,n[3]))
    def chk(n):
        if n[1] is None:
            assert pot(n) in (0,1)
            if pot(n)==1: assert n[0] not in asked
            return
        assert F(n[1][3],n[3])*pot(n[1])+F(n[2][3],n[3])*pot(n[2])>=pot(n)
        chk(n[1]);chk(n[2])
    chk(t); assert pot(t)>=F(1,Q+1)
    worst=min(worst,pot(t)*(Q+1))
print('submartingale ok; min pot(root)*(Q+1)=',worst)
