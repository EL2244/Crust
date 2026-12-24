# The rule attacks under other salts (so other places, orders, gaps) and lags.
from rule_attacks import *
def one(salt):
    o=[]
    for name,r,off,fn,par in ATK:
        p=dict(par,salt=salt)
        if salt%2 and 'E' not in par: p.update(E=2,L=1)
        o.append((bool(runat(fn,r,(),p,off)[1]),bool(runat(fn,r,off,p,off)[1])))
    return o
r=[x for o in pmap(one,range(1,41)) for x in o]
print('runs',len(r),'wins on the full model',sum(x for x,_ in r),'mutant wins',sum(y for _,y in r))
