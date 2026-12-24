# On compiler.py: a cheater that sends different data for one place in two operand slots; steps at height 0.
import random
from compiler import *
def cheat():
    t=random.randrange(1,1<<L); y=mky(t,gam(1)); so=stepobj(y,[]); CMP.discard(ckey(so.hd,so.pi))   # not accepted
    ok=stepobj(mky(1,gam(0)),[]); w=accrun(DGS,so.hd,so.pi); w[AO]=ONE
    SU.clear(); SU[(0,AO)]=accrun(DGS,ok.hd,ok.pi)[PI+2]
    pub=Pub(DGS,[so.hd],[w],[so.D]); D={}; lv={}; xi={i:{p:rb(2) for p in range(T)} for i in range(1,L+1)}
    for i in range(1,L+1):
        l=[[Lf(i,g,Wir[g],pub,DGP) for g in range(T)]]
        for h in range(DEL): x=l[-1]; l.append([Jn(i,h,pub,x[j],x[j+1]) for j in range(0,len(x),2)])
        lv[i]=l; D[i]=[Out(i,p,pub,l[-1][0],xi[i][p]) for p in range(T)]
    o=Obj(1,0,y,Z2,D,wd(rb(8)))
    allok=all(inst(y,o.hs,g,Wir[g],restrict(pub,g,Wir[g]),DGP,{i:[lv[i][h][(g>>h)^1] for h in range(DEL)] for i in lv},xi,{i:{p:o.D[i][p][0] for p in range(T)} for i in lv}) for g in range(T))
    SU.clear(); return allok, Ext(o)[0]
random.seed(1)
for EQ in (False,True):
    FL.discard('noEq') if EQ else FL.add('noEq')
    r=[cheat() for _ in range(25)]
    print('slot cheater, equal-data test',EQ,': all T instances pass',sum(x[0] for x in r),'of',len(r),'; Ext meets a break at this object',sum(x[1]=='brk' for x in r))
CNT.clear(); pool=[]
for it in range(40):   # steps at height 0 on any accepted inputs, heights 0 included
    ch=[random.choice(pool) if pool and random.random()<.6 else hostile(random.randrange(1<<L),gam(random.random()<.7),[SO,AO,0,1,TY]) for _ in range(random.choice([1,2]))]
    y=mky(0,gam(random.random()<.7)); pool.append(Step(stepobj(y,[c.y for c in ch]),ch,random.sample(range(T),8)+[SO,AO,0,TY]))
print('height 0 steps',dict(CNT))
