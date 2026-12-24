# Chains that pass the public rules with free proofs: some leaf has a path and reads and its pair is unfiled, yet the host (Accept, first leaf) may refuse.
import itertools,collections
K=2
def run(chain,e,y):
    F=collections.defaultdict(set);leaves=[];tg0=set()
    for (fe,p,by) in chain:
        if by not in(fe,fe+1) or p[0]==p[1] or p[0] in F[fe] or p[1] in F[fe+1]: return None
        F[by].add(p[by-fe]);leaves.append((p[0],by));tg0.add((fe,p[0]))
    births=[b for w,b in leaves if w=='cm' and b<=e]
    V=lambda b: e-b<K and all(('nf',f) not in F[f] for f in range(b,e))
    pub=('nf',e) not in F[e] and ('nf',e+1) not in F[e+1]
    meets=any(V(b) for b in births) and pub
    acc=births and not any((f,('nf',f)) in tg0 for f in range(y+2))
    prove=bool(acc) and V(births[0])
    return meets,prove,bool(acc)
W=['cm','x1','x2']+[('nf',f) for f in range(4)]
forms=[(fe,(a,b),by) for fe in range(3) for by in(fe,fe+1) for a in W for b in W if by<=2]
c=collections.Counter();ex={}
for ch in itertools.product(forms,repeat=2):
    if ch[0][2]>ch[1][2]: continue
    for e in range(ch[1][2],4):
        o=run(ch,e,e)
        if o is None: continue
        k='ready, proved' if o[0] and o[1] else ('READY, REFUSED by '+('leaf pick' if o[2] else 'Accept') if o[0] else 'not ready')
        c[k]+=1;ex.setdefault(k,(ch,e))
print(dict(c))
for k in ex:
    if k[0]=='R': print(k,ex[k])
# closing plan on the relations mv, mg, seal, on terms; WALK stands for 896
import random
ls=lambda a,b:('ls',a,b);sn=lambda a,b:('sn',a,b)
def chain(ws,y=0):
    for w in ws: y=ls(y,w)
    return y
P={'pay','mg','mv','rl','val','imp'};cnt=0
def pick(x,u,d): return x==u or (d>0 and isinstance(u,tuple) and u[0] in('sn','ls') and (pick(x,u[1],d-1) or pick(x,u[2],d-1)))
ep=lambda l,E=8,L=3:max(l-1-L,0)//E
def opn(o,a,slot):
    assert o[0] in slot and (o[2]==a or (o[2]<a and ep(o[2])>=ep(a)-1)),(o[0],o[2],a); return o[1]
def mv(o,a,A,second,on,drops,end,WALK):
    global cnt;cnt+=1;y=opn(o,a,P);assert pick(A,y,5) and (second==0 or pick(second,y,5)) and len(on)<=16 and all(pick(w,y,5) for w in on) and drops<=WALK
    B=chain(on,second)
    for _ in range(drops): assert A[0]=='ls';A=A[1]
    return ('mv',{'A':A,'B':B}[end],a)
def mg(o,p,a):
    global cnt;cnt+=1;return ('mg',sn(opn(o,a,P),opn(p,a,P)),a)
def close(objs,kept,a,WALK):
    acc=None
    for w in kept:
        o,l=next((o,l) for o,l in objs if w in l)
        if len(l)>1:
            d=len(l)-1-l.index(w)
            while d>0: t=min(d,WALK);o=mv(o,a,o[1],0,[],t,'A',WALK);d-=t
        o=mv(o,a,w,0,[],0,'A',WALK)
        if len(kept)==1: acc=o
        elif acc is None: acc=mv(o,a,w,0,[w],0,'B',WALK)
        else: j=mg(acc,o,a);acc=mv(j,a,w,acc[1],[w],0,'B',WALK)
    assert acc[0] in('rl','mv');return acc[1]
r=random.Random(5);n=bad=0;mx=0
for _ in range(20000):
    h=r.randint(0,40);y=h//8;held=[l for l in range(h+1) if ep(l)>=y-1];a=r.choice(held)
    words=[sn(('D',i),('f',i)) for i in range(14)];objs=[]
    for _ in range(r.randint(1,4)):
        l=sorted(r.sample(words,r.randint(1,14)));an=r.choice([x for x in held if x<=a])
        objs.append((('rl',l[0],an) if len(l)==1 else ('mv',chain(l),an),l))
    allw=sorted({w for o,l in objs for w in l});kept=sorted(r.sample(allw,r.randint(1,len(allw))))
    cnt=0;out=close(objs,kept,a,3);n+=1;bad+=out!=(kept[0] if len(kept)==1 else chain(kept));mx=max(mx,cnt/len(kept))
print('closings',n,'bad',bad,'most nodes a kept form',mx,'; real sizes: ceil(4094/896)+3 =',-(-4094//896)+3)
