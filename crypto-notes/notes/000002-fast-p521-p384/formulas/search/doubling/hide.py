# hide.py P SEED FILE [PATTERN]: a random five-product program as a control for descent.cpp.
# PATTERN: F = free product, H = product that is a target (plus a random known value).
import random,sys
P=int(sys.argv[1]); seed=int(sys.argv[2]); out=sys.argv[3]; pat=sys.argv[4] if len(sys.argv)>4 else 'FFHHH'
random.seed(seed)
def mul(a,b):
    r={}
    for k,v in a.items():
        for l,u in b.items():
            m=tuple(x+y for x,y in zip(k,l)); r[m]=(r.get(m,0)+u*v)%P
    return {k:v for k,v in r.items() if v}
def add(a,b,c=1):
    r=dict(a)
    for k,v in b.items(): r[k]=(r.get(k,0)+c*v)%P
    return {k:v for k,v in r.items() if v}
V=[{(0,0,0):1},{(1,0,0):1},{(0,1,0):1},{(0,0,1):1}]
def rnd(lim=None):
    r={}
    for v in V: r=add(r,v,random.randrange(P))
    return r
T=[]
for ch in pat:
    while True:
        f,g=rnd(),rnd()
        if max([sum(k) for k in f]or[0])>=1 and max([sum(k) for k in g] or [0])>=1: break
    q=mul(f,g)
    if ch=='H': T.append(add(q,rnd()))
    V.append(q)
f=open(out,'w'); f.write('0 0 0\n')
for t in T: f.write(' '.join('%d*%d.%d.%d'%(v,*k) for k,v in sorted(t.items()))+'\n')
print([max(sum(k) for k in t) for t in T])
