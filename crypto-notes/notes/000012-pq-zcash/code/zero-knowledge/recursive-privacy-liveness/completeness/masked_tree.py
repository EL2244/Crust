# Paths in masked trees recompute, for any function as hash.
import random
random.seed(1)
def t(d,r,H,ob=8):
    mu=(1<<ob)-(1<<r);Mk=mu+(1<<d)-(1<<ob);col=lambda x:x>>r;G={0:(0,1,2),1:(4,5,6),5:(3,7)};mem={}
    def odd(e,i):  # prover hashes masked-in indices only; other quads 0
        if i&~Mk:return 0
        if e<0:return H(('c',i),col(i))
        if (e,i) not in mem:mem[e,i]=H((2*e+1,i),tuple(ev(e,i,g) for g in G))
        return mem[e,i]
    def ev(e,i,g):h=d-3-3*e;return H((2*e,i+(g<<h)),tuple(odd(e-1,i+(q<<h)) for q in G[g]))
    E=(d-3)//3
    for _ in range(40):
        x=random.randrange(1<<d);y=x&Mk;assert col(y)==col(x);cur=H(('c',y),col(y))
        for e in range(E+1):
            h=d-3-3*e;i=y%(1<<h);q=y>>h&7;g=next(g for g in G if q in G[g])
            c2=H((2*e,i+(g<<h)),tuple(cur if p==q else odd(e-1,i+(p<<h)) for p in G[g]));cur=H((2*e+1,i),tuple(c2 if k==g else ev(e,i,k) for k in G))
        assert cur==odd(E,y&1)
    return 1
print('masked trees d=16, r=0..8, random / constant / tag-blind functions:',sum(t(16,r,H) for r in range(9) for H in(lambda a,b:hash((a,b)),lambda a,b:0,lambda a,b:hash(b)%3)),'/27')
