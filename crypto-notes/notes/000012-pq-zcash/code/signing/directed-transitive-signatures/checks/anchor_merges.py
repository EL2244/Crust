# malicious merges in the anchor scheme, keys from a GGM tree; mut 1 is a control (tags compared by prefix only)
import random,hashlib
LAM=4; PB=3; NB=2; D=PB+NB; GS=2**LAM-1
f=lambda x,b: hashlib.sha256(x+bytes([b])).digest()[:8]
bits=lambda t:[(t>>(D-1-i))&1 for i in range(D)]
def walk(node,bs):
    sib=[]
    for b in bs:
        sib.append(f(node,0) if b else None); node=f(node,b)
    return node,sib
OM=b'root'
def derive(sib,tau,t2):          # from left siblings of tau get leaf and left siblings of t2<tau
    a,b=bits(tau),bits(t2); j=next(i for i in range(D) if a[i]!=b[i]); assert a[j]==1
    leaf,s=walk(sib[j],b[j+1:]); return leaf,sib[:j]+[None]+s
sk=lambda leaf,i:f(leaf,10+i)
def block(t):
    leaf,sib=walk(OM,bits(t)); return [(sib,[sk(leaf,j) for j in range(1,i)],sk(leaf,i)) for i in range(1,LAM+1)]
dec=lambda k,c: c[1] if c[0]==k else 'junk'
v=lambda t:t&(2**NB-1)
rk=lambda g:(g&-g).bit_length()
setb=lambda g:[i for i in range(1,LAM+1) if g>>(i-1)&1]
Tst=lambda s,t,X: X==(s,t)
op=lambda X,Y:(X[0],Y[1]) if 'junk' not in (X,Y) and X[1]==Y[0] else 'junk'
def fmt(M):
    s,t,tau,B,gf,gb,F,K=M
    if gf<1 or [x[2] for x in F]!=setb(gf) or [x[2] for x in K]!=setb(gb)[::-1]: return False
    for a,b,L in ((s,v(tau),F),(v(tau),t,K)):
        for x in L:
            if x[0]!=a: return False
            a=x[1]
        if a!=b: return False
    return True
def good(M):
    leaf,_=walk(OM,bits(M[2]))
    return fmt(M) and M[3]==block(M[2]) and all(Tst(x[0],x[1],dec(sk(leaf,x[2]),x[3])) for x in M[6]+M[7])
def ev(B,i,tau,own,other,left,mut):
    sib,low,out=B[i-1]; leaf,_=derive(sib,tau,other[2])
    a=[dec(low[x[2]-1],x[3]) for x in own]; b=[dec(sk(leaf,x[2]),x[3]) for x in other[6]+other[7]]
    z=(b+a) if left else (a+b); r=z[0]
    for y in z[1:]: r=op(r,y)
    return (out,r)
def comp(L,R,mut=0):
    s,m,tl,Bl,fl,bl,Fl,Kl=L; _,t,tr,Br,fr,br,Fr,Kr=R
    same = tl==tr if mut!=1 else tl>>NB==tr>>NB
    if same: return (s,t,tl,Bl,fl,br,Fl,Kr)
    if tl>tr:
        i=rk(bl+1); own=Kl[len(Kl)-(i-1):]; st=own[0][0] if own else m
        return (s,t,tl,Bl,fl,bl+1,Fl,Kl[:len(Kl)-(i-1)]+[(st,t,i,ev(Bl,i,tl,own,R,False,mut))])
    i=rk(fr+1); own=Fr[:i-1]; en=own[-1][1] if own else m
    return (s,t,tr,Br,fr+1,br,[(s,en,i,ev(Br,i,tr,own,L,True,mut))]+Fr[i-1:],Kr)
def hostile(s,t):
    while True:
        tau=random.randrange(2**D); gf=random.randrange(1,GS); gb=random.randrange(GS)
        if gb==0 and v(tau)!=t: continue
        leaf,_=walk(OM,bits(tau))
        def ch(a,b,rs):
            p=[a]+[random.randrange(2**NB) for _ in rs[1:]]+[b]
            return [(x,y,r,(sk(leaf,r),(x,y))) for x,y,r in zip(p,p[1:],rs)]
        return (s,t,tau,block(tau),gf,gb,ch(s,v(tau),setb(gf)),ch(v(tau),t,setb(gb)[::-1]))
assert all(derive(walk(OM,bits(a))[1],a,b)==walk(OM,bits(b)) for a in range(2**D) for b in range(a))
random.seed(3)
for mut in (0,1):
    n=bad=0
    for _ in range(40000):
        s,m,t=[random.randrange(2**NB) for _ in range(3)]
        L,R=hostile(s,m),hostile(m,t); assert good(L) and good(R)
        Z=comp(L,R,mut); n+=1; bad+= not good(Z) or max(Z[4],Z[5])>max(L[4],L[5],R[4],R[5])+1
    print('mut',mut,n,bad)
