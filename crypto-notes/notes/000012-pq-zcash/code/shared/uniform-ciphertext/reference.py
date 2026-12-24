# Unc, Lift and the inverse on Python integers, written from the definitions.
q=3329; M=q**5
Cp=lambda l:(4096*l+q)//(2*q)
LO={}
for l in range(q): LO.setdefault(Cp(l),l)
heavy=lambda u:Cp(LO[u]+1)==u
f=lambda v:105 if v==0 else 104
s=lambda v:0 if v==0 else 104*v+1
num=lambda b:int.from_bytes(b,'little')
def unc(X):
    z,T,l,v=num(X[:24]),num(X[24:]),[],[]
    for i in range(256):
        a,e=divmod((z<<52)+(T>>52*i&(1<<52)-1),M); y=e%q; l+=[e//q**j%q for j in(1,2,3,4)]
        w=next(w for w in range(32) if s(w)<=y<s(w)+f(w)); v.append(w); z=f(w)*a+y-s(w)
    return l,v,z
def bound(v):
    B=1<<192
    for w in v: B=f(w)*((B<<52)//M)
    return B
def lift(ct,coins):
    U,V,b=num(ct[:1408]),num(ct[1408:]),num(coins[:128]); u=[U>>11*i&2047 for i in range(1024)]; v=[V>>5*i&31 for i in range(256)]
    return [LO[x]+(b>>i&1 if heavy(x) else 0) for i,x in enumerate(u)],v,num(coins[128:])*bound(v)>>448
def inv(l,v,z):
    T=0
    for i in reversed(range(256)):
        a,o=divmod(z,f(v[i])); z,t=divmod(a*M+s(v[i])+o+sum(l[4*i+j]*q**(j+1) for j in range(4)),1<<52); T|=t<<52*i
    return z.to_bytes(24,'little')+T.to_bytes(1664,'little')
def ct(l,v): return sum(Cp(x)<<11*i for i,x in enumerate(l)).to_bytes(1408,'little')+sum(x<<5*i for i,x in enumerate(v)).to_bytes(160,'little')
