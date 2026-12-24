# The ring Z[X]/Phi_13 in the power basis and its residue field F_2[X]/Phi_13 = GF(2^12); polynomials over the field.
import random
import numpy as np
l=13; e=12; NF=1<<e
def clmul(a,b):
    r=0
    for i in range(e):
        if b>>i&1: r^=a
        a<<=1
        if a>>e: a^=(1<<l)-1
    return r
def powers(g):
    t=[1]
    while len(t)<NF-1:
        t.append(clmul(t[-1],g))
        if t[-1]==1: return None
    return t
EXP=next(t for t in map(powers,range(2,NF)) if t); LOG={a:i for i,a in enumerate(EXP)}
mul=lambda a,b: EXP[(LOG[a]+LOG[b])%(NF-1)] if a and b else 0
inv=lambda a: EXP[-LOG[a]%(NF-1)]
pw=lambda a,n: 1 if n==0 else EXP[LOG[a]*n%(NF-1)] if a else 0
bits=lambda a: [a>>i&1 for i in range(e)]
unbits=lambda v: sum((int(x)&1)<<i for i,x in enumerate(v))
def padd(p,q):
    if len(p)<len(q): p,q=q,p
    return [a^b for a,b in zip(p,q)]+p[len(q):]
psc=lambda c,p: [mul(c,a) for a in p]
def pmul(p,q):
    o=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q): o[i+j]^=mul(a,b)
    return o
def pev(p,x):
    r=0
    for a in reversed(p): r=mul(r,x)^a
    return r
def rmul(a,b):
    # product in Z[X]/Phi_13: cyclic product modulo X^13-1, then remove the top coefficient
    o=[0]*l
    for i,x in enumerate(a):
        x=int(x)
        if x:
            for j,y in enumerate(b): o[(i+j)%l]+=x*int(y)
    return [c-o[e] for c in o[:e]]
def rcoin(g,a,s):
    # rounded Gaussian ring element of deviation s with residue a
    p=np.array(bits(a)); return [int(x) for x in 2*np.rint((g.normal(0,s,e)-p)/2)+p]
