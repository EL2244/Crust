#!/usr/bin/env python3
"""A model of one fold over the claims on the public words of two inner proofs, over GF(2^256).

Command: python3 recursion-fold-trap.py        (about one minute)
Proof 0 holds the victim and carries the value of another list. Proof 1 holds k entries, each under one of two keys
that share tr and the key digest, so salts, digests and statement do not depend on the choice. The transcript is SHA3
and reads both digests, the claims and all messages. The prover folds honestly on a table of its own, and picks the
keys after the fold's point is drawn."""
import hashlib, random
from _recursion_fields import *
mul=mul4; n,ab=9,8      # 512 slots, 256 addresses, one bit for the proof's number
def ext(tab,pt):        # tab: {(c, j, a): word}; pt: coordinates (c | slot | address), any prefix may be bound
    ec,es,ea=eq_table(mul,pt[:1]),eq_table(mul,pt[1:1+n]),eq_table(mul,pt[1+n:]); r=0; rows={}
    for (c,j,a),w in tab.items(): rows[(c,j)]=rows.get((c,j),0)^mul(ea[a],w)
    for (c,j),v in rows.items(): r^=mul(mul(ec[c],es[j]),v)
    return r
def eq(a,b):
    r=1
    for x,y in zip(a,b): r=mul(r,1^x^y)
    return r
def run(m,seed,apart=False):
    rnd=random.Random(seed); w=lambda: rnd.getrandbits(64); key=lambda: {a:w() for a in range(4)}
    pk,pk2=key(),key(); mus=[{4+i:w() for i in range(2)} for _ in range(m)]
    L={(0,16,a):w() for a in range(6)}; Ls={(0,16,a):w() for a in range(6)}
    other=lambda bits: {(1,16+j,a):v for j in range(m) for a,v in {**(pk2 if bits>>j&1 else pk),**mus[j]}.items()}
    Ts={**Ls,**other(0)}; s=hashlib.sha3_256(b'digests of both lists').digest()
    def chal(*es):
        nonlocal s
        s=hashlib.sha3_256(s+b''.join(e.to_bytes(32,'little') for e in es)).digest(); return int.from_bytes(s,'little')
    P=[[c]+[chal() for _ in range(n+ab)] for c in (0,1)]; v=[ext(Ts,p) for p in P]
    g=chal(*v); claim=v[0]^mul(g,v[1]); A=[]
    # honest sumcheck on the sparse table T* with the weight eq(P0, .) + g eq(P1, .)
    cur={(c|j<<1|a<<1+n):x for (c,j,a),x in Ts.items()}; sc=[1,g]; N=1+n+ab
    tail=[[None]*(N+1) for _ in P]
    for k in range(N):
        et=[eq_table(mul,p[k+1:]) if N-k-1<=0 else None for p in P]; pr={}
        for i,x in cur.items(): pr.setdefault(i>>1,[0,0])[i&1]=x
        lo=[eq_table(mul,p[k+1:k+1+9]) for p in P]; hi=[eq_table(mul,p[k+10:]) for p in P]; c0=c2=0
        acc=[[0,0],[0,0]]
        for i,(a,b) in pr.items():
            for t in (0,1):
                e=mul(lo[t][i&511],hi[t][i>>9]); acc[t][0]^=mul(e,a); acc[t][1]^=mul(e,a^b)
        for t in (0,1): c0^=mul(mul(sc[t],1^P[t][k]),acc[t][0]); c2^=mul(sc[t],acc[t][1])
        r=chal(c0,c2); claim=c0^mul(r,claim^c2^mul(r,c2)); A.append(r)
        sc=[mul(sc[t],1^P[t][k]^r) for t in (0,1)]; cur={i:a^mul(r,a^b) for i,(a,b) in pr.items()}
    val=cur[0]; assert mul(val,sc[0]^sc[1])==claim          # the circuit's test
    sp=Span(); d={a:pk[a]^pk2[a] for a in pk}
    for j in range(m): sp.add(ext({(1,16+j,a):x for a,x in d.items()},A),1<<j)
    bits=sp.solve(val^ext({**L,**other(0)},A)) or 0; T={**L,**other(bits)}
    if apart: return all(ext(T,p)==x for p,x in zip(P,v))    # each claim tested at its own point, outside the fold
    return ext(T,A)==val
if __name__=='__main__':
    a=[run(270,s) for s in range(5)]; print('270 entries under the two keys:',a)
    b=[run(200,s) for s in range(3)]; print('control, 200 entries:',b)
    c=[run(270,s,True) for s in range(3)]; print('control, each claim tested at its own point:',c)
    assert all(a) and not any(b) and not any(c)
