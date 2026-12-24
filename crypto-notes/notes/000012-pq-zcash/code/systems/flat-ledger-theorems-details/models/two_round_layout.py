#!/usr/bin/env python3
# The equations of the two-round approval proof (S5) at true size, without the five masks and with challenges in GF(2^16) instead of GF(2^128).
# The table holds the states of two TurboSHAKE256 calls. For each family of equations, a table that breaks only that family must miss the
# target sum, and must meet it once the family is deleted. The last lines test the degree and the sum of Psi, the weighted sum of the equations.
import numpy as np,random,hashlib
random.seed(1);np.random.seed(1)
E=np.zeros(131072,np.int64);Lg=np.zeros(65536,np.int64);x=1
for i in range(65535):
    E[i]=x;Lg[x]=i;x<<=1
    if x>>16:x^=0x1100B
E[65535:131070]=E[:65535]
def mul(a,b):
    a=np.asarray(a);b=np.asarray(b);return np.where((a==0)|(b==0),0,E[Lg[a]+Lg[b]])
X=lambda a,ax:np.bitwise_xor.reduce(a,axis=ax)
def lag(S,P):  # L_s(p), p off S
    D=S[:,None]^S[None,:];np.fill_diagonal(D,1);w=Lg[D].sum(1);d=Lg[S[:,None]^P[None,:]];return E[(d.sum(0)[None,:]-d-w[:,None])%65535]
def ext(V,Lm):return np.stack([X(mul(v[:,None],Lm),0) for v in V])
rc=[];R=1
for r in range(24):
    c=np.zeros(64,np.int64)
    for j in range(7):
        c[2**j-1]=R&1
        R=(R<<1^(R>>7)*0x71)&255
    rc.append(c)
rc24=rc;rc=rc[12:];rot=np.zeros((5,5),int);a,b=1,0
for t in range(24):rot[a,b]=(t+1)*(t+2)//2%64;a,b=b,(2*a+3*b)%5
def Lin(A):
    C=X(A,1);D=np.roll(C,1,0)^np.roll(np.roll(C,-1,0),1,1);A=A^D[:,None,:];B=np.zeros_like(A)
    for i in range(5):
        for j in range(5):B[j,(2*i+3*j)%5]=np.roll(A[i,j],rot[i,j])
    return B
M=np.stack([Lin(e.reshape(5,5,64)).ravel() for e in np.eye(1600,dtype=np.int64)],1).astype(np.uint8);G=np.concatenate([M,np.eye(1600,dtype=np.uint8)],1)
for c in range(1600):
    p=c+G[c:,c].argmax();G[[c,p]]=G[[p,c]];m=G[:,c].astype(bool);m[c]=0;G[m]^=G[c]
Mi=G[:,1600:].astype(bool)
LT=lambda w:X(np.where(Mi,w.ravel()[:,None],0),0).reshape(5,5,64)
chi=lambda B:B^mul(np.roll(B,-1,0)^1,np.roll(B,-2,0))
st=lambda by:np.unpackbits(np.frombuffer(by,np.uint8),bitorder='little').reshape(5,5,64).transpose(1,0,2).astype(np.int64)
by=lambda A:np.packbits(A.transpose(1,0,2).ravel().astype(np.uint8),bitorder='little').tobytes()
AW,AP=1,2   # two distinct tags: aw = h(sk), rk = h(k, aw)
pad=lambda tag:(tag<<51|0x9f<<56).to_bytes(8,'little')+bytes(64)
def run(A,bad=None,rc=rc):
    o=[]
    for r,c in enumerate(rc):
        s=Lin(A);o.append(s);A=chi(s);A[0,0]^=c
        if bad==r:A[1,2,3]^=1
    return o,A
# With 24 rounds a call is SHAKE256. With 12, the empty input gives the test vector of TurboSHAKE256 in RFC 9861.
x=bytes(range(128))+pad(AW);assert by(run(st(x),rc=rc24)[1])[:64]==hashlib.shake_256(x[:135]).digest(64)
assert by(run(st(b'\x1f'+bytes(134)+b'\x80'+bytes(64)))[1])[:16].hex()=='367a329dafea871c7802ec67f905ae13'
lane=np.array([[i+5*j for j in range(5)] for i in range(5)])[:,:,None]+np.zeros(64,int)
def wit(kind):
    sk=random.randbytes(128);k=random.randbytes(32)+bytes(32);p1,p2=pad(AW),pad(AP);f=lambda s,i:s[:i]+bytes([s[i]^1])+s[i+1:]
    if kind=='in1':p1=f(p1,random.randrange(72))
    if kind=='in2':p2=f(p2,random.randrange(72))
    s1,aw=run(st(sk+p1),random.randrange(11) if kind=='round' else None);aw=by(aw)[:64]
    if kind=='link':aw=f(aw,random.randrange(64))
    A=st(k+aw+p2)
    if kind=='bit':A[1,0,7]=random.randrange(2,65536)   # the call runs over the field, and rk is its output there, so all other equations hold
    s2,rk=run(A)
    if kind=='port':rk[random.randrange(5),0,random.randrange(64)]^=1
    V=np.zeros((6,5,5,2,2,64),np.int64)
    for c,s in enumerate((s1,s2)):
        for r in range(12):V[r%6,:,:,r//6,c]=s[r]
    return V,rk
def weights(rk,drop=''):
    rn=lambda *s:np.random.randint(1,65536,s);dr,db,di,dx,et,ga=rn(6),rn(6),rn(1),rn(5,5),rn(2,2),rn(64);w=mul(dx[:,:,None],ga)
    Q=np.zeros((6,5,5,2,2,64),np.int64);W=Q.copy();Bq=Q.copy();tg=0;lw=LT(w)
    for c in range(2):
        for r in range(12):
            e=mul(dr[r%6],et[r//6,c]);Bq[r%6,:,:,r//6,c]=mul(mul(db[r%6],et[r//6,c]),w)*(r==0 and drop!='bit')
            if r<11:
                if drop=='round':continue
                Q[r%6,:,:,r//6,c]=q=mul(e,w);W[(r+1)%6,:,:,(r+1)//6,c]^=mul(e,lw)
            else:
                if drop==('link','port')[c]:continue
                Q[5,:,:,1,c]=q=mul(e,w)*(lane<8)
                if c:tg^=X(mul(q,rk).ravel(),0)
                else:W[0,:,:,0,1]^=LT(np.roll(q.transpose(1,0,2).reshape(25,64),8,0).reshape(5,5,64).transpose(1,0,2))
            tg^=X(q[0,0]*rc[r],0)
        if drop!='in%d'%(c+1):q=mul(mul(di,et[0,c]),w)*(lane>=16);W[0,:,:,0,c]^=LT(q);tg^=X((q*st(bytes(128)+pad((AW,AP)[c]))).ravel(),0)
    return Q,W,Bq,tg
def psi(V,Q,W,Bq):
    s=(6,5,5,-1);V,Q,W,Bq=[a.reshape(s) for a in(V,Q,W,Bq)];ch=np.stack([chi(v) for v in V]);return X((mul(Q,ch)^mul(W,V)^mul(Bq,mul(V,V)^V)).reshape(150,-1),0)
for kind in('ok','round','in1','in2','link','port','bit'):
    r=[0,0]
    for _ in range(6):
        V,rk=wit(kind)
        for i,d in enumerate(('',kind)):Q,W,Bq,tg=weights(rk,d);r[i]+=int(X(psi(V,Q,W,Bq),0)==tg)
    print(kind,'target met',r[0],'of 6; with its family deleted',r[1])
t=144;H=np.arange(256);S=np.arange(256+t);P=np.arange(400,1460);V,rk=wit('ok');Q,W,Bq,tg=weights(rk)
F=np.concatenate([V.reshape(150,256),np.random.randint(0,65536,(150,t))],1);LH=lag(H,P);v=psi(ext(F,lag(S,P)),*[ext(a.reshape(150,256),LH) for a in(Q,W,Bq)])
for d in(1053,1054):print('Psi of degree <',d,bool((X(mul(v[:d,None],lag(P[:d],P[1054:])),0)==v[1054:]).all()))
print('sum over H of the interpolant = target',X(X(mul(v[:1054,None],lag(P[:1054],H)),0),0)==tg)
