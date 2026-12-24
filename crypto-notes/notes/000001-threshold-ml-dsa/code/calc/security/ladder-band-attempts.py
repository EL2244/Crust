#!/usr/bin/env python3
"""The circuit with band opening (proofs/band-opening.md, steps 1 to 6), run in the clear at the size of ML-DSA-65.

Use: python3 ladder-band-attempts.py [keys attempts]     (about three minutes)
One process holds all values, so there are no parties, shares or messages. SHAKE, ExpandA and SampleInBall are those of FIPS 204,
and OpenSSL's verifier judges the signatures. The offsets follow A.9 of specs/gyre.md, and w1 comes from its formula in step 2, with no circuit.
Band and verdict read opened values alone. The run judges verdicts and signatures, and not what a view shows of the key.
The circuit at the three pairs of widths of Table 1 and six variants of the first pair run on the same keys, nonces and messages.
Each verdict is compared with that of FIPS 204 on the same nonce, under the narrower ranges of Lemma 2. A signature takes the hints
of step 5, and once more the hints that step 4 of A.7 forms from z. A triple with over 55 hints counts as refused.
"""
import numpy as np, hashlib, sys, collections
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa
q=8380417;N=256;k,l=6,5;eta=4;tau=49;beta=196;g1=1<<19;g2=(q-1)//32;d=13;omega=55
B=g2-beta-1; OFF=g2-8; YO=523776
keys,tries=map(int,sys.argv[1:3]) if len(sys.argv)>2 else (8,2500)
TRUE=[("the circuit",15,13,120),("the circuit",15,12,90),("the circuit",14,13,105)]
FAULTS=["no band on z","no band at the cut","lo lowered by 4,800","B raised by beta","the cut raised by 640"]
FORMS=TRUE+[(f,15,13,120) for f in FAULTS]+[("all masks open, no cap",15,13,2816)]
rng=np.random.default_rng(1)
sh=lambda x,n:hashlib.shake_256(x).digest(n)
brv=lambda i:int(f"{i:08b}"[::-1],2)
zet=[pow(1753,brv(i),q) for i in range(256)]
def intt(w):
    w=list(w);m=256;ln=1
    while ln<256:
        s=0
        while s<256:
            m-=1;z=q-zet[m]
            for j in range(s,s+ln):
                t=w[j];w[j]=(t+w[j+ln])%q;w[j+ln]=z*(t-w[j+ln])%q
            s+=2*ln
        ln*=2
    return [x*8347681%q for x in w]
def expandA(rho):
    A=np.zeros((k,l,N),dtype=np.int64)
    for r in range(k):
        for s in range(l):
            st=hashlib.shake_128(rho+bytes([s,r])).digest(168*8);c=[];i=0
            while len(c)<256:
                z=st[i]|st[i+1]<<8|(st[i+2]&127)<<16;i+=3
                if z<q:c.append(z)
            A[r,s]=intt(c)
    return A
idx=(np.arange(N)[:,None]-np.arange(N)[None,:]); sg=np.where(idx<0,-1,1); idx%=N
neg=lambda p:p[idx]*sg
def big(A): return np.block([[neg(A[r,s]) for s in range(l)] for r in range(k)])%q
def mul(M,y):  # exact: halves of 12 bits in float64
    hi,lo=M; y=y.astype(np.float64); return ((hi@y).astype(np.int64)%q*4096+(lo@y).astype(np.int64))%q
def decomp(r):
    r=r%q;r0=r%(2*g2);r0=np.where(r0>g2,r0-2*g2,r0);sp=(r-r0)==q-1
    return np.where(sp,0,(r-r0)//(2*g2)),np.where(sp,r0-1,r0)
def pack(v,bits):
    bt=((v[:,None]>>np.arange(bits))&1).astype(np.uint8).ravel();return np.packbits(bt,bitorder='little').tobytes()
def ball(ct):
    s=sh(ct,8+400);sb=int.from_bytes(s[:8],'little');c=np.zeros(N,dtype=np.int64);p=8
    for i in range(N-tau,N):
        while s[p]>i:p+=1
        j=s[p];p+=1;c[i]=c[j];c[j]=1-2*((sb>>(i+tau-N))&1)
    return c
def cm(c,v): C=neg(c); return np.concatenate([C@v[i*N:(i+1)*N] for i in range(len(v)//N)])
def enc(ct,z,h):
    y=bytearray(omega+k);i=0
    for r in range(k):
        for j in np.nonzero(h[r*N:(r+1)*N])[0]: y[i]=j;i+=1
        y[omega+r]=i
    return ct+pack(g1-z,20)+bytes(y)
def cuts(form,w1,o,dl):
    b=B+beta if form=="B raised by beta" else B
    L=np.maximum(o+16*beta,16*(OFF-b)-w1);U=np.minimum(o+q-16*beta,16*(OFF+b+1)-w1)
    if form=="lo lowered by 4,800": L=L-4800
    C=np.where(dl>0,16*(g2-dl+1+OFF)-w1,16*(-g2-dl-(w1==0)+1+OFF)-w1)
    if form=="the cut raised by 640": C=C+640
    return L,U,C,(dl!=0)&(C>L)&(C<U)
def band(form,W,Wp,psi,psp,L,U,C,live):
    I=(psi<8*beta+8*(W-1))|(psi>=q-8*beta); lo=psp-16*(Wp-1)
    J=(lo<L)|(psp>=U)|(live&(lo<C)&(C<=psp))
    if form=="no band on z": I=I&False
    if form=="no band at the cut": J=(lo<L)|(psp>=U)
    if form=="all masks open, no cap": I,J=I|True,J|True
    return I,J
def refused(pub,msg,ct,z,h):
    if h.sum()>omega: return True
    try: pub.verify(enc(ct,z,h),msg)
    except InvalidSignature: return True
    return False
st=[collections.Counter() for _ in FORMS];Ks=[[] for _ in FORMS];stock=fitting=0
for _ in range(keys):
    rho=rng.bytes(32);A=expandA(rho);M=big(A);M=((M>>12).astype(np.float64),(M&4095).astype(np.float64))
    s1=rng.integers(-4,5,l*N);s2=rng.integers(-4,5,k*N);t=(mul(M,s1)+s2)%q
    t0=t%(1<<d);t0=np.where(t0>(1<<(d-1)),t0-(1<<d),t0);t1=(t-t0)>>d
    pk=rho+pack(t1,10);tr=sh(pk,64);pub=mldsa.MLDSA65PublicKey.from_public_bytes(pk)
    for _ in range(tries):
        msg=rng.bytes(32);mu=sh(tr+b"\0\0"+msg,64)
        xi=rng.integers(0,q,l*N);y=xi//8-YO;m0=rng.integers(0,1<<15,l*N);mp0=rng.integers(0,1<<13,k*N);u=rng.integers(0,16,k*N);R=rng.integers(0,q,k*N)
        w=mul(M,y);x=(16*(w+OFF)+u)%q;D=(x-R)%q;th=(q-D)>>8;o=D+(th<<8)-q
        wrap=(R>>8)>=th;X=D+R-q*wrap                     # the lift of x into [o, o+q)
        assert ((X>=o)&(X<o+q)&((X-x)%q==0)).all()
        w1=(u-X)%16;ct=sh(mu+pack(w1,4),48);c=ball(ct);cs1,cs2,dl=cm(c,s1),cm(c,s2),cm(c,t0)
        # FIPS 204 on the same y, with the key
        f1,_=decomp(w);fc=ball(sh(mu+pack(f1,4),48));fz=y+cm(fc,s1);fr=w-cm(fc,s2);fr1,fr0=decomp(fr)
        fh=decomp(fr+cm(fc,t0))[0]!=fr1
        fok=np.abs(fz).max()<g1-beta and np.abs(fr0).max()<g2-beta and fh.sum()<=omega
        fP=16*(fr0+OFF)+u-f1;fL=np.maximum(o+16*beta,16*(OFF-B)-f1);fU=np.minimum(o+q-16*beta,16*(OFF+B+1)-f1);fphi=8*(fz+YO)+xi%8
        fits=bool(fok and ((fP>=fL)&(fP<fU)).all() and ((fphi>=8*beta)&(fphi<q-8*beta)).all())
        stock+=bool(fok);fitting+=fits;seen={}
        for (form,a,b,K0),s,K in zip(FORMS,st,Ks):
            W,Wp=1<<a,1<<b;m,mp=m0%W,mp0%Wp
            psi=(xi+8*cs1+8*m)%q;psp=(x-16*cs2+16*mp)%q     # opened
            L,U,C,live=cuts(form,w1,o,dl);I,J=band(form,W,Wp,psi,psp,L,U,C,live);K.append(int(I.sum()+J.sum()))
            if K[-1]>K0: s["stop"]+=1;continue
            ph=np.where(I,(psi-8*m)%q,psi);P=np.where(J,(psp-16*mp)%q,psp)      # masks read on the band alone
            okz=(~I|((ph>=8*beta)&(ph<q-8*beta))).all();okr=(~J|((P>=L)&(P<U))).all()
            h=live&np.where(dl>0,P>=C,P<C);acc=bool(okz and okr and h.sum()<=omega)
            s["acc"]+=acc;s["more"]+=acc and not fits;s["stock"]+=acc and not fok;s["less"]+=fits and not acc
            if acc:
                z=((psi-8*m)%q)//8-YO
                s["same"]+=bool(fits and (z==fz).all() and (h==fh).all())
                if "h" not in seen: seen["h"]=decomp(mul(M,z)-cm(c,t1<<d))[0]!=w1      # z is the same in all forms that accept
                for name,hint in (("refused",h),("refused from z",seen["h"])):
                    if (key:=hint.tobytes()) not in seen: seen[key]=refused(pub,msg,ct,z,hint)
                    s[name]+=seen[key]
print("%d attempts: FIPS 204 signs %d, and %d of these fit the narrower ranges"%(keys*tries,stock,fitting))
good=True
for (form,a,b,K0),s,K in zip(FORMS,st,Ks):
    wrong=s["more"]+s["less"]+s["refused"]
    ok=wrong>0 if form in FAULTS else wrong+s["refused from z"]==0 and s["same"]==s["acc"]>0
    good&=ok
    print("%s %s, %d and %d bits: stopped %d, accepted %d; verdicts unlike FIPS 204 under the narrower ranges: accepted %d (%d of them fail its own tests), rejected %d; its signature %d; refused by OpenSSL %d, with hints from z %d; band: mean %.1f, largest %d"
          %("ok  " if ok else "FAIL",form,a,b,s["stop"],s["acc"],s["more"],s["stock"],s["less"],s["same"],s["refused"],s["refused from z"],np.mean(K),max(K)))
sys.exit(0 if good else 1)
