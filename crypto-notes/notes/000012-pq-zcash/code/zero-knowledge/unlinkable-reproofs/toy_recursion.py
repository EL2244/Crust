# Toy recursive build: two child slots, Check = the circuit's own child block, padded challenges.
# Toy parameters (31-bit field, 2 queries, a toy hash). It tests structure, not security.
# Of the four hashes, 'const' and 'zero' are constant and 'last' returns its last input. Those three are not binding, so damaged
# children are expected to pass under them. Under all four, an admitted child must satisfy the circuit.
import numpy as np, hashlib, sys
P=2013265921; G=31
m,l,t,N,e=128,256,2,1024,2
k=l+t; k2=2*k+l-2; a=2*m+2; LN=10; NR,NB,NP=16,9,8; na=NR+NB+NP; SL=2
MODE='cube'
inv=lambda x:pow(x,P-2,P)
root=lambda n:pow(G,(P-1)//n,P)
def ntt(A,w):
    A=A.copy(); n=A.shape[-1]; b=n.bit_length()-1
    idx=np.array([int(format(i,'0%db'%b)[::-1],2) for i in range(n)]); A=A[...,idx]; s=1
    while s<n:
        ws=pw(pow(w,n//(2*s),P),s); A=A.reshape(A.shape[:-1]+(n//(2*s),2,s))
        u=A[...,0,:]; v=A[...,1,:]*ws%P; A=np.stack([(u+v)%P,(u-v)%P],-2).reshape(A.shape[:-3]+(n,)); s*=2
    return A
def pw(x,n,s=1):
    o=np.empty(n,dtype=np.int64)
    for i in range(n): o[i]=s; s=s*x%P
    return o
pad=lambda A,n:np.concatenate([A,np.zeros(A.shape[:-1]+(n-A.shape[-1],),dtype=np.int64)],-1)
interpH=lambda A:ntt(A,inv(root(l)))*inv(l)%P
evalL=lambda C:ntt(pad(C,N)*pw(G,N)%P,root(N))
interpL=lambda A:ntt(A,inv(root(N)))*inv(N)%P*pw(inv(G),N)%P
def eqv(r):
    v=np.array([1],dtype=np.int64)
    for x in r: v=np.concatenate([v*(1-x+P)%P,v*x%P])
    return v
dot=lambda u,v:int((u*v%P).sum()%P)
class W:   # wire: linear combination, value, coin taint, mask of rho variables (-1 = degree above one)
    __slots__=('c','v','t','d','g')
    def __init__(s,c,v,t=0,d=0,g=1): s.c,s.v,s.t,s.d,s.g=c,v%P,t,d,g if t else 1   # g: formal degree in coins, hash outputs and child wires
    def __add__(s,o):
        if isinstance(o,int): o=W({0:o%P},o)
        c=dict(s.c)
        for i,x in o.c.items(): c[i]=(c.get(i,0)+x)%P
        return W(c,s.v+o.v,s.t|o.t,-1 if -1 in(s.d,o.d) else s.d|o.d,max(s.g,o.g))
    def sc(s,x): return W({i:y*x%P for i,y in s.c.items()},s.v*x,s.t,s.d,s.g)
    def __sub__(s,o): return s+(-o if isinstance(o,int) else o.sc(-1))
def lsum(ws):
    c={};v=t_=d=0
    for w in ws:
        for i,x in w.c.items(): c[i]=(c.get(i,0)+x)%P
        v+=w.v;t_|=w.t;d=-1 if -1 in(d,w.d) else d|w.d
    return W(c,v,t_,d)
class B:
    def __init__(s,pub):
        s.A=[];s.Bv=[];s.rows=[];s.half=None;s.blk='pub';s.own={};s.asserts=[]
        s.one=s.adv(1); s.rows.append((s.one.c,'pub','pub')); s.pub=[]
        for v,t_,d in pub: w=s.adv(v,t_); w.d=d; s.pub.append(w); s.rows.append((w.c,'pub','pub'))
    def gate(s,x,y): s.A.append(x%P);s.Bv.append(y%P); return len(s.A)-1
    def col(s,kind,g): c=3*g+kind; s.own[c]=s.blk; return c
    def adv(s,v,t_=0):
        v=int(v)
        if s.half is None: s.half=s.gate(v,0); return W({s.col(0,s.half):1},v,t_)
        g=s.half;s.half=None;s.Bv[g]=v%P; return W({s.col(1,g):1},v,t_)
    def mul(s,x,y):
        g=s.gate(x.v,y.v)
        for kk,z in((0,x),(1,y)): c=dict(z.c); c[s.col(kk,g)]=P-1; s.rows.append((c,'def',s.blk))
        return W({s.col(2,g):1},x.v*y.v,x.t|y.t,-1 if(-1 in(x.d,y.d) or x.d&y.d) else x.d|y.d,x.g+y.g)
    def zero(s,x,name): s.rows.append((x.c,'assert',s.blk)); s.asserts.append((name,s.blk,x.t,x.v))
    def ab(s,st,v):   # hash step, multiplication gates only
        u=st+v+7; c=s.mul(s.mul(u,u),u); c.g=1
        return {'cube':c,'const':c.sc(0)+5,'last':c.sc(0)+v,'zero':c.sc(0)}[MODE]
    def chain(s,tag,vs,st=None):
        st=s.one.sc(tag) if st is None else st
        for v in vs: st=s.ab(st,v)
        return st
def nab(st,v):
    u=(st+v+7)%P
    return {'cube':lambda:u*u%P*u%P,'const':lambda:u*0+5,'last':lambda:u*0+v,'zero':lambda:u*0}[MODE]()
def nchain(st,vs):
    for v in vs: st=nab(st,v)
    return st
def colvec(col,lag): return (pad(np.array(col,dtype=np.int64),1<<NB)[:,None]*np.array(lag,dtype=np.int64)[None,:]%P).reshape(-1)
def child(b,x,o,on,M):
    "child block: reads x, o, on; returns claims (kind, descriptor, value) and their native tensors"
    A=lambda v:[b.adv(z) for z in v]
    rho,y,T,rt,p,q=A(o['rho']),b.adv(o['y']),A(o['T']),b.adv(o['root']),A(o['p']),A(o['q'])
    X=[x]+rho+[y]; st=b.chain(1,X+T+[rt]); al=[]
    for i in range(2*m): st=b.ab(st,i+1); al.append(st)
    xi=st=b.ab(st,0); st=b.chain(0,p+q,st)
    acc=X[-1]
    for z in X[-2::-1]+[b.one]: acc=b.mul(acc,xi)+z
    b.zero(b.mul(on,lsum(q[0::l]).sc(l)-b.mul(acc,xi)),'sum')
    xs=[xi]
    for i in range(NR-1): xs.append(b.mul(xs[-1],xs[-1]))
    rv=pw(xi.v,1<<NR,xi.v); rM=M.left(rv) if M else None; cl=[]; nat=[]; Hs=[int(z) for z in pw(root(l),l)]
    def horner(c,z):
        r=c[-1]
        for u in c[-2::-1]: r=b.mul(r,z)+u
        return r
    for j in range(t):
        st=b.ab(st,j+1); bits=[b.adv(st.v>>i&1) for i in range(31)]
        for u in bits: b.zero(b.mul(u,u-1),'bit')
        b.zero(lsum([u.sc(1<<i) for i,u in enumerate(bits)])-st,'bits')
        b.zero(b.mul(b.mul(b.mul(bits[27],bits[28]),b.mul(bits[29],bits[30])),lsum(bits[:27])),'canon')
        Y,path=A(o['leaf'][j]),A(o['path'][j]); d=b.chain(2,Y); z=b.one.sc(G)
        for i in range(LN):
            s_=b.mul(bits[i],path[i]-d); d=b.chain(3+i,[d+s_,path[i]-s_]); z=b.mul(z,bits[i].sc(pow(root(N),1<<i,P)-1)+1)
        b.zero(b.mul(on,d-rt),'path')
        u=[Y[i]-lsum([b.mul(T[i+c],Y[a+c]) for c in range(e)]) for i in range(a)]
        b.zero(b.mul(on,horner(p,z)-u[2*m]-lsum([b.mul(al[i],u[i]) for i in range(2*m)])),'p')
        col=u[:2*m]+[b.mul(u[i],u[m+i]) for i in range(m)]
        pre=[b.one];suf=[b.one]
        for i in range(l-1): pre.append(b.mul(pre[-1],z-Hs[i])); suf.append(b.mul(suf[-1],z-Hs[l-1-i]))
        lag=[b.mul(pre[i],suf[l-1-i]).sc(Hs[i]*inv(l)) for i in range(l)]
        cv=colvec([w.v for w in col],[w.v for w in lag]); h=b.adv(dot(rM,cv) if M else 0)
        b.zero(b.mul(on,horner(q,z)-u[2*m+1]-h),'q')
        cl.append(('col',(on,xs,col,lag),b.mul(on,h))); nat.append((rv*on.v%P,cv))
    rr=[w.v for w in rho]; cl.append(('pt',(on,rho),b.mul(on,y))); nat.append((eqv(rr[:NR])*on.v%P,eqv(rr[NR:])))
    return cl,nat,[st,on]
def E(b,kind,D,rho):
    def fold(v,r):
        for x in r:
            v=v+[b.one.sc(0)]*(len(v)%2); v=[v[i]+b.mul(x,v[i+1]-v[i]) for i in range(0,len(v),2)]
        return v[0]
    r=D[0]
    if kind=='pt':
        for x,z in zip(D[1],rho): r=b.mul(r,b.mul(x,z).sc(2)-x-z+1)
        return r
    r=b.mul(r,D[1][0])
    for x,z in zip(D[1],rho[:NR]): r=b.mul(r,b.mul(z,x-1)+1)
    return b.mul(b.mul(r,fold(D[3],rho[NR:NR+NP])),fold(D[2],rho[NR+NP:]))
class Mat:
    def __init__(s,b):
        R=[];C=[];V=[]
        for i,(c,_,_) in enumerate(b.rows):
            for j,v in sorted(c.items()):
                if v: g=j//3; R.append(i);C.append(((j%3)*m+g//l)*l+g%l);V.append(v)
        s.R,s.C,s.V=[np.array(z,dtype=np.int64) for z in(R,C,V)]
        s.id=hashlib.sha256(s.R.tobytes()+s.C.tobytes()+s.V.tobytes()).hexdigest()[:16]
    def left(s,r): o=np.zeros(1<<(NB+NP),dtype=np.int64); np.add.at(o,s.C,s.V*r[s.R]%P); return o%P
    def right(s,c): o=np.zeros(1<<NR,dtype=np.int64); np.add.at(o,s.R,s.V*c[s.C]%P); return o%P
    def mle(s,rho): return dot(s.left(eqv(rho[:NR])),eqv(rho[NR:]))
NULL=dict(rho=[0]*na,y=0,T=[0]*(a+e-1),root=0,p=[0]*k,q=[0]*k2,leaf=[[0]*(a+e)]*t,path=[[0]*LN]*t)
true=lambda M,cl,nat:all(dot(M.left(r),c)==y.v for(_,_,y),(r,c) in zip(cl,nat))
def alone(M,x,o):
    b=B([]); on,xw=b.adv(1),b.adv(x); b.iface=[(on,xw)]; b.blk='c0'; b.half=None; return (b,)+child(b,xw,o,on,M)
size=lambda v:[size(u) for u in v] if isinstance(v,list) else 0
sized=lambda o:all(size(o[f])==size(v) for f,v in NULL.items())   # the lengths of p and q are their degree bounds
def Check(M,x,o):
    if not sized(o): return False
    b,cl,nat,_=alone(M,x,o)
    return all(v==0 for *_,v in b.asserts) and true(M,cl,nat)
def shape(b,i):  # rows of child block i with wires renamed; fails on any foreign wire
    on,xw=b.iface[i]; nm={0:-1,min(on.c):-2,min(xw.c):-3}; own=sorted(c for c,o in b.own.items() if o=='c%d'%i)
    nm.update({c:c-own[0] for c in own})
    return hashlib.sha256(repr([sorted((nm[j],v) for j,v in c.items()) for c,_,k_ in b.rows if k_=='c%d'%i]).encode()).hexdigest()[:12]
base=lambda w:(w[0]*w[1]%P*w[1]+w[2])%P
def c_in(b,x,inp,M):
    b.blk='phi'; w=[b.adv(z) for z in inp.get('w',[0,0,0])]; kids=inp.get('kids',[])
    on=[b.adv('w' in inp)]+[b.adv(i<len(kids)) for i in range(SL)]; xs=[b.adv(kids[i][0] if i<len(kids) else 0) for i in range(SL)]
    for u in on: b.zero(b.mul(u,u-1),'on')
    b.zero(lsum([b.mul(u,v) for u,v in zip(on,[b.mul(b.mul(w[0],w[1]),w[1])+w[2]]+xs)])-x,'phi')
    iface=list(zip(on[1:],xs)); cl=[];nat=[];bind=[]
    for i in range(SL):
        b.blk='c%d'%i; b.half=None; c,n_,s_=child(b,xs[i],kids[i][1] if i<len(kids) else NULL,on[i+1],M); cl+=c;nat+=n_;bind+=s_
    return cl,nat,bind,iface
def accumulate(M,x,cl,nat,bind,coins):
    Tp,pd,sp=coins; y1=[(pd[i]+sum(Tp[i+c]*sp[c] for c in range(e)))%P for i in range(na)]
    st=nchain(21,[x]+[w.v for w in bind]+[c[2].v for c in cl]+Tp+[nchain(20,y1+sp)]); e0=st; rho=[];msg=[]
    U=[r*pow(e0,i,P)%P for i,(r,_) in enumerate(nat)]; V=[M.right(c) for _,c in nat]
    for i in range(na):
        if i==NR: U=[sum(int(u[0])*c%P for u,(_,c) in zip(U,nat))%P]; V=[M.left(eqv(rho))]
        g0=sum(dot(u[0::2],v[0::2]) for u,v in zip(U,V))%P; g2=sum(dot((u[1::2]-u[0::2])%P,(v[1::2]-v[0::2])%P) for u,v in zip(U,V))%P
        st=nchain(st,[g0,g2]); r=(st+pd[i])%P; rho.append(r); msg.append((g0,g2))
        f=lambda u:(u[0::2]+r*((u[1::2]-u[0::2])%P))%P; U=[f(u) for u in U]; V=[f(v) for v in V]
    return rho,msg
def build(M,x,inp,coins,rnd=None,leak=None):
    "returns (builder, X, admitted); leak plants a forbidden read, as a control for the flow check"
    b0=B([(x,0,0)]); cl,nat,bind,_=c_in(b0,b0.pub[0],inp,M)
    adm=all(v==0 for *_,v in b0.asserts) and (M is None or true(M,cl,nat))
    rho,msg=accumulate(M,x,cl,nat,bind,coins) if M else ([0]*na,[(0,0)]*na); y=M.mle(rho) if M else 0
    if rnd: rho=[int(z) for z in rnd.integers(0,P,na)]; msg=[tuple(int(u) for u in z) for z in rnd.integers(0,P,(na,2))]
    b=B([(x,0,0)]+[(r,1,1<<i) for i,r in enumerate(rho)]+[(y,1,0)]); X=b.pub
    cl,nat,bind,b.iface=c_in(b,X[0],inp,M); b.blk='acc'; b.half=None; R=X[1:-1]
    Tp,pd,sp=[[b.adv(z,f) for z in v] for v,f in zip(coins,(5,3,3))]   # taint bits: 1 coin, 2 pad or salt, 4 key
    y1=[pd[i]+lsum([b.mul(Tp[i+c],sp[c]) for c in range(e)]) for i in range(na)]
    # The key may reach h' through y1, and the pad and salt may reach the challenges through the digest dd.
    # So the marks are cleared on those wires, and a mark that arrives by any other route fails the flow check.
    for u in y1: u.t=3
    dd=b.chain(20,y1+sp+(Tp[:1] if leak=='key' else [])); b.flow=[dd.t&4]; dd.t=1
    st=e0=b.chain(21,[X[0]]+bind+[c[2] for c in cl]+Tp+[dd]+(pd[:1] if leak=='pad' else []))
    Es=[E(b,kd,D,R) for kd,D,_ in cl]; b.deg=[z.d for z in Es]; U=Es[-1]; c=cl[-1][2]
    for z,(_,_,yy) in list(zip(Es,cl))[-2::-1]: U=b.mul(U,e0)+z; c=b.mul(c,e0)+yy
    for i in range(na):
        g0,g2=b.adv(msg[i][0],1),b.adv(msg[i][1],1); st=b.chain(0,[g0,g2],st); b.flow.append(st.t&2 or st.d); b.zero(st+pd[i]-R[i],'rho')
        c=b.mul(b.mul(g2,R[i])+c-g0.sc(2)-g2,R[i])+g0
    fin=b.mul(X[-1],U)-c; b.zero(fin,'final'); g=sum(pow(e0.v,i,P)*z[2].v for i,z in enumerate(cl))%P
    for r,(g0,g2) in zip(rho,msg): g=(g0+(g-2*g0-g2)*r+g2*r*r)%P
    b.ident=(fin.g,g==c.v and U.v==sum(pow(e0.v,i,P)*z.v for i,z in enumerate(Es))%P)
    assert len(b.A)<=m*l and len(b.rows)<=1<<NR
    return b,[w.v for w in X],adm
def wit(b): return pad(np.array(b.A,dtype=np.int64),m*l).reshape(m,l),pad(np.array(b.Bv,dtype=np.int64),m*l).reshape(m,l)
def sat(M,X,Wt):
    z=pad(np.concatenate([Wt[0],Wt[1],Wt[0]*Wt[1]%P]).reshape(-1),1<<(NB+NP))
    return bool((M.right(z)==pad(np.array([1]+X,dtype=np.int64),1<<NR)).all())
def rows(Wt,mask):
    C=pad(interpH(np.concatenate(Wt)),k); C[:,l:]=(C[:,l:]+mask)%P; C[:,:t]=(C[:,:t]-mask)%P; return C
def msgs(M,C,g0,g1,al,xi):
    U=evalL(C); R=evalL(interpH(M.left(pw(xi,1<<NR,xi)).reshape(-1,l)[:3*m]))
    F=(R*np.concatenate([U,U[:m]*U[m:]%P])%P).sum(0)%P
    return (g0+(C*np.array(al)[:,None]%P).sum(0))%P,(g1+interpL(F)[:k2])%P
def iopcoins(rng):
    g1=rng.integers(0,P,k2); g1[0]=(-g1[l::l].sum())%P
    return rng.integers(0,P,(2*m,t)),rng.integers(0,P,k),g1
def prove(M,X,Wt,rng):
    mask,g0,g1=iopcoins(rng); T=rng.integers(0,P,a+e-1); S=rng.integers(0,P,(e,N)); C=rows(Wt,mask)
    U=np.concatenate([evalL(C),evalL(g0)[None],evalL(g1)[None]])
    Y=np.concatenate([(U+sum(T[c:c+a,None]*S[c][None]%P for c in range(e)))%P,S]); D=[nchain(np.full(N,2),Y)]
    for i in range(LN): D.append(nchain(np.full(len(D[-1])//2,3+i),[D[-1][0::2],D[-1][1::2]]))
    T=[int(z) for z in T]; st=nchain(1,X+T+[int(D[-1][0])]); al=[]
    for i in range(2*m): st=nab(st,i+1); al.append(st)
    xi=st=nab(st,0); p,q=msgs(M,C,g0,g1,al,xi); p=[int(z) for z in p];q=[int(z) for z in q]; st=nchain(st,p+q); J=[]
    for j in range(t): st=nab(st,j+1); J.append(st%N)
    return dict(rho=X[1:-1],y=X[-1],T=T,root=int(D[-1][0]),p=p,q=q,leaf=[[int(z) for z in Y[:,j]] for j in J],path=[[int(D[i][(j>>i)^1]) for i in range(LN)] for j in J])
def acoins(rng,kind='rand'):
    f={'rand':lambda n:[int(z) for z in rng.integers(0,P,n)],'zero':lambda n:[0]*n,'bit':lambda n:[int(z) for z in rng.integers(0,2,n)]}[kind]
    return f(na+e-1),f(na),f(e)
def derive(M,x,inp,rng,kind='rand'):
    if not all(sized(o) for _,o in inp.get('kids',[])): return False,False,None
    b,X,adm=build(M,x,inp,acoins(rng,kind)); assert Mat(b).id==M.id
    s=sat(M,X,wit(b)); return adm,s,(prove(M,X,wit(b),rng) if adm else None)
def structure_checks(b):
    from collections import Counter
    print(' gates',len(b.A),'of',m*l,'rows',len(b.rows),'of',1<<NR,Counter(r[2] for r in b.rows))
    print(' assertion rows that read coins:',Counter((n,k_) for n,k_,t_,_ in b.asserts if t_),'; other assertion rows in acc:',sum(1 for n,k_,t_,_ in b.asserts if k_=='acc' and not t_))
    print(' every E multilinear in all',na,'variables:',all(d==(1<<na)-1 for d in b.deg))
    print(" h' reads the key only through pad+T's', challenges read pad, salt and rho only through d' and messages:",not any(b.flow))
    caught=lambda leak:any(build(None,0,{},acoins(None,'zero'),leak=leak)[0].flow)
    print(" controls (expected True): that check catches h' reading the key",caught('key'),'and a challenge reading the pad',caught('pad'))
    pubc={c:i for i,w in enumerate(b.pub) for c in w.c}; bad=0
    for c,_,blk in b.rows:
        for j in c:
            o=b.own[j]
            if blk=='phi': bad+=not(o=='phi' or j==0 or pubc.get(j)==0)
    print(' reads of the application block outside its wires:',bad,'; slot 0, slot 1, Check have the same rows:',shape(b,0)==shape(b,1)==shape(alone(None,0,NULL)[0],0))
def replay(M,x,inp,rng):
    "two witnesses of one IOP statement"
    b,X,_=build(M,x,inp,acoins(rng)); W0=wit(b); W1=[z.copy() for z in W0]
    g=len(b.A); W1[0].reshape(-1)[g:]=rng.integers(0,P,m*l-g); W1[1].reshape(-1)[g:]=rng.integers(0,P,m*l-g); assert sat(M,X,W1)
    mask,g0,g1=iopcoins(rng); al=rng.integers(0,P,2*m); xi=int(rng.integers(0,P)); J=[5,900]; C0=rows(W0,mask); p,q=msgs(M,C0,g0,g1,al,xi)
    z=[G*pow(root(N),j,P)%P for j in J]; d=(evalL(C0)-evalL(rows(W1,mask*0)))[:,J]%P*np.array([inv(pow(u,l,P)-1) for u in z])%P
    m1=(d[:,1]-d[:,0])%P*inv(z[1]-z[0])%P; C1=rows(W1,np.stack([(d[:,0]-m1*z[0])%P,m1],1)); p1,q1=msgs(M,C1,g0*0,g1*0,al,xi)
    h0,h1=(p-p1)%P,(q-q1)%P
    print(' replay under a second witness: columns',bool((evalL(C0)[:,J]==evalL(C1)[:,J]).all() and (evalL(g0)[J]==evalL(h0)[J]).all() and (evalL(g1)[J]==evalL(h1)[J]).all()),'mask sums to zero',int(h1[::l].sum()%P)==0)
    al2=rng.integers(0,P,2*m); p2,_=msgs(M,C0,g0,g1,al2,xi); v=pad((p-p2)%P,2*l); leak=ntt((v[:l]+v[l:])%P,root(l))
    print(' same coins, two challenges: p-p\' on H equals a combination of witness rows:',bool((leak==(np.concatenate(W0)*((al-al2)%P)[:,None]%P).sum(0)%P).all()))
if __name__=='__main__':
    for MODE in sys.argv[1:] or['cube','const','last','zero']:
        rng=np.random.default_rng(1); print('hash',MODE)
        b,_,_=build(None,0,{},acoins(rng)); M=Mat(b); structure_checks(b)
        w=[3,5,11]; x=base(w); _,s,o0=derive(M,x,{'w':w},rng); print(' fresh: sat',s,'Check',Check(M,x,o0))
        o=o0
        for d,kind in enumerate(['rand','zero','bit']):
            ad,s,o=derive(M,x,{'kids':[(x,o)]},rng,kind); print(' re-proof depth',d+1,'coins',kind,'admitted',ad,'sat',s,'Check',Check(M,x,o))
        ad,s,o2=derive(M,2*x%P,{'kids':[(x,o),(x,o0)]},rng); print(' merge',ad,s,Check(M,2*x%P,o2))
        bb,cl,nat,_=alone(M,x,o); ok=0
        for kind in['rand','bit']*3:
            r=acoins(rng,kind)[1]; R=[bb.adv(z) for z in r]
            ok+=all(E(bb,kd,D,R).v==dot(u,eqv(r[:NR]))*dot(c,eqv(r[NR:]))%P for(kd,D,_),(u,c) in zip(cl,nat))
        print(' E equals the extension of the native weight vector at',ok,'of 6 points')
        print(' formal degree of the last row, formulas at random messages and points:',build(M,2*x%P,{'kids':[(x,o),(x,o0)]},acoins(rng),rng)[0].ident)
        replay(M,x,{'w':w},rng)
        for z in dict(o,p=o['p']+[0]),dict(o,q=o['q']+[0]),dict(o,leaf=o['leaf'][:1]): assert not Check(M,x,z) and not derive(M,x,{'kids':[(x,z)]},rng)[0]
        agree=0;acc=0;n=0
        for key in['rho','y','T','root','p','q','leaf','path','x']:
            z={kk:(v if not isinstance(v,list) else [list(u) if isinstance(u,list) else u for u in v]) for kk,v in o.items()}; xx=x
            if key=='x': xx=x+1
            elif key in('y','root'): z[key]=(z[key]+1)%P
            elif key in('leaf','path'): z[key][1][3]=(z[key][1][3]+1)%P
            else: z[key][5]=(z[key][5]+1)%P
            ck=Check(M,xx,z); bb,X,ad=build(M,xx,{'kids':[(xx,z)]},acoins(rng)); s=sat(M,X,wit(bb)); n+=1; agree+=(ck==ad and (s or not ad)); acc+=ck
        print(' damaged children:',n,'Check = admitted and admitted implies satisfied:',agree,'accepted:',acc,'(expected 0)' if MODE=='cube' else '(this hash is not binding, so some are expected)')
