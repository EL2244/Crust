# Field, oracle, circuits and one verifier text (run both outside and inside circuits)
import random, os, numpy as np
P=int(os.environ.get('TP',2**61-1))
M1,M2,TQ,DD,GR=5,6,2,7,2          # rows 2^M1, k=2^M2, TQ strata of 2^DD columns, grinding bits
M=M1+M2; NW=1<<M; K=1<<M2; N=TQ<<DD; E=(N-K)//3; NV=2*M+4; LAST=2*M+4; QS=M+M1+4
inv=lambda a:pow(a%P,P-2,P)
A=lambda l:np.array(list(l),dtype=object)
def eqt(r):
    t=A([1])
    for x in r: t=np.concatenate([t*(1-x)%P,t*x%P])
    return t                        # low index bit first
fold=lambda v,x:(v[0::2]+x*(v[1::2]-v[0::2]))%P
dot=lambda a,b:int((a*b).sum()%P)
VM=A([pow(x,j,P) for j in range(K) for x in range(1,N+1)]).reshape(K,N)
enc=lambda rows:rows.dot(VM)%P
class Oracle:
    def __init__(s,seed,bits=None,b=61): s.r=random.Random(seed); s.D={}; s.bits=bits or {}; s.b=b; s.mon=None
    def nb(s,t,n): return s.bits.get((t,n),s.bits.get(t,s.b if t!='kdf' else 61))
    def out(s,z,y):
        t,n,_=z; d=y[0]%(1<<s.nb(t,n))
        if t in('step','fold'): return (d,y[0])+((y[1]%(1<<GR),)+tuple(y[1]>>(GR+i)&1 for i in range(TQ*DD)) if (t,n)==('step',QS) else ())
        if t=='td': return (d,y[1]%(1<<s.nb(t,n)))
        return (d,)
    def __call__(s,t,n,w):
        z=(t,n,tuple(w)); e=s.D.get(z)
        if e is None:
            y=s.out(z,(s.r.randrange(P),s.r.randrange(P)))
            e=(y,len(s.D)); s.D[z]=e
            if s.mon: s.mon(z,e[0])
        return e[0]
class V:
    __slots__='v','l'
    def __init__(s,v,l=None): s.v=v%P; s.l=l
    def __add__(s,o):
        if type(o) is int: o=V(o,{0:o%P} if s.l is not None else None)
        if s.l is None: return V(s.v+o.v)
        d=dict(s.l)
        for k,c in o.l.items(): d[k]=(d.get(k,0)+c)%P
        return V(s.v+o.v,d)
    def __mul__(s,c): return V(s.v*c,None if s.l is None else {k:x*c%P for k,x in s.l.items()})
    def __sub__(s,o): return s+o*-1
class Cx:
    def __init__(s,O,setup=False): s.O=O;s.su=setup;s.W=[1,0,0,0];s.R=[];s.rows=[];s.lam=[];s.g=[];s.ok=True;s.links=[];s.mark={}
    def k(s,c): return V(c,{0:c%P} if s.su else None)
    def w(s,v): s.W.append(v%P); return V(v,{len(s.W)-1:1} if s.su else None)
    def enf(s,a,b,c):
        if s.su: s.rows.append((a.l,b.l,c.l))
        elif (a.v*b.v-c.v)%P: s.ok=False
    def mul(s,a,b): c=s.w(a.v*b.v); s.enf(a,b,c); return c
    def eq(s,a,b): s.enf(a-b,s.k(1),s.k(0))
    def bit(s,v): b=s.w(v); s.enf(b,b,b); return b
    def pub(s,i,a): s.W[i]=a.v; s.eq(V(a.v,{i:1} if s.su else None),a)
    def show(s,a): s.R.append(a.v); s.lam.append(a.l); return len(s.R)-1
    def gate(s,t,n,x,name=None):
        i=len(s.R); w=[a.v for a in x]; y=[s.w(v) for v in s.O(t,n,w)]
        for a in x+y: s.show(a)
        s.g.append((t,n,i,len(x),len(y)));
        if name: s.mark[name]=len(s.g)-1
        return y
    def eqtab(s,r):
        t=[s.k(1)]
        for j,x in enumerate(r):
            hi=[x if j==0 else s.mul(e,x) for e in t]; t=[e-h for e,h in zip(t,hi)]+hi
        return t
    def eqp(s,a,b):
        u=None
        for x,y in zip(a,b):
            f=s.mul(x,y)*2-x-y+1; u=f if u is None else s.mul(u,f)
        return u
    def dot(s,a,b):
        t=s.k(0)
        for x,y in zip(a,b): t=t+s.mul(x,y)
        return t
PLEN=1+2*M+2+2*M+K+1+TQ*((1<<M1)+DD)
def verify(c,key,x,lam,pf,hint,tag=''):
    "x=(h,id,rank); hint('v0',xs)->v0, hint('v',xs,s,al)->(v1,v2). Returns last state, claim data"
    it=iter(pf); rd=lambda n:[c.w(next(it)) for _ in range(n)]
    kk=c.gate('kdf',0,[x[2],key])[0]; S=[key,0]
    def step(m,name=None):
        S[1]+=1; y=c.gate('step',S[1],[kk,S[0]]+m,name); S[0]=y[0]; return y
    step(list(x)+[lam]); root=rd(1); r=step(root)[1]; cl=c.k(0); xs=[]; xp=[]
    for i in range(M):
        h=rd(2); y=step(h)[1]; xs.append(y); xp.append(len(c.R)-1)
        cl=cl-c.mul(r,h[0]+h[1])+c.mul(y,h[0]+c.mul(y,h[1]))
        if i<M-1: r=c.mul(r,r)
    ab=rd(2); al=step(ab)[1]; a2=c.mul(al,al); a3=c.mul(a2,al); a4=c.mul(a2,a2)
    v0=c.w(hint('v0',[u.v for u in xs])); e4=c.eqtab(xs[:2])
    cl=c.mul(ab[0],ab[1])-cl+c.mul(al,ab[0])+c.mul(a2,ab[1])+c.mul(a3,v0)+c.mul(a4,e4[0]+c.dot(e4[1:],x))
    s=[]
    def rnd(cl,name=None):
        h=rd(2); y=step(h,name)[1]; s.append(y); return h[0]+c.mul(y,cl-h[0]*2-h[1]+c.mul(y,h[1]))
    for i in range(M1): cl=rnd(cl)
    f=rd(K); y=step(f+rd(1)); c.eq(y[2],c.k(0)); er=c.eqtab(s); top=[]
    for j in range(TQ):
        b=y[3+j*DD:3+(j+1)*DD]; ix=c.k(j<<DD)
        for i,u in enumerate(b): ix=ix+u*(1<<i)
        col=rd(1<<M1); cur=c.gate('tree',0,[kk]+col+[ix])[0]
        for i in range(DD):
            sb=rd(1)[0]; d=c.mul(b[i],sb-cur); l,rr=cur+d,sb-d
            if i<DD-1: cur=c.gate('tree',i+1,[kk,l,rr])[0]
            else: top+=[l,rr]
        u=f[-1]
        for q in f[-2::-1]: u=c.mul(u,ix+1)+q
        c.eq(u,c.dot(er,col))
    c.eq(c.gate('root',0,[kk]+top)[0],root[0])
    for i in range(M2):
        cl=rnd(cl,tag+'last' if i==M2-1 else None); f=[f[j]+c.mul(s[-1],f[j+1]-f[j]) for j in range(0,len(f),2)]
    pw=c.eqp(xs[:2],s[:2])
    for u in s[2:]: pw=pw-c.mul(pw,u)
    pw=c.mul(a4,pw)
    v1,v2=[c.w(u) for u in hint('v',[u.v for u in xs],[u.v for u in s],al.v)]
    c.enf(v1+v2+pw,f[0],cl)
    return S[0],xs,s,(al,a2,a3),v0,v1,v2,xp
def header(c,i,r,key,root,acc,name=None): return c.gate('hdr',0,[i,r,key,root]+acc,name)[0]
AR=[0,2,1]; RK=[1,2,2]
def build(c,G,i,kids,w,root,fp,ch={}):
    "circuit of id i. kids: objects; fp(claims)->prover of the fold"
    mut=G.mut; key=c.w(G.reg); cls=[]; bind=[]; st=[]
    for j,o in enumerate(kids):
        b=[c.bit(o['id']&1),c.bit(o['id']>>1)]; cid=b[0]+b[1]*2; hc=c.w(o['rank']); c.enf(hc+-1,hc+-2,c.k(0))
        c.enf(b[0],b[1],c.k(0))
        rt=c.w(o['root']); ac=[c.w(u) for u in o['acc']]; h=header(c,cid,hc,key,rt,ac,'h%d'%j); lam=c.w(o['lam'])
        z,xs,s,al,v0,v1,v2,xp=verify(c,key,(h,cid,hc),lam,o['pf'],ch.get('hint%d'%j) or G.hint(o),'k%d'%j)
        c.links.append((c.show(lam),c.show(cid),xp,c.show(v0))); st.append(rt)
        bind+=([] if 'nost' in mut else [z])+[cid+hc*4,v1,v2]      # mutant 'nost': the fold does not absorb the child's last state
        cls.append((ac,xs+s,al,b,v1,v2))
    if kids:
        eta=[c.w(u) for u in w['eta']]; a=c.gate('fp',0,eta)[0]; T,k,s=[c.w(u) for u in w['tks']]
        d=c.gate('fc',0,[a+k+c.mul(T,s),s])[0]; kf=c.gate('kdf',1,[c.k(i),key])[0]
        y=c.gate('fold',0,[kf,key]+bind+[T,k,d]); mu=[c.k(1),y[1]]
        for _ in range(3*len(kids)-2): mu.append(c.mul(mu[-1],mu[1]))
        t=c.dot(mu,[u for q in cls for u in (q[0][NV],q[4],q[5])]); pr=fp([([u.v for u in q[0]],[u.v for u in q[1]],q[2][0].v,q[3][0].v+2*q[3][1].v) for q in cls],mu[1].v,t.v); ro=[]
        for n in range(NV):
            h=[c.w(u) for u in pr.msg()]; y=c.gate('fold',n+1,[kf,y[0]]+h); x=y[1]+eta[n]; ro.append(x); pr.bind(x.v)
            t=h[0]+c.mul(x,t-h[0]*2-h[1]+c.mul(x,h[1]))
        es=c.eqtab(ro[2*M:2*M+2]); U=c.k(0)
        for j,q in enumerate(cls):
            U=U+c.mul(mu[3*j],c.eqp(q[0][:NV],ro))
            sel=c.mul(mu[3*j+1],c.mul(q[2][0],es[1])+c.mul(q[2][1],es[2]))+c.mul(mu[3*j+2],es[0]+c.mul(q[2][2],es[3]))
            U=U+c.mul(sel,c.eqp(q[1]+q[3],ro[:2*M]+ro[2*M+2:]))
        yv=c.w(t.v*inv(U.v)); c.enf(U,yv,t); acc=ro+[yv]
    else: acc=[c.k(0)]*(NV+1)
    ov=c.w(root); h=header(c,c.k(i),c.k(RK[i]),key,ov,acc,'own'); c.pub(1,h); c.pub(2,c.k(i)); c.pub(3,c.k(RK[i]))
    if i==0: a=c.w(w['a']); b=c.w(w['b']); c.enf(a,a,b); d=c.gate('app',0,[b])[0]
    elif i==1: d=c.gate('app',1,st)[0]
    else:
        l,r=c.w(w['l']),c.w(w['r']); u=c.gate('app',1,[l,r])[0]; p,q=c.bit(w['p']),c.bit(w['q']); c.enf(p,q,c.k(0)); c.enf(p+q,u-st[0],c.k(0)); d=st[0]+c.mul(p,l-st[0])+c.mul(q,r-st[0])
    # the simulation trapdoor's branch: the bit tb frees the root, and then the hash td of ts must equal the public constant tau
    b=c.bit(w.get('tb',0)); c.mark['tb']=len(c.W)-1; y=c.gate('td',0,[c.w(w.get('ts',0))]); c.enf(b*-1+1,ov-d,c.k(0))
    for u,v in zip(y,G.tau): c.enf(b,u+-v,c.k(0))
    return [u.v for u in acc]
