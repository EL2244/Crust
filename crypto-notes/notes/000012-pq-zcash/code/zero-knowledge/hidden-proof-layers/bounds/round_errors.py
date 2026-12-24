#!/usr/bin/env python3
# Computes the error of every round of a shape file.  usage: round_errors.py shape [proof.rounds]
# Every Fiat-Shamir round must have (round error) * (grinding pass probability) <= (15/16) 2^-lam.
import sys,math,os
sys.path[:0]=[os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../shared',x) for x in ('terminal-layers','terminal-common')]
from math import log2,ceil,comb
from list_test import lst,lse,epsdp,irr
g={'lam':128,'stmt':''};ly=[]
for l in open(sys.argv[1]):
    w=l.split()
    if not w or l[0]=='#': continue
    d=g
    if w[0]=='layer': d={};ly.append(d);w=w[1:]
    d.update(x.split('=') for x in w)
lam=int(g['lam']); AR=2; nb=lambda bits:((bits+7)//8+8)//136+1
def thr(s,nu):
    e=64+s-lam; t=(15<<(e-4))//nu if e<100 else 0
    return 0 if t>>64 else t
R=[];N=None
for i,p in enumerate(ly):
    I=lambda k,d=None:int(p.get(k,d)); term=i==len(ly)-1; s,L,D,k,eta,q=map(I,'s L D k eta q'.split()); kap=L*D; t=I('t'); k2=I('k2',1); jl=I('jc',0); zj=I('zk',0); zk=0 if jl else zj; k0=k-zk*(q+1); k1=k0//k2
    h0=N is None and g['stmt']=='h0'
    if h0: W=int(g.get('kc',1))*int(g['nb'])*ceil(64*int(g['nw'])/kap)*kap; ny=[]
    if jl: assert h0; W=ceil(I('jk')/I('jw'))*ceil(128*I('jw')/kap)*kap
    if not h0:
        sc=lst(p['sch']); bw,fw=sc[::2],sc[1::2]; assert sum(sc)==int(g['R']); J=max(fw+[2*b for b in bw]); W=1600*N*len(bw)
        if I('dpar',0): n_=1600*len(bw); W=min((N-1)//x*ceil(x*n_/kap)*kap+((N-1)%x+1)*n_ for x in (1,2,3))
        ny=[64*N*sum((15 if d<=f else 0)+(10 if d<=2*b else 0) for b,f in zip(bw,fw)) +320*min(N,N if I('dpar',0) else I('m31',0))*(1 if d&1 else -1)*sum(d<=2*b for b in bw) for d in range(1,J+1)]
        ua=lst(p.get('ua')) or []; nu=math.prod(ua)
        if ua: mm=ceil(N/nu); W=8*kap*sum(ceil(200*len(bw)*(mm-((mm-1)*nu+h>=N))/(kap//I('up'))) for h in range(0,nu,I('up'))); ny=[64*mm*sum((15 if d<=f else 0)+(10 if d<=2*b else 0) for b,f in zip(bw,fw))+320*min(mm,I('m31',0))*(1 if d&1 else -1)*sum(d<=2*b for b in bw) for d in range(1,J+1)]
    ny_=0; T_=kap; i_=0
    while zk and T_>1: A_=lst(p['ra']); h_=ceil(T_/A_[min(i_,len(A_)-1)]); ny_+=(T_-1)//h_; T_=h_; i_+=1
    assert not zk or k2>=q+3 and k1>=2*D and k0>=t-2
    r=ceil((ceil(W/kap)+ny_)/(k0//D))+4*zk; r=r if term else (r+7)//8*8
    dep=lst(p['dep']); ar=2 if term else AR; n=sum(ar**h for h in dep); a=I('a')-1
    assert len(set(dep))==1 and set(p)<=set('sy dz thrjp thrjf thrjq ja jra jdep jc js jq jnp jd jD ja0 jk jw jnodes jgx ua up zk mp sch s L D k k2 eta q a t t0 sig0 m0 lw0 l0 l2 sp thrpin thrgam thrq dep nodes gx fa ra pa tail m31 dpar maxpath gst Mx jb gw gv'.split())
    assert n<=2**L and k0%D==0 and D>=2
    assert I('dz',0)<=18*(not term) and (term or bool(I('dz',0))==bool(int(ly[0].get('dz',0))))
    calls=[]
    def rd(kind,err,t): R.append(('L%d.%s'%(i,kind),err,t))
    def sm(kind,f,nu): rd(kind,log2(nu)-f,thr(f,nu))
    def step(bits): calls.append(nb(-(-bits//64)*64+24 if I('dz',0) else bits))
    def post(cnt,f):
        if cnt>4: step(cnt*f)
    def frob(kind,f,A):
        T=f;j=0
        while T>1:
            x=A[min(j,len(A)-1)] if A else 2; h=ceil(T/x); post(ceil(T/h)-1,f); sm(kind,f,1); T=h;j+=1
    assert (t%D==0 and math.gcd(t//D,kap)==1 and irr(t//D,lst(p['m0'])) if I('mp',0) else math.gcd(t,L)==1 and irr(t,lst(p['m0']))) and k1*k2==k0 and k1%D==0
    sp=I('sp',0)
    if sp:   # staggered test
        import staggered_cert; l0,l2=float(p['l0']),float(p['l2']); S=staggered_cert.ST(n,k,a+1,L,D*k2,D,l0,l0,l2,h3=1); ep,e1=(-x for x in S.err(1,t,0)[:2]); ep+=.01; eg=log2(3.02*2**-S.lmu+2**(S.e-L*min(ceil((l2+4+ceil(S.e))/L),D))); assert I('sig0')==D+1 and eta==2 and S.r1<=S.t0
    else: ep,eg=epsdp(n,k,L,eta,D,t,I('t0'),a+1,float(p['lw0']),I('sig0'))
    def front(kap):
        global KE_,R
        lf=lambda n:math.lgamma(n+1)/math.log(2); n_=ts_=0; KR=[]; nl_=g['kl'].count('/')
        for A_,k_,t_,j_,e_,N_,B_,g_ in (lst(g['kl'],z) for z in range(g['kl'].count('/')+1)):   # matched tags; junk term at Q = 2^126
            J_=t_*log2(N_/B_)+126-log2(j_+1)-2*j_-lf(e_+1)+lf(e_+1-j_); print('tags A',A_,'k',k_,'lg J at 2^126 %.1f'%J_,'lg tries %.1f'%(-t_*log2(1-math.exp(-N_/B_)))); assert J_<=-6 and N_<2**28 and A_>=2+zj and k_+(A_-1)*(k_-j_+1-zj*(t_+1))-zj*(len(KR)==nl_)*ts_>=n_; n_=k_; ts_+=t_; KR.append(('L0.tags',t_*log2((k_+e_-1)*(1+2**-21)/B_),0))
        KE_=n_; assert log2(n)+log2(I('thrpin'))-64<=2.5; print('lg cells - g at the root %.1f'%(log2(n)+log2(I('thrpin'))-64))
        sm('tau',128,int(g['deg'])); R+=KR
        for cn,dg in [(31+n_*(len(ly)<3),62)]+[(2*x-2,2*x-2) for x in lst(g['ai'])+lst(g['ab'])+[int(g.get('kc',1))] if x>1]: step(128*cn); sm('alg',128,dg)
        rd('merge',log2(2.**-kap+(n_+1)*2.**-128),thr(kap,2+(n_>>128-kap)))
    if jl:   # Johnson level with point probes, exact rationals for L
        from fractions import Fraction as Fr
        ja=lst(p['ja']); jd=lst(p['jdep']); jn=len(jd)*AR**jd[0]; jk,a0,d_,D_,np_,jq=map(I,'jk ja0 jd jD jnp jq'.split()); kc=int(g.get('kc',1)); r1=ceil(int(g['nw'])/2/jl); y_=0; T_=128; A_=lst(p['jra']); i_=0
        while zj and T_>1: h_=ceil(T_/A_[min(i_,len(A_)-1)]); y_+=(T_-1)//h_; T_=h_; i_+=1
        assert len(set(jd))==1 and jn<2**32 and jk==zj*(jq+np_+3+y_)+jl*int(g['nb']) and math.prod(ja)>=kc*(r1+zj) and a0-len(ja)*d_>=jk and a0*a0>jn*(jk-1)
        Lj=Fr(jn*(a0-jk+1),a0*a0-jn*(jk-1)); nu_=jk+sum(ja)-len(ja); th=[((w+1)*(128+log2(Lj/(D_-w)))+np_*(log2(nu_)-128+1e-9))/(j+1) for j,w in enumerate(ja)]
        rd('jpin',lse(th),I('thrjp')); post(np_*ja[0],128); front(128); frob('ring',128,A_)
        for j,w in enumerate(ja): post(2*w-2+(j>0)*np_*(w-1),128); rd('jfold',lse([log2((w-1)*(jn/d_+2)+D_)-128]+th[j+1:]),I('thrjf'))
        c_=nb(256*zj+512*len(jd)); d2=nb(128*(kc*r1+3*zj)); JU=[[c_]]+jq*[[c_,d2]+[1]*jd[0]]; JN=c_+I('jnodes')+jq*d2; assert log2(jn)+log2(I('thrjp'))-64<=2.5; print('lg cells - g at the first root %.1f'%(log2(jn)+log2(I('thrjp'))-64))
    rd('pin',ep,I('thrpin'))
    if sp: rd('gamma1',e1,I('thrpin'))
    if i and not term: gt=log2(20*k//D*sum(min(r,sum(ceil(c/I('up'))+(c>1) for c in u)*(ceil(8*(ceil(200*len(bw)/(kap//I('up')))+1)/(k//D))+1)) for u in UN)); print('units',len(UN),'lg draws of Get %.2f'%gt); assert gt-I('sy')<=2.2; R.append(('L%d.sym'%i,10.5-kap,2**(64-I('sy')))); assert log2(n)+log2(I('thrpin'))-64<=2.5; print('lg cells - g at the root %.1f'%(log2(n)+log2(I('thrpin'))-64))
    if i and i+2==len(ly): post(KE_,128)
    if jl: rd('jquery',lse([log2(comb(a0+len(ja)*d_-1,jq))-log2(comb(jn,jq)),-128,-kap]),I('thrjq'))
    elif h0: front(kap)
    else: sm('tau',s,1+(math.prod(lst(p.get('ua')))>1))
    def inst(e=2):
        m=N
        while m>1: sm('inst',s,e); m=(m+1)//2
    def unit(e):
        for x in lst(p.get('ua')) or []:
            if x>1: post(e*(x-1),s); sm('unit',s,e*(x-1))
    if I('dpar',0): inst()
    unit(2)
    for d in range(len(ny),0,-1):
        inst(2) if I('dpar',0) else frob('frob',s,lst(p.get('fa'))); unit(3); m=ny[d-1]//N if I('dpar',0) else 8*ceil(ny[d-1]/64/(s//8)) if p.get('ua') else ceil(ny[d-1]/s); A=lst(p.get('pa'),d-1);j=0
        while m>I('tail',5):
            x=A[min(j,len(A)-1)] if A else 2; h=ceil(m/x); x=ceil(m/h); post(2*x-2,s); sm('prod',s,2*x-2); m=h;j+=1
        sm('tail',s,1)
    if s>kap: sm('field',kap,1)
    frob('ring',kap,lst(p.get('ra'))); step((2*k1-1+zk)*L); sm('fold',kap,2*k1-2+zk+I('sig0')); step(k2*D*L); rd('gamma',eg,I('thrgam'))
    for x in ((t,k-1,k-1) if sp else (t,2*k-2)): step(x*L)
    rd('query',log2(comb(a,q))-log2(comb(n,q)),I('thrq'))
    print('layer',i,'W',W,'r',r,'n 2^%.2f'%log2(n),'a',a,'calls in',N)
    assert term or not sp
    c_=nb(256*zk+512*len(dep)); UN=[[c] for c in calls]+[[c_]]+q*[[c_,nb(r*L+256*zk)]+[1]*dep[0]]+(JU if jl else [])
    N=(JN if jl else 0)+sum(calls)+c_+I('nodes',0)+q*nb(r*L+256*zk)
by={}
for kd,err,t in R:
    b=-err+(64-log2(t) if t else 0); x=by.setdefault(kd,[0,999,0]); x[0]+=1;x[1]=min(x[1],b);x[2]+=2**64/t if t else 1
for kd,x in by.items(): print('  %-10s rounds %3d  min bits %8.3f  mean grinding 2^%.2f'%(kd,x[0],x[1],log2(x[2])))
mn=min([x[1] for x in by.values()]+[999])
if ly: print('rounds',len(R),'minimum bits per query %.3f'%mn,'OK' if mn>=lam+log2(16/15)-1e-6 else 'FAIL')
if len(sys.argv)>2:
    B=[l.split() for l in open(sys.argv[2])]; B=[(x[0],int(x[2])) for x in B if float(x[1])>-900]
    print('round list of the binary matches:',B==[(a,c) for a,b,c in R] or 'NO, FAIL')
