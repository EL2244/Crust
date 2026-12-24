#!/usr/bin/env python3
# Computes the error of every round of a shape file.  usage: round_errors.py shape [proof.rounds]
# Every Fiat-Shamir round must have (round error) * (grinding pass probability) <= (15/16) 2^-lam (2^-lam where coins are views of seeds).
import sys,math,os
sys.path[:0]=[os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../shared',x) for x in ('terminal-layers','terminal-common')]
from math import log2,ceil,comb
from list_test import lst,lse,epsdp,irr
g={};ly=[]
for l in open(sys.argv[1]):
    w=l.split()
    if not w or l[0]=='#': continue
    d=g
    if w[0]=='layer': d={};ly.append(d);w=w[1:]
    d.update(x.split('=') for x in w)
lam=int(g['lam']); ML=16; AR=ML//4+1; SPG=int(g.get('spg',0)); nb=lambda bits,tag:((bits+7)//8+173+32*(tag==4))//167 if SPG else max(1,-(-((bits+7)//8-(0 if tag==4 else 32))//(8*ML)))
def thr(s,nu):
    e=64+s-lam; t=(15<<(e-4))//nu if e<100 else 0
    return 0 if t>>64 else t
R=[];VR=set();N=None
for i,p in enumerate(ly):
    I=lambda k,d=None:int(p.get(k,d)); term=i==len(ly)-1; s,L,D,k,eta,q,t=map(I,'s L D k eta q t'.split()); kap=L*D; k2=I('k2',1); jl=I('jc',0); zj=I('zk',0); zk=0 if jl else zj; k0=k-zk*(q+1); k1=k0//k2
    h0=N is None
    if h0: W=int(g.get('kc',1))*int(g['nb'])*ceil(64*int(g['nw'])/kap)*kap; ny=[]
    if jl: assert h0; W=ceil(I('jk')/I('jw'))*ceil(128*I('jw')/kap)*kap
    if not h0:
        sc=lst(p['sch']); bw,fw=sc[::2],sc[1::2]; assert sum(sc)==int(g['R']); J=max(fw+[2*b for b in bw]); W=1600*N*len(bw)
        ny=[64*N*sum((15 if d<=f else 0)+(10 if d<=2*b else 0) for b,f in zip(bw,fw)) +320*min(N,I('m31',0))*(1 if d&1 else -1)*sum(d<=2*b for b in bw) for d in range(1,J+1)]
        ua=lst(p.get('ua')) or []; nu=math.prod(ua)
        if ua: mm=ceil(N/nu); W=8*kap*sum(ceil(200*len(bw)*(mm-((mm-1)*nu+h>=N))/(kap//I('up'))) for h in range(0,nu,I('up'))); ny=[64*mm*sum((15 if d<=f else 0)+(10 if d<=2*b else 0) for b,f in zip(bw,fw))+320*min(mm,I('m31',0))*(1 if d&1 else -1)*sum(d<=2*b for b in bw) for d in range(1,J+1)]
    ny_=0; T_=kap; i_=0
    while zk and T_>1: A_=lst(p['ra']); h_=ceil(T_/A_[min(i_,len(A_)-1)]); ny_+=(T_-1)//h_; T_=h_; i_+=1
    assert not zk or k2>=q+3 and k1>=2*D and k0>=t-2
    r=ceil((ceil(W/kap)+ny_)/(k0//D))+4*zk; r=r if term else (r+7)//8*8
    dep=lst(p['dep']); ar=2 if term else AR; n=sum(ar**h for h in dep); a=I('a')-1
    assert len(set(dep))==1 and set(p)<=set('jc jsid js jq jnp jd jD ja0 jk jw jnodes jgx thrjp thrjf thrjq ja jra jdep ua up zk mp sch s L D k k2 eta q a t t0 sig0 m0 lw0 l0 l2 sp thrpin thrgam thrq dep iid nodes gx fa ra pa ht fr ns dz tail vg m31 maxpath gst Mx jb gw gv'.split())
    assert n<=2**L and k0%D==0 and D>=2
    assert not I('ht',0) or i and not term and not SPG and not vg and lst(p['sch'])[0]==1
    SPG=int(g.get('spg',0))|I('fr',0); hn=24*(I('dz',0)>0 and int(ly[i+1].get('ht',0)))
    assert I('dz',0)<=18*(not term)
    calls=[]; vg=I('vg',0); md=0; tg=2; first=1; assert not vg or not term and not jl and g['R']=='24'
    def rd(kind,err,t): R.append(('L%d.%s'%(i,kind),err,t))
    def sm(kind,f,nu,rt=0):   # seed mode: the coin is a view of sg <= f bits beside T - sg <= 28 zero bits
        if md: rt=rt or nu; T=lam+(rt-1).bit_length(); assert T-min(f,T-vg)<=28; rd(kind,log2(rt)-T,0); VR.add('L%d.%s'%(i,kind))
        else: rd(kind,log2(nu)-f,thr(f,nu))
    def step(bits):
        global first
        calls.append(nb(bits+hn,4 if md and (first or not SPG) else 2)); first&=not md
    def post(cnt,f):
        if cnt>3 or md: step(cnt*f)
    def frob(kind,f,A):
        T=f;j=0
        while T>1:
            x=A[min(j,len(A)-1)] if A else 2; h=ceil(T/x); post(ceil(T/h)-1,f); sm(kind,f,1,ceil(T/h)-1); T=h;j+=1
    assert I('iid')==1 and (t%D==0 and math.gcd(t//D,kap)==1 and irr(t//D,lst(p['m0'])) if I('mp',0) else math.gcd(t,L)==1 and irr(t,lst(p['m0']))) and k1*k2==k0 and k1%D==0
    sp=I('sp',0)
    if sp:   # staggered test
        import staggered_cert; l0,l2=float(p['l0']),float(p['l2']); S=staggered_cert.ST(n,k,a+1,L,D*k2,D,l0,l0,l2,h3=1); ep,e1=(-x for x in S.err(1,t,0)[:2]); ep+=.01; eg=log2(3.02*2**-S.lmu+2**(S.e-L*min(ceil((l2+4+ceil(S.e))/L),D))); assert I('sig0')==D+1 and eta==2 and S.r1<=S.t0
    else: ep,eg=epsdp(n,k,L,eta,D,t,I('t0'),a+1,float(p['lw0']),I('sig0'))
    def front(f):
        for kd,dg in [('tau',int(g['deg'])),('alg',93)]+[('alg',3*x-3) for x in lst(g['ai'])+lst(g['ab'])+[int(g.get('kc',1))] if x>1]:
            R.append(('L0.'+kd,log2(dg)-128,thr(128,dg)))
            if kd=='alg': calls.append(nb((62 if dg==93 else dg)*128+hn,tg))
        rd('merge',log2(2.**-f+2.**-128),thr(f,2))
    if jl:   # Johnson level with point probes, exact rationals for L
        from fractions import Fraction as Fr
        ja=lst(p['ja']); jd=lst(p['jdep']); jn=len(jd)*AR**jd[0]; jk,a0,d_,D_,np_,jq=map(I,'jk ja0 jd jD jnp jq'.split()); kc=int(g.get('kc',1)); r1=ceil(int(g['nw'])/2/jl); y_=0; T_=128; A_=lst(p['jra']); i_=0
        while zj and T_>1: h_=ceil(T_/A_[min(i_,len(A_)-1)]); y_+=(T_-1)//h_; T_=h_; i_+=1
        assert len(set(jd))==1 and jn<2**32 and jk==zj*(jq+np_+3+y_)+jl*int(g['nb']) and math.prod(ja)>=kc*(r1+zj) and a0-len(ja)*d_>=jk and a0*a0>jn*(jk-1)
        Lj=Fr(jn*(a0-jk+1),a0*a0-jn*(jk-1)); nu_=jk+sum(ja)-len(ja); th=[((w+1)*(128+log2(Lj/(D_-w)))+np_*(log2(nu_)-128+1e-9))/(j+1) for j,w in enumerate(ja)]
        rd('jpin',lse(th),I('thrjp')); post(np_*ja[0],128); front(128); frob('ring',128,A_)
        for j,w in enumerate(ja): post(2*w-2+(j>0)*np_*(w-1),128); rd('jfold',lse([log2((w-1)*(jn/d_+2)+D_)-128]+th[j+1:]),I('thrjf'))
        calls+=[nb(256*len(jd)+hn*(not zj),1),I('jnodes'),jq*nb(128*(kc*r1+zj),2+2*I('jsid',1))]
    rd('pin',ep,I('thrpin'))
    if sp: rd('gamma1',e1,I('thrpin'))
    if jl: rd('jquery',lse([log2(comb(a0+len(ja)*d_-1,jq))-log2(comb(jn,jq)),-128,-kap]),I('thrjq'))
    elif h0:
        sm('tau',128,int(g['deg'])); md=vg
        for cn,dg in [(62,93)]+[(3*x-3,3*x-3) for x in lst(g['ai'])+lst(g['ab'])+[int(g.get('kc',1))] if x>1]: step(128*cn); sm('alg',128,dg)
        if md: step(256); sm('merge',128,3<<128-kap)
        else: rd('merge',log2(2.**-kap+2.**-128),thr(kap,2))
    else: sm('tau',s,1+(math.prod(lst(p.get('ua')))>1)); md=vg
    def unit(e):
        for x in lst(p.get('ua')) or []:
            if x>1: post(e*(x-1),s); sm('unit',s,e*(x-1))
    unit(2)
    for d in range(len(ny),0,-1):
        frob('frob',s,lst(p.get('fa'))); unit(3); m=8*ceil(ny[d-1]/64/(s//8)) if p.get('ua') else ceil(ny[d-1]/s); A=lst(p.get('pa'),d-1);j=0
        while m>I('tail',5):
            x=A[min(j,len(A)-1)] if A else 2; h=ceil(m/x); x=ceil(m/h); post(2*x-2,s); sm('prod',s,2*x-2); m=h;j+=1
        if md: step(m*s)
        sm('tail',s,1,m)
    if s>kap: sm('field',kap,1)
    frob('ring',kap,lst(p.get('ra'))); step((2*k1-1+zk)*L); sm('fold',kap,2*k1-2+zk+I('sig0')); step(k2*D*L); md=0; rd('gamma',eg,I('thrgam'))
    for x in ((t,k-1,k-1) if sp else (t,2*k-2)): step(x*L)
    rd('query',log2(comb(a,q))-log2(comb(n,q)),I('thrq'))
    print('layer',i,'W',W,'r',r,'n 2^%.2f'%log2(n),'a',a,'calls in',N)
    assert not (sp and zj)
    N=sum(calls)+nb(256*len(dep)+hn*(not zj),1)+I('nodes',0)+q*nb(r*L,4-2*I('ns',0))
by={}
for kd,err,t in R:
    b=-err+(64-log2(t) if t else 0); x=by.setdefault(kd,[0,999,0]); x[0]+=1;x[1]=min(x[1],b);x[2]+=2**64/t if t else 1
for kd,x in by.items(): print('  %-10s rounds %3d  min bits %8.3f  mean grinding 2^%.2f'%(kd,x[0],x[1],log2(x[2])))
mn=min([x[1] for x in by.values()]+[999])
if ly: print('rounds',len(R),'minimum bits per query %.3f'%mn,'OK' if all(x[1]>=lam+(k not in VR)*log2(16/15)-1e-6 for k,x in by.items()) else 'FAIL')
if len(sys.argv)>2:
    B=[l.split() for l in open(sys.argv[2])]; B=[(x[0],int(x[2])) for x in B if float(x[1])>-900]
    print('round list of the binary matches:',B==[(a,c) for a,b,c in R] or 'NO, FAIL')
