# keyword sessions at small size: true runs, lies, mutants.  usage: keyword_lies.py J (clear masks, 1 or 2)
from keyword_session import *
import sys
J=int(sys.argv[1]); salt=b'ep1'; C=Chain(salt); pz=minpoly([1,2,3]); hv=[b'hv%d'%i for i in range(12)]
for w in hv: FORCE[salt,w]=pz
print('J',J,'T',T,[C.add(u) for u in(unit(b'a',135,[(b'cp',b'%d'%i) for i in range(3)]),unit(b'b',40),unit(b'c',160),unit(b'd',130,[(w,b'j') for w in hv]),unit(b'e',140,[(b'cp',b'9')]),unit(b'f',140))],[u['meta'][0] for u in C.u],'stash',[len(u['meta'][1]) for u in C.u],'lg q %.2f'%np.log2(qm))
C2=Chain(b'names'); [C2.add(unit(b'n%d'%i,130)) for i in range(2)]; B=6; allw=[w for u in C.u for w in u['at'] if w not in hv]; w2=[w for u in C2.u for w in u['at']]
def L(**m):
    def mk():
        s=Srv(C)
        for a,b in m.items(): setattr(s,a,b.__get__(s))
        return s
    return mk
tot=collections.Counter()
def tally(mk,nd,lo,N=30,cnt=False,**kw):
    c=collections.Counter()
    for t in range(N): v,o=ask(C,mk(),nd,lo,B,J,**kw); c['true' if v=='ok' and o==C.truth(nd,lo,B) else 'FALSE' if v=='ok' else v]+=1
    if cnt: tot.update(c); tot['kinds']+=1
    return dict(c)
c=collections.Counter()
for t in range(100):   # two tables under one secret; the second table's needs follow from the first's output
    lo=int(rng.integers(B)); hi_=int(rng.integers(lo+1,B+1)); S1=Srv(C); S2=Srv(C2); S2.ti=1; z=Sess(J,mut=('res',)); z.one(C2,S2,0,2); z.one(C,S1,lo,hi_); z.two(1); z.two(0)
    n2=list(dict.fromkeys([w2[i] for i in rng.integers(len(w2),size=rng.integers(0,5))]))+[b'q%d'%t]; z.three(1,n2); v2,o2=z.rest(1)
    n1=list(dict.fromkeys([allw[(y*7+t)%len(allw)] for _,_,y in o2]+[b'cp',hv[t%12]]+[b'z%d.%d'%(t,i) for i in range(rng.integers(0,3))])); z.three(0,n1); v1,o1=z.rest(0)
    c[(v2,v1)==('ok','ok') and o2==C2.truth(n2,0,2) and o1==C.truth(n1,lo,hi_)]+=1
rr=np.concatenate([a for a,_ in STAT['r']]); ll=np.concatenate([b for _,b in STAT['r']]); x=np.bincount(rr*64//p,minlength=64); ex=np.bincount(np.arange(p)*64//p)/p*len(rr)
tb=np.zeros((8,9)); np.add.at(tb,(rr*8//p,ll),1); tb=tb[:,tb.sum(0)>0]; e2=np.outer(tb.sum(1),tb.sum(0))/tb.sum(); rs=np.concatenate(STAT['res'])
print('true, two tables a secret',dict(c),'| r chi2(63) %.0f, r x low part chi2(%d) %.0f, low part %.2f bits | residual max %.3f of .5'%(((x-ex)**2/ex).sum(),7*(tb.shape[1]-1),((tb-e2)**2/e2).sum(),np.log2(STAT['lo']+1),np.abs(rs).max()),flush=True)
q=C.u[5]['parts'][0]; I=(5,0); tw=q['x'][9]; r2=q['rhs'].copy(); r2[9]=rng.integers(0,p,3); Qo=build(q['pr'],q['Y'],r2); nd=[tw,b'y1',b'y2',C.u[4]['parts'][0]['x'][3],b'cp']; lo=3
om=lambda *use:(lambda s,b,j,u:Qo if b==5 and u in use else s.c.u[b]['parts'][j]['Q'])
van=np.array([1])
for x in XI[:W-1]: van=np.convolve(van,[p-int(x),1])%p
vans=[van]+[None]*2; x_=np.array([1])
for x in XI[:EM+1]: x_=np.convolve(x_,[p-int(x),1])%p
vans[1]=vans[2]=x_
def shift(s,o,w): o[I][0]+=enc(van)
def lsh(j,e=1): return lambda s,g,dl:g[j][I].__iadd__(e*vans[j])
def pim(s,xi,rho): v=Srv.pi(s,xi,rho); v[0]=(v[0]+rho[I]*(VX[xi]@van%p))%p; return v
def orow(s,b,v): return Srv.row(s,b,v^1)
def orun(s,b,i): x,pt=Srv.run(s,b,i); return x[:-1],pt
def ometa(s,b): m=Srv.meta(s,b); return (m[0],m[1][1:],m[2],m[3]) if b==3 else m
mr=lambda sc,cols:(lambda s,o,w:o[I][1][:cols].__iadd__(rng.integers(-sc,sc+1,o[I][1][:cols].shape).astype(U)))
off=lambda x,cols:(lambda s,o,w:o[I][0][:cols].__iadd__(U(int(x*Dl))))
def form(word,mu):   # digit 0 of (mu g)(x) as a form on the T coefficients of g
    pr=point(word,salt)[0]; v=np.array([[[1,0,0]]]); a=[]
    for e in range(T+len(mu)): a.append(v[0,0,0]); v=mulX(v,pr[None])
    return sum(int(m)*np.array(a[i:i+T]) for i,m in enumerate(mu))%p
def kmul(a,b,pr): return divide(np.convolve(a,b)[None]%p,pr[None])[1][0]
def at(F,pr): return divide(np.pad(F%p,((0,0),(0,3))),np.tile(pr,(len(F),1)))[1]
def lin(word):   # a form on r at the named prime in the first reply (killing r' if the liar has it), guessed after dl (using mu if shown)
    pr,Y=point(word,salt); a0=int(Y[:,0].argmax()); ix=[a0,(a0+1)%k,(a0+2)%k]
    def b(s,o,w):
        z=[np.array([1,0,0])]
        if s.rp is not None:
            u=[x[ix] for x in s.rp]; z=[u[0][1],-u[0][0]%p] if J==1 else [(kmul(u[0][(i+1)%3],u[1][(i+2)%3],pr)-kmul(u[0][(i+2)%3],u[1][(i+1)%3],pr))%p for i in range(3)]
        l=np.zeros((k,T),dtype=np.int64)
        for i,x in zip(ix,z): l[i]=form(word,x)
        s.l=l; s.y=int(sum(kmul(x,Y[i],pr)[0] for i,x in zip(ix,z))%p); lc=cen(l.ravel()); o[I][0][0]+=dot(lc,w); o[I][1][0]+=mat(lc[None],Aof(0))[0]
    def g(s,G,dl):
        e=dl if s.mu is None else (dl+sum(pm(m,x,T) for m,x in zip(s.mu,s.rp)))%p
        G[0][I][0]-=s.y-int((s.l*e%p).sum()%p)
    return dict(bend=b,late=g)
def scale(s,o,w):
    for i in o: o[i][0]*=2; o[i][1]*=2
def scale2(s,g,dl):
    for x in g[1:]:
        for i in x: x[i]*=2
    for i in g[0]: Q=s.Q(*i,'t').copy(); Q[:,0]=0; g[0][i]+=plain(Q,dl)
def pis2(s,xi,rho): v=Srv.pi(s,xi,rho); v[1:]=2*v[1:]%p; return v
pw=lambda m:(lambda s,o,w:(o[I][0][:1].__iadd__(mul(w[:1],m*p)),o[I][1][0].__iadd__(mul(Aof(0)[0],m*p))))
def zero(s,o,w): o[I][0][:]=0; o[I][1][:]=0
def swap(s,o,w): o[I][0][:9],o[I][1][:9]=o[4,0][0][:9],o[4,0][1][:9]
def hid(s,xi,t1,t2,both=True):   # change of pi with given inner products, zero at one al; the liar is given r and r'
    a=int(rng.integers(16))+1; F=[np.r_[1,((s.rs[0]+s.dl)%p)@VX[xi,:T]%p]]+[np.r_[0,x@VX[xi,:x.shape[1]]%p] for x in s.rs[1:]]; F=F if both else F[1:]; m=len(F)
    M=np.array([[(f[16+c]-a*f[c])%p for c in range(1,m+2)] for f in F]); t=np.r_[solve(M[:,:m],((np.array(([t1]+list(t2))[:m])-M[:,m])%p)[:,None])[:,0],1]; d=np.zeros(m0,dtype=np.int64)
    for c,x in enumerate(t,1): d[16+c]=x; d[c]=-a*x%p
    return d
def know(s,xi,rho):
    e=rho[I]*(VX[xi,:EM]@(Qo-q['Q'])%p)%p; F=[np.r_[1,((s.rs[0]+s.dl)%p)@VX[xi,:T]%p]]+[np.r_[0,x@VX[xi,:x.shape[1]]%p] for x in s.rs[1:]]
    return (Srv.pi(s,xi,rho)+hid(s,xi,int(e@F[0]%p),[int(e@x%p) for x in F[1:]]))%p
def fp(mode):   # true R, pi false in the first sample only
    def f(s,xi,rho):
        v=Srv.pi(s,xi,rho)
        if getattr(s,'did',0): return v
        s.did=1
        if mode=='blind': a=int(rng.integers(16))+1; v[17]+=1; v[1]-=a; return v%p
        return (v+hid(s,xi,0,[0,0],mode=='both'))%p
    return f
R_=('r0','r1','r2','t')
for nm,mk in(('omit, true pi',L(Q=om(*R_))),('omit, false pi',L(Q=om(*R_,'p'))),('omit, false pi, cells',L(Q=om(*R_,'p','c'))),('cells only',L(Q=om('c'))),('pi only',L(Q=om('p'))),('shift',L(bend=shift)),('shift, pi matched',L(bend=shift,pi=pim)),
  ('other true row',L(row=orow)),('masks random',L(bend=mr(2**52,W))),('mask 2^27',L(bend=mr(2**27,1))),('mask 2^28',L(bend=mr(2**28,1))),('masks 2^25',L(bend=mr(2**25,W))),('off .3',L(bend=off(.3,1))),('off .45',L(bend=off(.45,1))),('off .5',L(bend=off(.5,1))),('off .4 all',L(bend=off(.4,W))),('off 1',L(bend=off(1,1))),
  ('upload x2',L(bend=scale,late=scale2)),('upload x2, pi x2',L(bend=scale,late=scale2,pi=pis2)),('p w0 x512',L(bend=pw(512))),('p w0 x4096',L(bend=pw(4096))),('zero',L(bend=zero)),('omit, liar knows r',L(Q=om(*R_),pi=know)),
  ('late: omit in clear part only',L(Q=om('t'))),('omit in first reply only',L(Q=om('r0'))),('omit in mask J only',L(Q=om('r%d'%J))),('late: tops shifted',L(late=lsh(J))),('late: tops shifted, pi matched',L(late=lsh(0),pi=pim)),('early shift undone late',L(bend=shift,late=lsh(0,-1))),
  ('off .5 then guess by a bit of dl',L(bend=off(.5,1),late=lambda s,g,dl:g[0][I][:1].__isub__(int(dl[0,0]&1)))),('replies swapped',L(bend=swap)),
  ('late: named test, asked',L(**lin(b'y1'))),('late: named test, not asked',L(**lin(b'y9'))),('late: false pi, blind',L(pi=fp('blind')))):
    print('lie:',nm,tally(mk,nd,lo,cnt=True),flush=True)
print('lie: short run',tally(L(run=orun),[b'cp'],0,10,True),'stash dropped',tally(L(meta=ometa),hv[-1:],3,10,True))
print('false pi, true R, d orthogonal to the clear masks at xi only:',tally(L(pi=fp('one')),nd,5,160,True),'also given (r+dl)(xi):',tally(L(pi=fp('both')),nd,5,160,True),'(1/16 due)'); print('TOTAL',dict(tot),flush=True)
ab=lambda f,N=30,**kw:(tally(f(b'y1'),nd,5,N,**kw),tally(f(b'y9'),nd,5,N,**kw))
for m in('rfirst','rfixed','mupub','dlfirst'): print('MUT',m,'named asked / not',ab(lambda w:L(**lin(w)),mut=(m,)),flush=True)
print('control',ab(lambda w:L(**lin(w)),60))
print("MUT R' unchecked",tally(L(late=lsh(J)),nd,5,mut=('noRp',)),tally(L(Q=om('r%d'%J)),nd,5,mut=('noRp',)))
S=Srv(C); z=Sess(J,mut=('redraw',)); z.one(C,S,5,6); z.two(0); ds=[]
for i in range(2): z.three(0,[b'later',b'o%d'%i]); ds.append((z.t[0]['dl'],z.t[0]['rs'][1:]))
def rk(M):
    M=M.copy()%p; r=0
    for c in range(M.shape[1]):
        y=np.flatnonzero(M[r:,c])
        if len(y): M[[r,r+y[0]]]=M[[r+y[0],r]]; M[r]=M[r]*INV[M[r,c]]%p; M[r+1:]=(M[r+1:]-np.outer(M[r+1:,c],M[r]))%p; r+=1
        if r==len(M): break
    return r
for w in(b'later',b'other'):
    pr=point(w,salt)[0]; Bs=[at(np.pad(x,((0,0),(i,0))),pr).ravel() for _,xs in ds for x in xs for i in range(3)]
    print('MUT r reused, no lie,',w,': 2 uses name it',rk(np.array(Bs+[at(ds[0][0]-ds[1][0],pr).ravel()]))==rk(np.array(Bs)))
