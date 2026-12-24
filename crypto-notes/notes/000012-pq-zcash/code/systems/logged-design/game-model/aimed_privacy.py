# one script for each rule, or set of rules, of the privacy game that the other scripts leave standing; the option case names it
import lucky_guesses,privacy,privacy_unsound
from privacy import *
from privacy_objects import ZObjects
Z=ZObjects.__mro__[1]; ALL=dict(sa=True,nk=True,bl=True,rcm=True)
class Mix:
    rel=ZObjects.rel
    def run(s,N):
        Z.run(s,0); s.to(6); t=s.tips[-1]; s.c=[(A,x[1]) for A in s.A[:3] for x in s.scan(t,A,'b0') if x[3]>36]
        if len(s.c)>1 and len(t.rules)==1: A[OPT['case']][1](s,t)
        for X_ in s.A: s.scan(s.tips[-1],X_,'b0')
    def to(s,t):
        while s.tips[-1].t<t: s.post(s.tips[-1],EMPTY,-1)
    def ad(s,X_,fr,kind='a',**mk): mk={**ALL,'bl':X_.open,**mk}; a=s.do('Addr',X_,'pA',fr,kind,mk); s.am[a]=dict(mk,A=X_,par='pA',kind=kind,i=hc(s.W.seed,(X_.id,'pA',fr,kind))%NK); return a
    def pl_(s,c,x,n=2,op=False,rcm=True):
        X_,i=c; mk=dict(open=op,nk=False,bl=False,rcm=[rcm]*2+[False]*n); I_=Int(X_,'pA',n,(i,),((x,1,('a','b')),),(0,),('b0',)*3,op,0,0,None,(),s.nt[i]['v']-1,21,40)
        p=s.do('Plan',I_,0,0,0,mk); s.pl[p]=(I_,mk,0,0,0); s.am['c',p]=mk; return p
    def opens(s,c): return [x for x in c if s.nt[x[1]]['ro'] and s.am[s.nt[x[1]]['a']]['bl']]
    def nz(s,f): return tuple(name(s.z()) for _ in f.cm)
    def fake(s,t,f): s.forge(t,f); s.post(t,close(t,s.objs[-1]),-1)
A={}
def case(game,*ks):
    def f(g):
        for k in ks: A[k]=game,g
    return f
@case(privacy,'ck0.n')
def _(s,t): [s.rel(s.pl_(s.c[0],s.zs[0],n),t,'z') for n in (2,3)]
@case(privacy,'S.i')
def _(s,t):      # a string with another of the account's KEM keys
    a=[s.ad(s.A[0],fr) for fr in range(10,16)]; x=[s.do('Show',y) for y in a]; y=[u for u in x if u.ek is not x[0].ek]
    if y: s.post(t,close(t,s.rel(s.pl_(s.c[0],x[0]._replace(ek=y[0].ek)),t,'z')),-1)
@case(privacy,'F.batch+U.roots')
def _(s,t):
    h=s.rel(s.pl_(s.c[0],s.zs[0]),t,'c'); n=[]; s.dp=1
    for s.kk in (0,1): n+=s.do('Merge',[h],[(3,1,[0])],0,1,s.keeper,t) or []
    if n: s.do('Unite',*n,t)
@case(privacy_unsound,'H.list')
def _(s,t):      # an open plan's txid over other nullifiers
    for c in s.opens(s.c)[:1]: f=s.rel(s.pl_(c,s.zs[0],op=True),t,'z').forms[0][1]; s.fake(t,f._replace(nf0=s.nz(f),nf1=s.nz(f)))
@case(privacy_unsound,'H.B+H.list','H.B+H.cm+H.list')
def _(s,t):      # a closed plan's list, outputs and parts in a foreign bundle
    f=s.rel(s.pl_(s.c[0],('A',s.ad(s.A[0],10,sa=False)),rcm='cm' not in OPT['case']),t,'z').forms[0][1]; s.fake(t,f._replace(nf0=s.nz(f),nf1=s.nz(f)))
@case(privacy_unsound,'H.late')
def _(s,t):      # a nullifier shown before its note is mined
    a=s.ad(s.A[0],10); p=s.pl_(s.c[0],('A',a)); o=s.rel(p,t,'z'); f=o.forms[0][1]; rc=s.do('TellOut',p,0)[2]; nk=s.do('Pak',a)[1]; c=wd(f.cm[1],0,1)
    y=name(H('nf',H('xor',H('k1',nk,c),H('k2',rc,c)),w.pid,c,1)); s.fake(t,f._replace(a=s.nz(f)[:1],cm=(s.z(),s.z()),nf0=(y,s.nz(f)[0]),nf1=s.nz(f))); s.post(s.tips[-1],close(s.tips[-1],o),-1)
@case(privacy_unsound,'H.leaf')
def _(s,t):      # a mint spent in the block and the epoch before it joins the tree
    X_=s.A[1]; s.han=[s.do('Show',s.ad(X_,10,'h'))]; s.post(t,EMPTY,1); s.to(9); u=s.tips[-1]; c=s.opens([(X_,x[1]) for x in s.scan(u,X_,'b0') if x[0][0]==8])
    if c: f=s.rel(s.pl_(c[0],s.zs[0],op=True),u,'z').forms[0][1]; J=s.W.Dname(0,0,0,0) is not None; nf=[tuple(s.do('List',c[0][1],e,True) if j==J else name(s.z()) for j in (0,1)) for e in (1,2)]; s.fake(s.tips[7],f._replace(l=7,nf0=nf[0],nf1=nf[1])); s.to(9)
def guessed(s,t,sa):      # a plan pays a string that was never shown
    X_=s.A[0]; a=[a for a in (s.ad(X_,fr,sa=sa) for fr in range(10,16)) if sa or ('pA',s.am[a]['i']) in X_.dk]
    if not a: return
    s.do('Pak',a[0]); sa or s.rel(s.pl_(s.c[1],('A',a[0])),t,'z'); s.post(t,close(t,s.rel(s.pl_(s.c[0],s.W.Luck('str',a[0],0)),t,'z')),-1)
@case(lucky_guesses,'P.bsa')
def _(s,t): guessed(s,t,False)
@case(lucky_guesses,'P.blb')
def _(s,t): guessed(s,t,True)
privacy.Z=type('Z',(Mix,Z),{}); privacy_unsound.ZUnsound=type('Z',(Mix,privacy_unsound.ZUnsound),{}); lucky_guesses.ZL=type('Z',(Mix,lucky_guesses.ZL),{})
def play(seed): OPT['open']=.9; return A[OPT['case']][0].play(seed)
