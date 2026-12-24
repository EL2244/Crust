# what rests on the anchor premise: scenes in which a released plan is proved again at an anchor its wallet did not send
from scenes import *
def vf(l,gap,d):
    s=S(); A,B=s.w; a=B.issue(); s.paid(A,a,gap=P.fin+4); p,f=s.pay(A,a,debt=9); r,fr=s.pay(A,None,0,debt=9); s.mine([fr]); s.go(gap); busy(s,A,fr.txid); q,fq=s.pay(A,B.issue(),debt=9,lent=l)
    if not fq: return 'waits'
    s.fork(d,[f]); s.mine([prove(q['plan'],s.tip,5)]); return 'twice' if s.n(9)>1 else 'once'
def ro(l,gap,d):
    s=S(); A,B=s.w; a=B.issue(); p0,f0=s.paid(A,a,gap=gap+1); A.gone[f0.cmchg]=(s.tip,b'x'); p,f=s.pay(A,a,lent=l)
    if not f or p['m']==0: return 'waits or new label'
    s.fork(d); s.mine([prove(p['plan'],s.tip,5)]); return 'strand' if s.cm(p) not in s.rec(B) else 'found'
def ret(l,gap,d):
    s=S(n=3,mints=2); A,B,C=s.w; k=W.R.loanrule; W.R.loanrule=''; x,fx=s.paid(C,A.issue(),v=500,gap=gap+1); W.R.loanrule=k; only(s,A,s.cm(x)); p,f=s.pay(A,B.issue(),debt=9,lent=l)
    if not f: return 'first send waits'
    s.fork(d); s.go(3,A); q,fq=s.pay(A,B.issue(),debt=9,lent=l)
    if not fq: return 'retry waits'
    s.mine([fq,prove(x['plan'],s.tip,5)]); s.mine([prove(p['plan'],s.tip,5)]); return 'twice' if s.n(9)>1 else 'once'
for n,g in (('void, fork',vf),('opening orphaned',ro),('fork past the anchor, plan judged dead, input returns',ret)):
    o=[]
    for t,l,k in (('home rules',False,{}),('descent alone',True,dict(home=0,merge=0,finalparent=0)),('descent or depth',False,dict(loanrule='depth')),('with a final input',False,dict(loanrule='final'))):
        r=[]
        for gap,d in ((2,3),(P.fin+2,P.fin+3)): W.setR(word=99,**k); r.append(g(l,gap,d))
        o.append('%s: %s / %s'%(t,*r))
    print(n,'(fork of 3 / of fin + 3)','|',' | '.join(o))
