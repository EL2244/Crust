# Tests of Lemmas 3, 5, 6 and 7 on the model of the base ledger. FROM and TO give a range of seeds, one per random walk.
# anchors FROM TO: a hidden anchor for each group; authority FROM TO: approval without the rules for supply integrity;
# attacks: monitors that read no witness; mints FROM TO: notes minted in public. ../README.md says which alarms each mode counts.
import os,sys,random,collections
sys.path.insert(1,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','hash-signature-ledger'))
import model,attacks,search
from attacks import *
def view(P,ch,notes=(),pending=(),forms=()):
    "reads public words, named notes, device logs and held forms only; never f.VW of a mined form"
    al=set();fs=ch.forms();top=len(ch)//P.E;cr={}
    for N in notes:
        if credited(ch,N):cr[ncm(P,N)]=max(N.v,cr.get(ncm(P,N),0))
    if sum(cr.values())>ch.pool:al.add('solvency')
    if dup([x for _,f in fs for x in [y for p in f.pairs for y in p]+[f.cmx]+sorted(set(f.As))]) or dup([P.tx(f) for _,f in fs]):al.add('repeat')
    lv=[(ncm(P,N),nfs(P,N,top+3),N) for N in notes]
    for a,(c,n,N) in enumerate(lv):
        hit=[(f,i) for _,f in fs for i,p in enumerate(f.pairs) if set(p)&n]
        if len(hit)>1:al.add('named twice')
        if ch.leaf(c) and any(c!=c2 and n&n2 and ch.leaf(c2) for c2,n2,_ in lv[a+1:]):al.add('shared nullifier')
        if N.get('avk') in P.honest:
            for f,i in hit:
                j=i//P.C;sh=[M for r in P.runs if r.acct.avk==N.avk and r.eff==eff(f) and r.lo<=j<r.hi for k,M,_ in r.q.cells[j-r.lo].acts if k=='s' and (M.pk,M.rcm,M.psi)==(N.pk,N.rcm,N.psi)]
                if not sh:al.add('unapproved')
                if ch.leaf(c) and not any(M.v==N.v for M in sh):al.add('other value')
    for Y in pending:
        s0,m0,c0=effects(P,Y);ws={x for p in Y.pairs for x in p}|{Y.As[-1]};n={P.nf(x.mk,g) for x in s0 for g in range(top+6)}
        for _,f in fs:
            sh={x for p in f.pairs for x in p}
            if ws&(sh|set(f.As[-1:])) and not(sh&n or f.id==Y.id!=0):al.add('preempt')
    for h,f in fs+[(None,f) for f in forms]:
        for r in P.runs:
            if r.acct.avk in P.honest and any(A in r.q.hd.As[r.lo:r.hi] and not any(t.acct is r.acct and t.eff==eff(f) and t.lo<=j<t.hi for t in P.runs) for j,A in enumerate(f.As)):al.add('descriptor')
            if r.tx!=P.tx(f):continue
            if any(t.tx==r.tx and max(r.lo,t.lo)<min(r.hi,t.hi) and (r.lo,r.hi)!=(t.lo,t.hi) for t in P.runs):al.add('display')
            if r.eff!=eff(f):al.add('display');continue
            for i,ce in enumerate(r.q.cells):
                j=r.lo+i;pr=f.pairs[j*P.C:(j+1)*P.C]
                if len(pr)!=len(ce.acts) or bool(ce.fn)!=(j==len(f.As)-1):al.add('display');continue
                for p,(k,M,_) in zip(pr,ce.acts):
                    if k=='o' and p!=(ncm(P,M),M.psi):al.add('display')
                    for c,n,N in lv:
                        if k=='s' and (N.pk,N.rcm,N.psi)==(M.pk,M.rcm,M.psi) and p!=(P.nf(nmk(P,N),f.e),P.nf(nmk(P,N),f.e+1)):al.add('display')
                if ce.fn and (f.fee>ce.fn[3] or f.cmx!=P.cm(P.kap(ce.fn[1],ce.fn[0]),P.chgpsi(f.As[-1]),(ce.fn[2]-f.fee)%P.MOD)):al.add('display')
                if h is not None and h>=(ce.eb+2)*P.E:al.add('display')
    return al
def walks(keep,mon,off,move=None):
    "alarms by seed, and the counts of all walks"
    def one(s): cnt.clear(); return s,sorted(search.walk(s,off=off,steps=60,cnt=cnt,keep=keep,move=move)[0]),dict(cnt)
    search.monitor=mon; r=pmap(one,range(a,b)); return [x[:2] for x in r if x[1]],total(x[2] for x in r)
fam=lambda x:x.split('.')[0]
both=lambda *a:monitor(*a)|view(*a)
ap0,fm0=model.Chain.apply,model.Draft.form;cnt=collections.Counter()
def table(dead=False):
    def ap(s,b):
        s.P.tab={a[0] for a in s.anc}
        if dead:s.P.seen=getattr(s.P,'seen',set())|s.P.tab;s.P.tab=s.P.seen
        return ap0(s,b)
    def pf(P,an,f):
        u=set()
        if not len(f.VW)==len(f.SW)==len(f.As):raise model.Refuse('N5')
        for j in range(len(f.As)):
            w=f.VW[j];a=P.an(f.e,w.rt,w.hist) if w else 0;a=a if a in P.tab else an;u.add(a);model.V(P,a,f,j,w);model.S(P,f,j,f.SW[j])
        cnt['forms']+=1;cnt['mixed anchors']+=len(u)>1
    # An honest wallet proves all its groups at one anchor, and checks them there. Only other drafts mix anchors.
    honest=[False];pr0=model.Acct.prove
    def pr(*args):
        honest[0]=True
        try:return pr0(*args)
        finally:honest[0]=False
    def fm(s,ch,l,fee=0,e=None,last=False):
        f=fm0(s,ch,l,fee,e,last);R=random.Random(s.P.fresh())
        if honest[0]:return f
        for j in range(len(f.VW)):
            if R.random()<.6:
                L=[x for x in range(len(ch)+1) if s.P.ep(x)==f.e or R.random()<.1]
                if L:f.VW[j]=fm0(s,ch,R.choice(L),fee,f.e,R.random()<.5).VW[j]
        return f
    model.Chain.apply,model.proofs,model.Draft.form,model.Acct.prove=ap,pf,fm,pr
mode=sys.argv[1];a,b=(int(x) for x in sys.argv[2:4] or (0,0));sel=lambda c,*k:{x:c[x] for x in k}
if mode=='anchors':
    # Alarms on pruning (prune.*) and on liveness and accounting (use.*) are not counted here or for mints.
    K=lambda x:fam(x) not in('prune','use')
    table();bad,c=walks(K,both,('N2idx',));print('table, by cell, N2idx off: walks',b-a,'alarms',len(bad),bad[:5],sel(c,'forms','mixed anchors'))
    table(True);bad,c=walks(K,both,('N2idx',));print('mutant, table holds anchors of dead forks: alarms',len(bad),bad[:1])
if mode=='authority':
    off=tuple('V1 V4a V4b V4c V4d_rho V4d_g V4d_id V7 V7b V8cover V8lo V8hi V8at V8in V8mk V8K N2idx N3 N4p0 N4p1 N4file N6'.split());K=lambda x:x in('unapproved','display','descriptor')
    bad,c=walks(lambda x:fam(x)=='auth' or K(x),both,off);print('V1 V4 V7 V8 N3 N4 N6 off: walks',b-a,'alarms',len(bad),bad[:5],sel(c,'forms mined','presses','plans'))
    bad,c=walks(lambda x:x=='other value',both,off);print('approved at another value there: alarms',len(bad))
    for o in ('S1','S3','V3','D1','V6s0'): bad,c=walks(K,both,off+(o,));print(' and',o,'off: alarms',len(bad),bad[:1])
if mode=='attacks':
    only=[];n=0;by=collections.Counter()
    for name,off,fn,par in attacks.A:
        w=W(off,**par);w.t=off
        try:fn(w)
        except Refuse:continue
        m=w.alarms();v=view(w.P,w.ch,w.notes,w.pend,w.forms);n+=bool(m);by.update(v)
        if m and not v:only.append((name,off,sorted(m)))
    print('attack-mutant pairs that win',n,'seen by view events',n-len(only),sorted(by.items()))
    for x in only:print(' witness only:',x)
    for off in ((),('V8cover',)):
        w=W(off);w.give(w.bo,25);X=w.give(w.ev,21);o=Rec(s=5,rcm=6);t=77
        try:
            d=w.D([[('s',X),('o',w.al.pk(0),20,o)]],fn=(E_(w),1,1,0),tau=t);w.go(d);N=w.name(w.al,d.outs()[0]);w.wait(3)
            d=w.D([[('s',X),('o',w.al.pk(0),1,o)]],fn=(E_(w),2,20,0),tau=t);w.go(d);M=w.al.full(0,d.outs()[0])
            w.go(w.al.plan([(0,M)],[],(w.al.pk(0),1,0)));print('20 burnt on approval of 1, off',off,sorted(view(w.P,w.ch,[N])))
        except Refuse as e:print('20 burnt on approval of 1, off',off,'refused at',e)
    w=W(('V8cover',));w.give(w.al,5);w.notes=[];X=w.give(w.ev,20);w.notes=[];w.give(w.ev,25);w.notes=[];w.go(w.withdraw(X));w.wait(3);w.go(w.withdraw(X));print('second spend of an unnamed note: witness alarms',sorted(monitor(w.P,w.ch)),'view alarms',sorted(view(w.P,w.ch)))
if mode=='mints':
    class Blk(list):mints=()
    lv0=model.leaves;model.leaves=lambda b:lv0(b)+[m[0] for m in getattr(b,'mints',())]
    table();ap1=model.Chain.apply
    def ap2(s,b):
        ms=getattr(b,'mints',());old=getattr(s,'mw',[])
        for cm,psi,v,i in ms:s.P.need('N6',i not in [m[3] for m in old])
        c=ap1(s,b);c.mw=old+list(ms);c.pool+=sum(m[2] for m in ms);cnt['mints']+=len(ms);cnt['id again']+=any(m[3] in [o[3] for o in old] for m in ms);return c
    model.Chain.apply=ap2
    def mon(P,ch,*a):
        al=both(P,ch,*a);w=[x for _,f in ch.forms() for x in [y for p in f.pairs for y in p]+[f.cmx]+list(f.As)]+[x for m in getattr(ch,'mw',[]) for x in m[:2]]
        if dup(w):al.add('repeat')
        cnt['minted notes spent']+=any(x.cm in {m[0] for m in getattr(ch,'mw',[])} for f in ch.blocks[-1] for x in effects(P,f)[0]);return al
    def go(keep,off,arg=lambda i:i):
        def move(P,R,who,mine,notes):
            a=R.choice(who);i=R.randint(1,6);N=Note(pk=a.pk(0),v=R.choice([5,5,R.randint(0,30)]),psi=P.H('mt',arg(i)),rcm=R.choice([1,2]));b=Blk();b.mints=[(ncm(P,N),N.psi,N.v,i)]
            if mine(b):notes.append(a.full(0,N))
        bad,c=walks(keep,mon,off,move);return len(bad),bad[:3],sel(c,'mints','id again','forms','mixed anchors','minted notes spent')
    # supply.made and supply.pool count only notes made by transactions, so honest mints would raise them, and they are left out.
    # That the pool covers all credited notes, minted ones included, is still checked, by supply.cover and solvency.
    K=lambda x:fam(x) not in('prune','use') and x not in('supply.made','supply.pool')
    print('mints, single-use ids: walks',b-a,go(K,('N2idx',)))
    print('ids may recur, N3 and V4 off, solvency only:',go(lambda x:x in('solvency','supply.cover'),tuple('N2idx N6 N3 V4a V4b V4c V4d_rho V4d_g V4d_id'.split())))
    print('ids may recur, other events:',go(K,('N2idx','N6'))[:2])
    print('mint nonce ignores id:',go(K,('N2idx',),arg=lambda i:0)[:2])
