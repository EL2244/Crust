# Monitors: one alarm for each clause on supply, shown words, authority and use of notes.
from model import *
def effects(P,f):
    sp,mk=[],[]; c=len(f.As)
    for j,w in enumerate(f.VW[:c]):
        if w is None: continue
        for p,a in enumerate(w.pos):
            x=posnote(P,w,p); r=Rec(j=j,p=p,k=x[0],psi=x[1],v=x[2],cm=x[3],mk=x[4],ak=w.aks[p],kind=a.kind)
            (sp if a.kind=='s' else mk).append(r)
    w=f.VW[c-1] if c and len(f.VW)>=c else None; ch=None
    if w: ps=P.chgpsi(f.As[-1]); v=(w.fn[1]-f.fee)%P.MOD; ch=Rec(j=c-1,p=None,k=w.fn[0],psi=ps,v=v,cm=P.cm(w.fn[0],ps,v),kind='c')
    return sp,mk,ch
def dup(l): return len(set(l))!=len(l)
def credited(ch,N): return ch.leaf(ncm(ch.P,N)) and not ch.shown0(nmk(ch.P,N))
def nfs(P,N,top): m=nmk(P,N); return {P.nf(m,f) for f in range(top+3)}
def monitor(P,ch,notes=(),pending=(),forms=()):
    al=set(); fs=ch.forms(); ef=[(h,f)+effects(P,f) for h,f in fs]; top=len(ch)//P.E
    made=[(h,x) for h,f,s,m,c in ef for x in m+([c] if c else [])]; spent=[(h,x) for h,f,s,m,c in ef for x in s]
    for h,f,s,m,c in ef:
        if c and all(f.VW) and sum(x.v for x in s)!=sum(x.v for x in m)+c.v+f.vb+f.fee: al.add('supply.balance')
    for h,x in spent:
        if not any(i<h and (y.k,y.psi,y.v)==(x.k,x.psi,x.v) for i,y in made): al.add('supply.made')
    if dup([x.cm for _,x in spent]) or dup([x.mk for _,x in spent]): al.add('supply.respend')
    if dup([x.psi for _,x in made]) or dup([x.cm for _,x in made]): al.add('supply.twin')
    if dup([P.tx(f) for _,f in fs]) or dup([A for _,f in fs for A in set(f.As)]): al.add('supply.replay')
    sc={x.cm for _,x in spent}
    if ch.pool!=sum(x.v for _,x in made if x.cm not in sc): al.add('supply.pool')
    cr={}
    for N in notes:
        if credited(ch,N): cr[ncm(P,N)]=max(N.v,cr.get(ncm(P,N),0))
    if sum(cr.values())>ch.pool: al.add('supply.cover')
    lv=[(ncm(P,N),nfs(P,N,top),N) for N in notes if ch.leaf(ncm(P,N))]
    for a,(c1,n1,_) in enumerate(lv):
        for c2,n2,_ in lv[a+1:]:
            if c1!=c2 and n1&n2: al.add('words.shared')
        for h,f,s,m,c in ef:
            for i,pr in enumerate(f.pairs):
                if set(pr)&n1 and not any((x.j*P.C+x.p,x.cm)==(i,c1) for x in s): al.add('words.burn')
    for Y in pending:
        s0,m0,c0=effects(P,Y); ws={x for p in Y.pairs for x in p}; ps={x.psi for x in m0+[c0] if x}
        for h,f,s,m,c in ef:
            if (ws&{x for p in f.pairs for x in p} or ps&{x.psi for x in m+([c] if c else [])}) and not({x.cm for x in s}&{x.cm for x in s0} or f.id==Y.id!=0): al.add('words.block')
    allf=ef+[(None,f)+effects(P,f) for f in forms]
    hon=[(ncm(P,N),nfs(P,N,top+3),N.avk) for N in notes if N.get('avk') in P.honest]
    for h,f,s,m,c in allf:
        tx=P.tx(f); rs=[r for r in P.runs if r.tx==tx]
        for cm,nf,avk in hon:
            js={x.j for x in s if x.cm==cm}|{x.j for x in s if set(f.pairs[x.j*P.C+x.p])&nf}
            if any(not any(r.acct.avk==avk and r.eff==eff(f) and r.lo<=j<r.hi for r in P.runs) for j in js): al.add('auth.unsigned')
        for r in P.runs:   # a descriptor of a run under another tx
            if r.acct.avk in P.honest:
                for j,A in enumerate(f.As):
                    if A in r.q.hd.As[r.lo:r.hi] and not any(t.acct is r.acct and t.eff==eff(f) and t.lo<=j<t.hi for t in P.runs): al.add('auth.moved')
        for r in rs:
            if r.eff!=eff(f): al.add('auth.display'); continue
            for i,ce in enumerate(r.q.cells):
                j=r.lo+i; tr=sorted([x for x in s+m if x.j==j],key=lambda x:x.p)
                if [(x.kind,x.k,x.psi,x.v) for x in tr]!=[(k,P.kap(N.rcm,N.pk),N.psi,N.v) for k,N,_ in ce.acts]: al.add('auth.display')
                if any(x.kind=='s' and x.ak!=P.ak(r.acct.avk,ce.bes[x.p]) for x in tr): al.add('auth.display')
                if bool(ce.fn)!=(j==len(f.As)-1): al.add('auth.display')
                if ce.fn and c and j==len(f.As)-1 and (f.fee>ce.fn[3] or f.cmx!=P.cm(P.kap(ce.fn[1],ce.fn[0]),P.chgpsi(f.As[-1]),(ce.fn[2]-f.fee)%P.MOD)): al.add('auth.limits')
                if h is not None and h>=(ce.eb+2)*P.E: al.add('auth.limits')
            i_=sum(x.v for x in s if r.lo<=x.j<r.hi); o_=sum(x.v for x in m if r.lo<=x.j<r.hi); lastc=r.hi==len(f.As)
            w=f.VW[-1].fn[1] if lastc and f.VW[-1] else 0
            if i_>o_+(w+f.vb if lastc else 0): al.add('auth.range')
            if f.id and i_-o_-w>f.vb: al.add('auth.deposit')
            for t in rs:
                if max(r.lo,t.lo)<min(r.hi,t.hi) and (r.lo,r.hi,r.acct.avk)!=(t.lo,t.hi,t.acct.avk): al.add('auth.range')
            if h is not None:
                shown=[N for ce in r.q.cells for k,N,_ in ce.acts if k=='o']+[Note(pk=ce.fn[0],rcm=ce.fn[1],v=(ce.fn[2]-f.fee)%P.MOD,psi=P.chgpsi(f.As[-1])) for ce in r.q.cells if ce.fn]
                for N in shown:
                    for a in P.honest.values():
                        for k in range(2):
                            if N.pk==a.pk(k) and ncm(P,N) not in sc and not credited(ch,a.full(k,N)): al.add('use.receive')
    hr=[r for r in P.runs if r.acct.avk in P.honest]
    if all(f.VW and all(f.VW) for h,f in fs):
        rn=lambda f:[r for r in hr if r.tx==P.tx(f)]
        if all(r.lo==0 and r.hi==len(f.As) for h,f in fs for r in rn(f)):   # net value that leaves the honest accounts
            held={x[0] for x in hon}|{ncm(P,N) for h,f in fs for r in rn(f) for ce in r.q.cells for k,N,_ in ce.acts if k=='s'}; P.nc=getattr(P,'nc',0)+1
            L=sum(f.vb+f.fee+sum(x.v for x in m+[c] if x.cm in held) for h,f,s,m,c in ef if not rn(f))+sum(x.v for _,x in made if x.cm not in held and x.cm not in sc)
            if L!=sum(x.v for h,f,s,m,c in ef if rn(f) for x in m+[c] if x.cm not in held): al.add('use.net')
        for h,f,s,m,c in ef:   # unseen cells take no approved value
            un=[j for j in range(len(f.As)) if not any(r.lo<=j<r.hi for r in rn(f))]
            if rn(f) and (f.vb>=0 or f.id) and sum(x.v for x in s if x.j in un)-sum(x.v for x in m if x.j in un)-(f.VW[-1].fn[1] if len(f.As)-1 in un else 0)<0: al.add('use.unseen')
    sig=lambda f,s,m,c:(eff(f),[(x.j,x.p,x.cm) for x in s],[(x.j,x.p,x.k,x.psi,x.v,f.pairs[x.j*P.C+x.p]) for x in m],f.VW[-1].fn,[w.eb for w in f.VW])
    by={}
    for h,f,s,m,c in allf:
        if f.VW and all(f.VW): by.setdefault(P.tx(f),[]).append(sig(f,s,m,c))
    if any(x!=l[0] for l in by.values() for x in l): al.add('auth.malleable')
    return al
def birth(ch,cm): return next((i//ch.P.E for i,l in enumerate(ch.lv) if cm in l),None)
def sweep(P,ch,a,k,N):
    "a credited note within the age bound can be swept: True if so (or if it is not owed)"
    h=len(ch)
    if not a.accept(k,N,ch) or (h+1>=2**P.dd and 'height' not in P.off): return True
    b=birth(ch,ncm(P,N))
    if b is not None and P.ep(h)-b>P.K: return True
    P.sw=getattr(P,'sw',0)+1
    try: pl=a.plan([(k,N)],[],(a.pk(0),N.v,0),eb=P.ep(h)); ch.apply([a.prove(pl,ch,h,0)]); return True
    except Refuse: return False
GAME={'supply.balance':'balance','supply.made':'balance','supply.cover':'balance','supply.pool':'balance','supply.respend':'one spend','supply.replay':'replay','supply.twin':'one psi','words.shared':'shared nullifier','words.burn':'burn','words.block':'block','auth.unsigned':'authority','auth.moved':'malleability','auth.display':'authority','auth.limits':'authority','auth.range':'authority','auth.deposit':'authority (deposit)','auth.malleable':'malleability','use.net':'balance','use.unseen':'authority','use.receive':'freeze','use.prove':'freeze','use.sweep':'freeze'}
def listD(P,chains=(),forms=(),notes=(),plans=(),top=0):
    "the list D: validator's calls, witness checks, named notes (keys, cm, mk, nf), plans, runs"
    P.log={}; runs,sigs=list(P.runs),set(P.sigs)
    for ch in chains:
        c=Chain(P)
        for b in ch.blocks: c=c.apply(b)
    for an,f,withS in forms:
        P.tx(f)
        for j in range(len(f.As)):
            try:
                V(P,an,f,j,f.VW[j])
                if withS: S(P,f,j,f.SW[j])
            except Refuse: pass
    for N in notes:
        P.pk(N.ak,N.nk); ncm(P,N); nfs(P,N,top)
        if 'avk' in N: P.ak(N.avk,N.be)
    for pl in plans: pl.owner.plan(*pl.args)
    for r in runs:
        for i in range(len(r.q.cells)): r.acct.recompute(r.q,i)
        P.msg(P.tx(r.q.hd),r.lo,r.hi)
    P.runs,P.sigs=runs,sigs; D=P.log; P.log=None; return D
def finder(D):
    seen={}; out=[]
    for k,v in D.items():
        if k[0]=='key': continue
        if v==0: out.append((k[0],'0'))
        if v in seen: out.append(tuple(sorted((k[0],seen[v][0]))))
        seen[v]=k
    return out
