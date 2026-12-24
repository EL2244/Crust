# Monitors: one alarm for each clause on supply, shown words, authority, use of notes, delivery and shares.
from wallet import *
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
def deliver(P,ch,f,r,al):
    "lines of a run on a mined tx: payees and the account find their notes from keys and chain"
    P.dl=getattr(P,'dl',0)+1
    for k,fp,N,x in r.lines:
        if k=='void':
            if N.v: al.add('memo.void')
        elif k=='to':
            for a,ad,ver in getattr(P,'addrs',()):
                if Memo(P,ver).fp(ad)==fp and not any(g[1]==N and g[2:]==(fp,x) and N.pk==a.pk(g[0]) for g in a.found(ch)): al.add('memo.payee')
        else:
            N=Note(N,v=N.v-f.fee) if k=='fee' else N
            if r.acct and N.v and not any(g[1]==N and N.pk==r.acct.pk(g[0]) for g in r.acct.found(ch)): al.add('memo.own')
def funded(f,s,m,rs,al):
    one={(r.lo,r.hi):r for r in rs}.values()
    for r in rs:
        if sum(x.v for x in s if r.lo<=x.j<r.hi)!=sum(x for _,x in r.pays[0])+sum(r.pays[1]): al.add('share.net')
        if any(not any((y.psi,y.v)==(N.psi,N.v) for y in m) or x<0 for N,x in r.pays[0]): al.add('share.shown')
        if r.ln and r.pays[1][1]!=f.vb: al.add('share.lane')
        if r.hi<len(f.As) and r.pays[1][0]: al.add('share.fee')
        if any((t.lo,t.hi)==(r.lo,r.hi) and (sorted((N.pk,N.v,x) for N,x in t.pays[0]),t.pays[1])!=(sorted((N.pk,N.v,x) for N,x in r.pays[0]),r.pays[1]) and not r.card.single for t in rs): al.add('share.screen')
    for y in m if not dup([y.psi for y in m]) else ():
        if sum(x for r in one for N,x in r.pays[0] if N.psi==y.psi)>y.v: al.add('share.twice')
    if sum(r.pays[1][0] for r in one)>f.VW[-1].fn[1] or sum(r.pays[1][1] for r in one)>max(f.vb,0) or any(r.pays[1][1]*f.vb<0 or abs(r.pays[1][1])>abs(f.vb) for r in one): al.add('share.twice')
def monitor(P,ch,notes=(),pending=(),forms=()):
    al=set(); fs=ch.forms(); ef=[(h,f)+effects(P,f) for h,f in fs]; top=len(ch)//P.E
    made=[(h,x) for h,f,s,m,c in ef for x in m+([c] if c else [])]; made+=[(h,Rec(k=m[1],psi=P.H('mint',m[0]) if not{'tag_mint','i_mint_id'}&P.off else P.H('pad',*m[3]) if 'tag_mint' in P.off else 0,v=m[2],cm=P.mint(m),mint=1)) for h,ms in enumerate(ch.mints) for m in ms]; spent=[(h,x) for h,f,s,m,c in ef for x in s]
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
                if set(pr)&n1 and not any((x.j*f.get('C',P.C)+x.p,x.cm)==(i,c1) for x in s): al.add('words.burn')
    for Y in pending:
        s0,m0,c0=effects(P,Y); ws={x for p in Y.pairs for x in p}; ps={x.psi for x in m0+[c0] if x}
        for h,f,s,m,c in ef:
            if (ws&{x for p in f.pairs for x in p} or ps&{x.psi for x in m+([c] if c else [])}) and not({x.cm for x in s}&{x.cm for x in s0} or f.id==Y.id!=0): al.add('words.block')
    allf=ef+[(None,f)+effects(P,f) for f in forms]
    hon=[(ncm(P,N),nfs(P,N,top+3),N.avk) for N in notes if N.get('avk') in P.honest and P.honest[N.avk].safe()]
    def quo(avk,f,j): a=P.honest[avk]; return len(a.bad())+len({r.key for r in P.runs if r.avk==avk and not r.tmp and r.dev.honest and r.eff==eff(f) and r.lo<=j<r.hi})>=max(a.t,1)
    for h,f,s,m,c in ef:
        if f.br!=P.at(h).br: al.add('auth.limits')
        if c and all(f.VW) and ([(x.cm,x.psi) for x in m]!=[(f.pairs+[0]*9)[x.j*f.C+x.p] for x in m] or len(s)+len(m)!=len(f.pairs) or f.cmx!=c.cm) and not{'V6o0','V6o1','i_psi'}&P.off: al.add('supply.made')
        if f.id in P.lown and not any(r.ln and r.eff==eff(f) for r in P.runs): al.add('auth.moved')
    for h,f,s,m,c in allf:
        tx=P.tx(f); rs=[r for r in P.runs if r.tx==tx]
        for cm,nf,avk in hon:
            js={x.j for x in s if x.cm==cm}|{x.j for x in s if set(f.pairs[x.j*f.get('C',P.C)+x.p])&nf}
            js|={i//f.get('C',P.C) for i,pr in enumerate(f.pairs) if set(pr)&nf}
            if any(not quo(avk,f,j) for j in js): al.add('auth.unsigned')
        for r in P.runs:   # a descriptor of a run under another tx
            if r.avk in P.honest and not r.tmp and P.honest[r.avk].safe():
                for j,A in enumerate(f.As):
                    if A in r.q.hd.As[r.lo:r.hi] and not quo(r.avk,f,j): al.add('auth.moved')
        for r in rs:
            if r.eff!=eff(f): al.add('auth.display'); continue
            for i,ce in enumerate(r.q.cells):
                j=r.lo+i; tr=sorted([x for x in s+m if x.j==j],key=lambda x:x.p)
                if [(x.kind,x.k,x.psi,x.v) for x in tr]!=[(k,P.kap(N.rcm,N.pk),N.psi,N.v) for k,N,_ in ce.acts]: al.add('auth.display')
                if any(x.kind=='s' and x.ak!=P.ak(r.avk,ce.bes[x.p]) for x in tr): al.add('auth.display')
                if bool(ce.fn)!=(j==len(f.As)-1): al.add('auth.display')
                if ce.fn and c and j==len(f.As)-1 and (f.fee>ce.fn[3] or f.cmx!=P.cm(P.kap(ce.fn[1],ce.fn[0]),P.chgpsi(f.As[-1]),(ce.fn[2]-f.fee)%P.MOD)): al.add('auth.limits')
                if h is not None and (h>=(ce.eb+2)*P.E or 0<r.q.hd.exp<h): al.add('auth.limits')
            i_=sum(x.v for x in s if r.lo<=x.j<r.hi); o_=sum(x.v for x in m if r.lo<=x.j<r.hi); lastc=r.hi==len(f.As)
            w=f.VW[-1].fn[1] if lastc and f.VW[-1] else 0
            if P.dev!='range' and not P.row(f.br).joint and (r.lo,r.hi)!=(0,len(f.As)): al.add('auth.whole')
            if r.q.hd.exp==0 and all(ce.eb==INF for ce in r.q.cells): al.add('auth.limits')
            if h is not None and r.lines is not None: deliver(P,ch,f,r,al)
            if P.row(f.br) and P.row(f.br).joint: funded(f,s,m,rs,al); i_=-99
            if i_>o_+(w+f.vb if lastc else 0): al.add('auth.range')
            if f.id and i_-o_-w>f.vb: al.add('auth.deposit')
            for t in rs:
                if max(r.lo,t.lo)<min(r.hi,t.hi) and (r.lo,r.hi,r.au)!=(t.lo,t.hi,t.au): al.add('auth.range')
            if h is not None:
                shown=[N for ce in r.q.cells for k,N,_ in ce.acts if k=='o']+[Note(pk=ce.fn[0],rcm=ce.fn[1],v=(ce.fn[2]-f.fee)%P.MOD,psi=P.chgpsi(f.As[-1])) for ce in r.q.cells if ce.fn]
                for N in shown:
                    for a in P.honest.values():
                        for k in range(2):
                            if N.pk==a.pk(k) and ncm(P,N) not in sc and not credited(ch,a.full(k,N)): al.add('use.receive')
    hr=[r for r in P.runs if r.avk in P.honest and P.honest[r.avk].safe()]
    if all(f.VW and all(f.VW) for h,f in fs):
        rn=lambda f:[r for r in hr if r.tx==P.tx(f)]
        if all(r.lo==0 and r.hi==len(f.As) for h,f in fs for r in rn(f)):   # net value that leaves the honest accounts
            held={x[0] for x in hon}|{ncm(P,N) for h,f in fs for r in rn(f) for ce in r.q.cells for k,N,_ in ce.acts if k=='s'}; P.nc=getattr(P,'nc',0)+1
            L=sum(f.vb+f.fee+sum(x.v for x in m+[c] if x.cm in held) for h,f,s,m,c in ef if not rn(f))+sum(x.v for _,x in made if x.cm not in held and x.cm not in sc)
            if L!=sum(x.v for _,x in made if 'mint' in x and x.cm not in held)+sum(x.v for h,f,s,m,c in ef if rn(f) for x in m+[c] if x.cm not in held): al.add('use.net')
        for h,f,s,m,c in ef:   # unseen cells take no approved value
            un=[j for j in range(len(f.As)) if not any(r.lo<=j<r.hi for r in rn(f))]
            if rn(f) and not P.row(f.br).joint and (f.vb>=0 or f.id) and sum(x.v for x in s if x.j in un)-sum(x.v for x in m if x.j in un)-(f.VW[-1].fn[1] if len(f.As)-1 in un else 0)<0: al.add('use.unseen')
    sig=lambda f,s,m,c:(eff(f),[(x.j,x.p,x.cm) for x in s],[(x.j,x.p,x.k,x.psi,x.v,f.pairs[x.j*f.get('C',P.C)+x.p]) for x in m],f.VW[-1].fn,[w.eb for w in f.VW])
    by={}
    for h,f,s,m,c in allf:
        if f.VW and all(f.VW): by.setdefault(P.tx(f),[]).append(sig(f,s,m,c))
    if any(x!=l[0] for l in by.values() for x in l): al.add('auth.malleable')
    return al
def birth(ch,cm): return next((i//ch.P.E for i,l in enumerate(ch.lv) if cm in l),None)
def sweep(P,ch,a,k,N):
    "a credited note within the age bound can be swept: True if so (or if it is not owed)"
    h=len(ch); P.cur=P.use(P.at(h)).br
    if not a.accept(k,N,ch) or (h+1>=2**P.dd and 'height' not in P.off): return True
    b=birth(ch,ncm(P,N))
    if b is not None and P.ep(h)-b>max(r.K for r in P.rows if r.h0<=h): return True
    P.sw=getattr(P,'sw',0)+1
    good=[i for i in range(len(a.devs)) if i not in a.bad()]
    if len(good)<max(a.t,1): return True
    try: pl=(a.pay([(k,N)],[],0,eb=P.ep(h),Q=good[:max(a.t,1)]) if P.memo_on else a.plan([(k,N)],[],(a.pk(0),N.v,0),eb=P.ep(h),Q=good[:max(a.t,1)])); ch.apply([a.prove(pl,ch,h,0)]); return True
    except Refuse: return False
