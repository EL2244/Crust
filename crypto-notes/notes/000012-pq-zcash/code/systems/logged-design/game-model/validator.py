# validator
from proofs import *
Block=NT('Block','forms mints take tops roots seals ext',defaults=((),))   # forms: ((key,Form,stubs),..); mints ((ow,r,v),..); take: clear coinbase outputs ((key,v),..) or None
class Bad(Exception): pass
def need(c,k):
    if not c and on(k): raise Bad(k)
def citable(s,t,l):
    r=rule(s,t)
    if not (l<=t and (t<l+r.Lam or not on('V2.life'))): return False
    rs=[x for x in s.rules if x.t0<=t]
    for i,b in enumerate(rs):
        if b.moved and (on('B.later') or i==len(rs)-1):
            f0=era(rs[i-1],b.t0-1)
            if on('B.idx') and (idx(b,l)<f0 or idx(rs[i-1],l)<f0 or idx(r,l)<f0): return False
            if on('B.l') and l<b.t0 and not (b.depth==rs[i-1].depth and all(b.t0<l+x.Lam for x in rs[:i])): return False
    return True
def V1s(r,f):   # the part of V1 that reads signed data only
    n=f.n; C=C_(n)
    if not (len(f.a)==C and len(f.cm)==n and len(f.parts)==n and n>=1): raise Bad('fmt')
    need(2<=n<NMAX,'V1.n'); need(f.br is r.name,'V1.br'); need(min(C,r.Rs)<=f.R,'V1.Rlo'); need(f.R<=min(C,PL),'V1.Rhi'); need(abs(f.vbal)<VB,'V1.vbal')
    if f.tp is not None and not (f.tp[0] or f.tp[1]): raise Bad('fmt')
def vform(s,t,r,f,stubs,files,utxo,skip=False,nosig=False):
    V1s(r,f); n=f.n
    if not (rng_(f.l,len(s.rs))): raise Bad('V2.l')
    x=stm(s,f,r)
    if len(f.nf0)!=n or (len(f.nf1 or ())!=n if x.p else f.nf1 is not None): raise Bad('fmt.p')
    if len(f.sigs)!=(len(f.tp[0]) if f.tp else 0) and not nosig: raise Bad('fmt.sig')
    need(f.exp==0 or f.exp>=t,'V1.exp'); need(floor(r,f,x.p)<=f.fee,'V1.floor'); need(0<=f.fee<VB,'V1.fee')
    if x.K is None: raise Bad('V1.K')
    if not citable(s,t,f.l): raise Bad('V2')
    if not skip:
        de=era(r,t)-x.e
        for J in range(n):
            need(f.nf0[J] not in files.get(x.e,()),'V3.0')
            if x.p: need(f.nf1[J] not in files.get(x.e+1,()),'V3.1')
            if de not in ((0,1) if x.p else (0,)):
                if on('V2.life') and on('B.idx') and on('B.later') and on('B.gap'): raise Exception('era out of e..e+p')
                continue
            if on('V3.file'): files[x.e+de]=files.get(x.e+de,frozenset())|{(f.nf0,f.nf1)[de][J]}
    if stubs is not None:
        if sorted(k for k,_ in stubs)!=sorted([('s',u) for u in range(-(-C_(n)//SH))]+[('a',g) for g in range(f.R)]): raise Bad('fmt.stubs')
        if not skip:
            for k,d in stubs:
                if k[0]=='s': need(rec(x,k[1],d) in w.ground,'V5')
    ins,outs=f.tp or ((),()); took=0
    for i,(tx,ix,dt) in enumerate(ins):
        c=utxo.get((tx,ix))
        if c is None: raise Bad('Tr.held')
        need(c[2]==dt,'Tr.date'); need(c[3]<=t,'Tr.ripe'); took+=c[1]
        if on('Tr.once'): del utxo[tx,ix]
        if not nosig: need(f.sigs[i] is H('sig',c[0],x.m) and f.sigs[i] in w.sigs,'Tr.sig')
    need(all(v>=0 for _,v in outs),'Tr.neg'); need(sum(v for _,v in outs)-took==f.vbal,'Tr.bal')
    for i,(o,v) in enumerate(outs): utxo[x.m,i]=(o,v,0 if ins else t+1,0)
    return x
def walk(r,n,cts,seen,dp,cnt):
    need(dp<=DMAX,'V7.depth')
    if not (r.stage=='M' and n.ty[0] is r.name and n.ty[1] in r.Ks and len(n.slots)==n.ty[2]): raise Bad('V6.ty')
    need(n.D[1]<=RD and n.D[2]<2**n.D[1],'V7.root'); q=q1(n); need(q not in seen,'V7.q1'); seen[q]=n; live=0
    for s in n.slots:
        if s.lst is None:
            if s!=VOID: raise Bad('V7.void')
            continue
        need(admits(n.ty,s.lst,r.Ks),'V7.list')
        if s.ch is None: need(s.pi==8 if s.lst[0]=='L' else s.pi>=9,'V7.pi'); continue
        if isinstance(s.ch,Node):
            live+=walk(r,s.ch,cts,seen,dp+1,cnt); l,p,nm,pb=('N',s.ch.ty[1]),npi(s.ch),nname(s.ch),nname(s.ch)
        else:
            c=cts.get(s.ch[1:])
            if c is None: raise Bad('V6.else')
            cnt[s.ch[1:]]+=1; live+=1; l,p,nm,pb=clist(c),8,cname(c),cpub(c)
        need(s.lst==l,'V7.lst'); need(s.pi==p,'V7.pi'); need(s.name is nm,'V7.name'); need(s.nv is H('nv',q,n.last,pb),'V7.nv')
    need(8<=S_(n)<=SMAX,'V7.S'); need(live>0,'V7.live'); return live
def rootsof(seen):
    o=[]
    for n in seen.values():
        for x in ((n.D[0],n.D[1]),(n.last,n.D[1])):
            if x not in o: o.append(x)
    return o
def covers(r,cts,tops,roots,seals,skips=()):
    cnt=collections.Counter(); seen={}; it=collections.Counter(); slow=0; tm=0
    for n in tops: walk(r,n,cts,seen,1,cnt)
    need(len(set(roots))==len(roots) and set(roots)==set(rootsof(seen)),'V8')
    for i,s in enumerate(seals):
        res=[]; ty=collections.Counter()
        for x in s.items:
            o=(tops[x[1]] if rng_(x[1],len(tops)) else None) if x[0]=='top' else cts.get(x[1:])
            if o is None: raise Bad('V6.else')
            res.append(o); it[x]+=1
            if x[0]=='full': ty[clist(o)]+=1
            slow+=x[0]=='top'
        slow+=sum(v for v in ty.values() if v<3); tm+=5+sum(8+v for v in ty.values() if v>=3)
        if i not in skips: need(vseal(r,s,res),'V9')
    for k in cts:
        f,h,c=it[('full',)+k],it[('head',)+k],cnt[k]
        need(f+c>=1,'V6.every'); need(f+c<=1,'V6.one'); need(h>=min(c,1),'V6.head'); need(h<=c,'V6.head1')
    for i in range(len(tops)): need(it['top',i]>=1,'V6.top'); need(it['top',i]<=1,'V6.top1')
    return slow,tm+8*slow+len(seen),len(seen)
def apply(s,b,skipf=None,skips=(),nopool=False,join=False):
    t=s.t; r=rule(s,t); er=era(r,t); files=dict(s.files); utxo=dict(s.utxo); lv=[]; info=[]
    due=s.mints[t-MD] if t>=MD else ()
    for i,(ow,_,v) in enumerate(due): lv.append(wd(mkcm(ow,*mintal(t-MD,i),v),er,1))
    need(len(b.mints)<=MMAX and all(rng_(v,VB) for _,_,v in b.mints),'mint.fmt')
    cts={}; by=3*len(b.mints)+len(b.roots); fees=burn=nin=0; pool=s.pool+sum(v for _,_,v in b.mints)
    if len({k for k,_,_ in b.forms})!=len(b.forms): raise Bad('fmt.key')
    for k,f,st in b.forms:
        x=vform(s,t,r,f,None if join else st,files,utxo,skip=(k==skipf),nosig=join); info.append(x)
        lv+=[wd(c,er,1) for c in f.cm]; nin+=f.n; fees+=f.fee; burn+=floor(r,f,x.p); by+=floor(r,f,x.p)//max(r.pr,1); pool-=f.vbal+f.fee
        if not join:
            for g in range(C_(f.n)): cts[k,g]=content(x,st,g)
    if b.ext and not r.t0: raise Bad('kind')
    lv+=[wd(y,er,2) for y in b.ext]      # leaves of another class, which a branch may add; counted in room
    need(nin+len(due)+len(b.ext)<r.room,'V10.room')
    if b.forms or b.mints: need(t+MD<HM(r) and era(r,t+MD)<FMAX,'V10.t')
    if not join:
        slow,tm,nn=covers(r,cts,b.tops,b.roots,b.seals,skips); c=r.cap
        need(by+2*nn+sum(x.ln for x in b.seals)<=c.bytes,'V10.bytes'); need(len(cts)<=c.groups,'V10.groups'); need(len(b.seals)<=c.seals,'V10.seals')
        need(nn<=len(cts)+c.xnodes,'V10.nodes'); need(slow<=c.slow,'V10.slow'); need(tm+len(cts)+sum(1 for x in cts.values() if x.ra)<=c.time,'V10.time')
    tk=b.take or ()
    need(all(v>0 for _,v in tk) and sum(v for _,v in tk)+sum(v for _,_,v in b.mints)<=SUB+fees-burn-r.pr*max(len(b.mints)-1,0),'V11.cb')
    if not nopool: need(pool>=0,'V11.pool')
    for i,(o,v) in enumerate(tk): utxo[H('cb',t,tk),i]=(o,v,t+1,t+MD)
    n=St(); n.par=s; n.t=t+1; n.rs=s.rs+((H('rc',s.rs[-1],t,tuple(lv[:r.room])) if lv and t<HM(r) else s.rs[-1]),)
    n.files=files; n.pool=pool; n.utxo=utxo; n.mints=s.mints+(b.mints,); n.blk=b; n.rules=s.rules; n.info=tuple(info); return n
def ok(s,b,**k):
    try: return apply(s,b,**k)
    except Bad as e:
        w.why=str(e); return None
def chain(s):
    o=[]
    while s.par is not None: o.append(s); s=s.par
    return o[::-1]
EMPTY=Block((),(),None,(),(),())
