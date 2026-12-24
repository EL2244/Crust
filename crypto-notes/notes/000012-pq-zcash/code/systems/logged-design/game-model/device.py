# device, wallet, Scan
from validator import *
def G(*a): return H('G',*a)
SOLO=(0,1,2); HAC=2; NK=2      # solo accounts of a seed, the one with handles, keys a text; other accounts are refused
PARS={'pA':1,'pB':2}                          # par -> |ct|
Bid=NT('Bid','nm br scan pay')                # image: branch rule, lists
File=NT('File','t lv vr'); Str=NT('Str','par pk ek lb sa'); Ros=NT('Ros','name t ent')
def kz(sd,nm): return G(sd,'z',w.pid,nm)
UW=0      # the upgrade word of honest keys
def kleaf(sd,nm): return leaf(Fk(kz(sd,nm)),UW)
def entry(sd,nm): return (kleaf(sd,('m',nm)),G(sd,'part',w.pid,nm))
def solo(sd,a): return File(1,(kleaf(sd,('s',a)),),G(sd,'vr',w.pid,('s',a)))
def shared(R): return File(R.t,tuple(e[0] for e in R.ent),G('vrs',w.pid,R))
def fseat(F): return tree(F.lv),G(F.vr,'hv'),2**F.t-1
def fkd(F): return mkkd(*fseat(F))
def keys(vr,par,kind,lab): return G(vr,'bl'+kind,par,lab),G(vr,'nk'+kind,par,lab)
def kidx(vr,par,lb): return G(vr,'i',par,lb).rnd%NK
def dk(vr,par,i): return G(vr,'dk',par,i)
def mkstr(F,par,lb): return Str(par,mkpk(fkd(F),*keys(F.vr,par,'a',lb)),H('ek',dk(F.vr,par,kidx(F.vr,par,lb)),PARS[par]),lb,G(F.vr,'sa',par,lb))
def mkhan(F,par,r): return H('ow',G(F.vr,'rcmh',par,r),mkpk(fkd(F),*keys(F.vr,par,'h',r))),r
def fp(s): return H('fp',s.sa,s.par,s.pk,s.ek,s.lb)
def r2(r): return r[1] if isinstance(r,tuple) else r      # r = r1|r2, pad on r2; option narrow: r whole
def clear(sd,a): return H('cpk',G(sd,'cs',a))
def decaps(d,ct): return H('kk',ct.a[0],ct.a[1]) if isT(ct,'ct') and isT(ct.a[0],'ek') and ct.a[0].a[0] is d else H('rej',d,ct)
def kK(par,K1,ct,ek,pk,lb,sa):      # addresses share KEM keys; the digest binds the key to one address string; an alias (option meet) is a planted collision: another string with the same key
    return G(K1,'K',par,H('dg',sa.a[0] if isT(sa,'alias') else sa,ct,H('he',ek),pk,lb))
def mkpart(s,coin,v,text,al,J):
    ct=H('ct',s.ek,coin); K1=H('kk',s.ek,coin); K=kK(s.par,K1,ct,s.ek,s.pk,s.lb,s.sa)
    p=(PARS[s.par],(X(H('pd',K,al,J),(v,text)),ct,X(G(K1,'mask',s.par,H('he',s.ek),al,J),(s.lb,0))))
    return p,H('ch',K,al,lam(p),J)
Inp=NT('Inp','par kind lab rcm v al j')
Req=NT('Req','acct ros par br bid n R vbal exp tp cv ins outs w cap lmax r th seats g k kd over')
Pl=NT('Pl','f m kd F os cs wits rec')
def build(q,F,kd,seatF=None):
    """all groups of a request on file F (keys) and kd; wits lack b, s, Y, uw, k"""
    n=q.n; C=C_(n); vr=F.vr; ov=dict(q.over); os_=[]
    for J,i in enumerate(q.ins):
        os_.append(None if i is None else Op(ov.get(('kd',J),kd),*(ov.get(('keys',J)) or keys(vr,i.par,i.kind,i.lab)),i.rcm,i.v,i.al,i.j))
    rec=tuple(('f',o[3],0,0) if o[0]=='f' else ('s',o[2],fp(o[1]),o[3][:1]) for o in q.outs)
    sl=X(G(vr,'seal',q.par,q.r),rec); okk=G(vr,'ok',q.par)
    ow0=ov.get('ow0') or H('ow',H('ch0',okk,H('eta',q.r,q.w,sl)),mkpk(fkd(F),*keys(vr,q.par,'c',q.r)))
    vo=[q.w]+[o[3] if o[0]=='f' else o[2] for o in q.outs]+[0]
    oo=os_+[None]; cs=[o_c(o) if o else 0 for o in oo]; tm=(seatF or fseat(F))[2]
    Ds=[];sm=[];ac=[];rm=[];s=ov.get('sm',0);a=0;r=tm;wl=[]
    for g in range(C):
        wv,cp,lm=(q.w,q.cap,q.lmax) if g==0 else (ov.get(('w',g),vo[2*g]),ov.get(('cap',g),0),ov.get(('lmax',g),q.lmax))
        wl.append((wv,cp,lm)); Ds.append(mkD(ow0 if g==0 else 0,wv,cp,lm,tid(q.tp),cs[2*g],cs[2*g+1]))
        s=(s+sum(o.v for o in oo[2*g:2*g+2] if o)-vo[2*g+1]-wv-(q.vbal if g==0 else 0))%MOD
        if q.seats[g] is not None: a|=1<<q.seats[g]; r//=2
        sm.append(s if g<C-1 else ov.get('sm',0)); ac.append(a); rm.append(r)
    A=tuple(name(mkB(q.th[g],sm[g],ac[g],rm[g],Ds[g],kd,n,g)) for g in range(C))
    parts=[(n,(sl,X(H('pd0',okk,mkal(A,0),r2(q.r)),(q.w,0)),q.r))]; ows=[ow0]
    for J,o in enumerate(q.outs,1):
        if o[0]=='f': parts.append(o[2]); ows.append(o[1])
        else:
            p,rcm=mkpart(o[1],G(G(vr,'og'),'coin',o[1].par,o[1],q.r,J),o[2],o[3],mkal(A,J//2),J)
            parts.append(ov.get(('part',J),p)); ows.append(H('ow',rcm,o[1].pk))
    if 'part0' in ov: parts[0]=ov['part0']
    ows.append(0)
    f=Form(q.br,n,q.R,q.vbal,q.exp,q.tp,A,(None,)+tuple(mkcm(ows[J],mkal(A,J//2),J%2,vo[J]) for J in range(1,n)),tuple(parts),None,None,None,None,())
    st=seatF or fseat(F)
    wits=[Wit(kd,q.th[g],sm[g],ac[g],rm[g],q.th[g-1],sm[g-1],ac[g-1],rm[g-1],Ds[g-1],*wl[g],tuple(ows[2*g:2*g+2]),tuple(vo[2*g:2*g+2]),Seat(*st,q.seats[g] is not None,0,0,q.seats[g] or 0,0),None,0,0) for g in range(C)]
    return Pl(f,mk_m(f),kd,F,tuple(os_),tuple(cs[:n]),wits,rec)
Ent=NT('Ent','sd nm q pl reply')
def rosok(R,sd,place):
    N=len(R.ent); lv=[e[0] for e in R.ent]
    need(2<=R.t,'A.t2'); need(R.t<=N,'A.tN')
    if not (1<=N<=PL and 0<=R.t<=PL and rng_(place,N)): raise Bad('fmt')
    need(all(lv[i].rnd<lv[i+1].rnd for i in range(N-1)),'A.rise'); need(all(lv[p] is not pad(p) for p in range(N)),'A.pad'); need(R.ent[place]==entry(sd,R.name),'A.own')
OVR={'kd':'A.inkd','keys':'A.inkeys','ow0':'A.chg','sm':'A.sm0','w':'A.wg','cap':'A.capg','lmax':'A.lmax1','part':'A.part','part0':'A.part0'}
def tests(sd,q):
    r=q.bid.br; n=q.n; C=C_(n); real=[i for i in q.ins if i]
    if not (len(q.ins)==n and len(q.outs)==n-1 and len(q.th)==C==len(q.seats) and rng_(q.g,C) and n>=1): raise Bad('fmt')
    for k,_ in q.over: need(False,OVR[k if isinstance(k,str) else k[0]])
    ons=[(g,p) for g,p in enumerate(q.seats) if p is not None]
    if q.ros:
        if q.seats[q.g] is None:
            need(False,'A.at'); pl=[p for p,e in enumerate(q.ros.ent) if e==entry(sd,q.ros.name)] or [0]; rosok(q.ros,sd,pl[0])
        else: rosok(q.ros,sd,q.seats[q.g])
        need(tid(q.tp)==0,'A.id0'); need(real,'A.real'); F=shared(q.ros); nm=('m',q.ros.name); kd=fkd(F); sF=None
    else:
        need(q.acct in SOLO,'A.acct'); F=solo(sd,q.acct); nm=('s',q.acct); kd=fkd(F); sF=None
        if not real:
            kd=q.kd; sF=(0,0,1); need(q.g==0,'A.dep0'); need(q.tp and any(o is clear(sd,q.acct) for o,_ in q.cv),'A.depkey')
        need(q.seats[q.g]==0,'A.at')
    need(q.br is r.name,'A.br'); need(q.par in q.bid.scan,'A.par'); need(all(i.par in q.bid.scan for i in real),'A.ipar')
    for o in q.outs:
        if o[0]=='f': need(o[3]==0,'A.fill0')
        else:
            if o[1].par not in PARS: raise Bad('fmt')
            need(o[1].par in q.bid.pay,'A.ppar'); need(isT(o[1].ek,'ek') and o[1].ek.a[1]==PARS[o[1].par],'A.ek')
    need(len(ons)==F.t,'A.t'); need(len({p for _,p in ons})==len(ons),'A.dist'); need(all(p<len(F.lv) for _,p in ons),'A.pN'); need(all(g<q.R for g,_ in ons),'A.gR')
    P=build(q,F,kd,sF); need(len({c for c in P.cs if c})==len(real),'A.distin')
    if on('A.V1'): V1s(r,P.f._replace(br=r.name))
    vo=[x for W_ in P.wits for x in W_.vo]
    need(all(rng_(v,VB) for v in vo+[i.v for i in real]) and rng_(q.lmax,LB) and rng_(q.cap,VB),'A.rng')
    need(floor(r,P.f,1)<=q.cap,'A.floor'); need(q.cap<=q.w,'A.capw')
    need(sum(i.v for i in real)==sum(vo)+q.vbal,'A.bal')
    ti,to=q.tp or ((),())
    if len(q.cv)!=len(ti): raise Bad('fmt')
    need(sum(v for _,v in to)-sum(v for _,v in q.cv)==q.vbal and all(v>=0 for _,v in to),'A.tbal')
    return P,nm,real
def Approve(sd,q):
    try: P,nm,real=tests(sd,q)
    except Bad as e: w.why=str(e); return None
    z=kz(sd,nm); ap=None
    if real or not on('A.noprove'): tk=G(G(sd,'tn',w.pid,nm),q.bid.br.name,z,nm,*[v if on('tape.'+k) else 0 for k,v in dict(k=q.k,m=P.m,bid=q.bid,req=G('req',q),g=q.g).items()]); ap=aprove(q.bid.br.name,P.m,q.g,z,q.k,tk); w.out|=w.tape.setdefault(tk,(P.m,q.g,q.k,q.bid))!=(P.m,q.g,q.k,q.bid)
    sg={}
    for o,_ in q.cv:
        if not q.ros and any(o is clear(sd,a) for a in ((q.acct,) if on('A.depkey') else SOLO)): sg[o]=H('sig',o,P.m); w.sigs.add(sg[o])
    e=Ent(sd,nm,q,P,ap); w.log.append(e); return ap,sg
def Wd(R,Xb): return G('Wd',fkd(shared(R)) if on('F.kd') else 0,Xb if on('F.X') else 0)
def mkR(sd,Xb,pl):
    R=Xb._replace(ent=tuple(entry(sd,Xb.name) if p==pl and on('F.write') else e for p,e in enumerate(Xb.ent))); rosok(R,sd,pl); return R
def tau(sd,nm,wd_): return G(sd,'tau',w.pid,nm,wd_)
def Addr(sd,bid,par,lab,acct=None,Xb=None,pl=None,ta=None,handle=False):
    try:
        need(par in bid.scan,'Ad.par')
        if Xb: R=mkR(sd,Xb,pl); need(ta is tau(sd,R.name,Wd(R,Xb)),'Ad.tau'); F=shared(R); src=('r',R)
        else: need(acct in SOLO,'Ad.acct'); need(not handle or acct==HAC,'Ad.hand'); F=solo(sd,acct); src=('s',sd)
    except Bad as e: w.why=str(e); return None
    o=(mkhan if handle else mkstr)(F,par,lab); w.addr.append((src,o,handle,sd)); return o
Cr=NT('Cr','o inp t b pos text rec live sure F')
def trial(F,par,f,J,chg,oth):
    ln,p=f.parts[J]; al=mkal(f.a,J//2); vr=F.vr
    if not (isinstance(p,tuple) and len(p)==3): return
    if J==0:
        if not chg or ln!=f.n: return
        okk=G(vr,'ok',par); y=unX(H('pd0',okk,al,r2(p[2])),p[1])
        if y is None or y[1]!=0: return
        yield Inp(par,'c',p[2],H('ch0',okk,H('eta',p[2],y[0],p[0])),y[0]-f.fee,al,0),None,unX(G(vr,'seal',par,p[2]),p[0])
    elif oth and ln==PARS[par]:
        for i in range(NK):
            d=dk(vr,par,i); ek=H('ek',d,PARS[par]); K1=decaps(d,p[1]); y=unX(G(K1,'mask',par,H('he',ek),al,J),p[2])
            if y is None or y[1]!=0 or (on('S.i') and kidx(vr,par,y[0])!=i): continue
            s=mkstr(F,par,y[0]); K=kK(par,K1,p[1],ek,s.pk,s.lb,s.sa); z=unX(H('pd',K,al,J),p[0])
            if z is not None: yield Inp(par,'a',s.lb,H('ch',K,al,lam(f.parts[J]),J),z[0],al,J%2),z[1],None
def islive(s,o,b): return not any(name(o_y(o,f)) in v for f,v in s.files.items() if f>=b)
def ScanF(F,s,pars,chg=True,oth=True,mint=True):
    out=[]; kd=fkd(F)
    for st in chain(s):
        t=st.t-1; b=era(rule(s,t),t)
        for par in pars:
            if mint and t>=MD:
                for i,(ow,r,v) in enumerate(st.mints[t-MD]):
                    if mkhan(F,par,r)[0] is ow:
                        ip=Inp(par,'h',r,G(F.vr,'rcmh',par,r),v,*mintal(t-MD,i)); out.append([ip,t,b,('m',t,i),None,None,None])
            for k,f,_ in st.blk.forms:
                for J in range(f.n):
                    for ip,tx,rc in trial(F,par,f,J,chg,oth):
                        o=Op(kd,*keys(F.vr,par,ip.kind,ip.lab),*ip[3:])
                        if rng_(ip.v,VB) and (o_cm(o) is f.cm[J] or not on('S.cm')): out.append([ip,t,b,('f',t,k,J),tx,rc,f])
    os_=[Op(kd,*keys(F.vr,x[0].par,x[0].kind,x[0].lab),*x[0][3:]) for x in out]
    nms={name(o_y(o,f)) for o in os_ for f in range(FMAX+1)}
    return [Cr(o,*x[:6],islive(s,o,x[2]),bool(x[6] and x[0].kind=='c' and nms&set((x[6].nf0,x[6].nf1)[x[2]-idx(rule(s,x[1]),x[6].l)] or ())),F) for o,x in zip(os_,out)]
def Scan(src,s,pars):
    if src[0]=='r': return ScanF(shared(src[1]),s,pars)
    return [c for a in SOLO for c in ScanF(solo(src[1],a),s,pars,on('S.chg') or a==0,True,a==HAC)]
def finish(s,P,l,fee,ss,seats,sigs=()):
    """form at (l, fee), its statement and witnesses; ss slot->s; seats g->(Y,uw,k)"""
    r=rule(s,s.t); e=idx(r,l); p=pbit(r,l); ls=leafset(s.rs[l]); ins=[]
    for J,o in enumerate(P.os):
        if o:
            b=[b for b in range(FMAX+1) if wd(o_cm(o),b,1) in ls]
            ins.append(In(True,o.bl,o.nk,o.rcm,o.v,o.al,o.j,b[0] if b else 0,0))
        else: ins.append(In(False,0,0,0,0,0,0,e,ss[J]))
    ins.append(In(False,0,0,0,0,0,0,e,0))
    nm=lambda d: tuple(name(o_y(o,e+d) if o else d_y(ss[J],e+d)) for J,o in enumerate(P.os))
    W0=P.wits[0]
    f=P.f._replace(cm=(mkcm(W0.ow[0],mkal(P.f.a,0),0,W0.w-fee),)+P.f.cm[1:],l=l,fee=fee,nf0=nm(0),nf1=nm(1) if p else None,sigs=tuple(sigs))
    wits=[W_._replace(ins=tuple(ins[2*g:2*g+2]),vo=(W_.w-fee,W_.vo[1]) if g==0 else W_.vo,seat=W_.seat._replace(Y=seats[g][0],uw=seats[g][1],k=seats[g][2])) for g,W_ in enumerate(P.wits)]
    return f,stm(s,f,r),wits
def provef(x,wits,ck,free=None):
    st=[];bd={}
    for u in range(-(-len(wits)//SH)):
        gs=[g for g in range(len(wits)) if g//SH==u]
        ws={g:wits[g]._replace(ke=G(ck,'ke',g),nu=G(ck,'nu',g)) if x.zid!=0 else wits[g] for g in gs}
        r=prove(x,u,ws,{g:G(ck,'tp',g) for g in gs},free)
        if r is None: return None
        st.append((('s',u),r[0])); bd.update(r[1])
    return st,bd
