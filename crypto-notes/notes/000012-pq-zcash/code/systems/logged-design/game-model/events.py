# win conditions, checked on the chain state
from objects import *
def dec(cm):
    try:
        ow,al,j,_,v=cm.a; rcm,pk=ow.a; ak,nk=pk.a; bl,kd=ak.a
        o=Op(kd,bl,nk.a[0],rcm,v,al,j)
        return o if cm.tag=='cm' and o_cm(o) is cm and rng_(v,VB) else None
    except Exception: return None
def shown(nm):
    if isT(nm,'nm') and isT(nm.a[0],'nf'):
        y=nm.a[0]; o=dec(y.a[2].a[0]) if isT(y.a[2],'wd') else None
        if o and rng_(y.a[3],FMAX+1) and o_y(o,y.a[3]) is y: return w.canon.get(o_cm(o),o)
def slots(xs):
    for x in xs:
        for J in range(x.f.n): yield x,J,{o for o in (shown(x.f.nf0[J]),shown(x.f.nf1[J]) if x.p else None) if o}
def fileof(kd):
    if isT(kd,'po') and isT(kd.a[0],'pn') and isT(kd.a[1],'G') and kd.a[1].a[1:]==('hv',) and (kd.a[2]+1)&kd.a[2]==0:
        return File(kd.a[2].bit_length(),kd.a[0].a,kd.a[1].a[0])
def heldby(lf):
    try:
        z=lf.a[0].a[0].a[0]; sd,nm=z.a[0],z.a[3]
        if kleaf(sd,nm) is lf and w.inH(sd,nm): return sd,nm
    except Exception: pass
def places(F): return [(p,heldby(l)) for p,l in enumerate(F.lv) if l is not pad(p)]
def notheld(F): return sum(1 for _,u in places(F) if not u)
def liveops(s):
    o=set()
    for _,_,l in leaves(s.rs[-1]):
        if l.a[1]//BB==1:
            x=dec(l.a[0])
            if x and islive(s,x,l.a[1]%BB): o.add(x)
    return o
def events(s,joiner=False):
    win=set(); ch=chain(s); xs=[x for c in ch for x in c.info]; pos=[(c.t-1,k) for c in ch for k,_,_ in c.blk.forms]; sl=list(slots(xs)); lo=liveops(s)
    if sum(o.v for o in lo)>s.pool-sum(v for l in s.mints[max(s.t-MD,0):] for _,_,v in l): win.add('Sup')
    tot=lambda y: sum(c[1] for c in y.utxo.values())+y.pool; b=s.blk; cl=sum(v for _,_,v in b.mints)+sum(v for _,v in b.take or ()); fe=sum(x.f.fee for x in s.info)
    if tot(s)-tot(s.par)>min(SUB,cl-fe) or any(c[1]<0 for c in s.utxo.values()): win.add('SupT')
    if w.out: win.add('KeyOut')      # one tape on two statements
    for n in nodesof(b):      # what the extractor needs: sizes that leave a margin, and a first query that fixes the records below it
        for i,y in enumerate(n.slots):
            if y.lst and (y.pi<8 or isinstance(y.ch,Node) and npi(y.ch)>y.pi): win.add('Ext.size')
            if y.ch and w.nv.setdefault((q1(n),n.last,i),y.nv) is not y.nv: win.add('Ext.order')
    for x in s.info:      # an anchor that a pruning validator has dropped, or whose header holds a root of another depth
        if any(u+1>=x.f.l+rule(s,u).Lam for u in range(x.f.l,s.t-1)) or rule(s,x.f.l).depth!=rule(s,s.t-1).depth: win.add('Split')
    for x in () if joiner else s.info:      # a coin of an honest key moves with no approval for its account
        for a in (x.f.tp or ((),))[0]:
            u=s.par.utxo.get(a[:2],(0,))[0]; u=u.a[0].a if u and isT(u.a[0],'G') else 0
            if u and w.inH(u[0],('s',u[2])) and not any((e.sd,e.nm)==(u[0],('s',u[2])) and e.pl.m is x.m for e in w.log): win.add('ThfT')
    c=collections.Counter(o for _,_,os_ in sl for o in os_)
    if any(v>1 for v in c.values()): win.add('Dbl.name')
    if len({x.m for x in xs})<len(xs): win.add('Dbl.m')
    cms=[l.a[0] for _,_,l in leaves(s.rs[-1])]
    if len(set(cms))<len(cms): win.add('Dbl.cm')
    bym=collections.defaultdict(list)
    for e in w.log: bym[e.pl.m].append(e)
    sc={}
    def scan(k,fn):
        if k not in sc: sc[k]={(c.pos,c.o.v,c.text,c.rec) for c in fn()}
        return sc[k]
    pars=list(PARS); locm={o_cm(o) for o in lo}
    for x,ps in zip(xs,pos):
        f=x.f
        for e in bym[x.m]:
            g=e.pl.f; w.cnt['Dev']+=1
            if (f.br,f.n,f.R,f.vbal,f.exp,f.tp,f.a,f.cm[1:],f.parts)!=(g.br,g.n,g.R,g.vbal,g.exp,g.tp,g.a,g.cm[1:],g.parts): win.add('Dev.data'); continue
            if f.fee>e.q.cap: win.add('Dev.cap')
            if f.l>e.q.lmax: win.add('Dev.lmax')
            if 0<f.exp<ps[0]: win.add('Dev.exp')
            if sum(o.v for o in e.pl.os if o)>e.q.w+f.vbal+sum(o[2] for o in e.q.outs if o[0]=='s'): win.add('Dev.unseen')      # more leaves than the screen shows
            if f.cm[0] is not mkcm(e.pl.wits[0].ow[0],mkal(g.a,0),0,e.q.w-f.fee): win.add('Dev.chg')
            for J in range(f.n):
                o=e.pl.os[J]; sh={o_cm(y) for y in (shown(f.nf0[J]),shown(f.nf1[J]) if x.p else None) if y}
                if o and dec(o_cm(o)):
                    if f.nf0[J] is not name(o_y(o,x.e)) or (x.p and f.nf1[J] is not name(o_y(o,x.e+1))): win.add('Dev.c')
                    if o_cm(o) in locm: win.add('Dev.live')
                if sh-({o_cm(o)} if o else set()): win.add('Dev.c2')
            if joiner: continue
            src=('r',e.q.ros) if e.q.ros else ('s',e.sd); w.cnt['Lost']+=1
            if not any(a[:2]==(('f',)+ps+(0,),e.q.w-f.fee) for a in scan(src,lambda: Scan(src,s,pars))): win.add('Lost.chg')
            for J,o in enumerate(e.q.outs,1):
                for a in w.addr:
                    if o[0]=='s' and a[1]==o[1]:
                        w.cnt['Lost']+=1
                        if (('f',)+ps+(J,),o[2],o[3],None) not in scan(a[0],lambda: Scan(a[0],s,pars)): win.add('Lost.str')
    if not joiner:
        for t in range(max(s.t-MD,0)):
            for i,(ow,r,v) in enumerate(s.mints[t]):
                for a in w.addr:
                    if a[2] and a[1]==(ow,r):
                        w.cnt['Lost']+=1
                        if (('m',t+MD,i),v,None,None) not in scan(a[0],lambda: Scan(a[0],s,pars)): win.add('Lost.mint')
    px={id(x):p for x,p in zip(xs,pos)}
    for x,J,os_ in sl:
        for o in os_:
            F=fileof(o.kd)
            if not F: continue
            w.cnt['Thf']+=1; es=lambda u:[e for e in bym[x.m] if (e.sd,e.nm)==u]
            if sum(1 for _,u in places(F) if not u or any(J<len(e.pl.cs) and e.pl.cs[J] is o_c(o) for e in es(u)))<F.t: win.add('Thf')
            if notheld(F)<F.t and not joiner:
                w.cnt['c']+=1; E=[e for _,u in places(F) if u for e in es(u)]; cr=scan(F,lambda: ScanF(F,s,pars))
                if not E or any((('f',)+px[id(x)]+(0,),e.q.w-x.f.fee,None,e.pl.rec) not in cr for e in E): win.add('c')
    return win
def Frz(s,e,l,fee,sigs,rep,Xo,Xs,pos,lists):
    """Xo: X as one object, Xs: its seals; own form has key 'own'. returns premise, guard, ok or WIN"""
    P=e.pl; r=rule(s,s.t); os_=[o for o in P.os if o]; F=P.F; q=e.q; m=P.m
    try:
        need(w.inH(e.sd,e.nm),'Z.H'); need(os_,'Z.real'); need(notheld(F)<F.t,'Z.held'); need(l<=q.lmax,'Z.lmax'); need(fee<=q.cap,'Z.cap')
        if not rng_(l,len(s.rs)): return 'guard'
        need(all(any(wd(o_cm(o),b,1) in leafset(s.rs[l]) for b in range(BB)) for o in os_),'Z.leaf')
        mined={x.m for c in chain(s) for x in c.info}; cs={o_c(o) for o in os_}
        need(not any(w.inH(y.sd,y.nm) and y.pl.m in mined and cs&set(y.pl.cs) for y in w.log),'Z.mined')
        seats={};ap={}
        for g,p in enumerate(q.seats):
            if p is None or g not in rep:
                need(p is None,'Z.each'); z,k=new(),new(); seats[g]=(Fk(z) if g<q.R else 0,0,k)
                if g<q.R: ap[g]=aprove(r.name,m,g,z,k,new())
                continue
            u=heldby(F.lv[p]) if p<len(F.lv) else None; y=rep[g]
            if u:
                if not (isinstance(y,Ent) and y.reply): raise Bad('Z.kind')
                need((y.sd,y.nm)==u,'Z.key'); need(y.pl.m is m,'Z.m'); need(y.q.g==g,'Z.g'); seats[g]=(Fk(kz(*u)),UW,y.q.k if on('Z.k') else q.k); ap[g]=y.reply
            else:
                if isinstance(y,Ent): y=(Fk(kz(y.sd,y.nm)),UW,y.q.k)+y.reply
                need(p<len(F.lv) and leaf(y[0],y[1]) is F.lv[p],'Z.open'); need(CheckA(arec(r.name,m,g,y[3]),y[4]),'Z.chk'); need(y[4].pc is Lk(y[2],y[0]),'Z.pc'); seats[g]=y[:3]; ap[g]=y[3:]
        xn={a for _,f,_ in Xo.forms for a in f.nf0+(f.nf1 or ())}
        need(not any(name(o_y(o,f)) in xn for o in os_ for f in range(FMAX+1)),'Z.X')
        nt=[t for t in Xo.tops if isinstance(t,Node)]
        cx={(k,g):content(stm(s,f,r),st,g) for k,f,st in Xo.forms for g in range(C_(f.n))}
        new_=[i for L in lists for i in L]
        need(all(itemok(i[0],a,b) for i,a,b in zip([i for i in new_ if i[1]!='own'],*resolve(Xo,cx,nt,[i for i in new_ if i[1]!='own']))),'Z.mat')
    except Bad as x: w.why=str(x); return 'premise'
    def blk(f,st,se): fs=list(Xo.forms); fs.insert(pos,('own',f,st)); return Block(tuple(fs),(),None,tuple(nt),roots(nt),tuple(Xs)+tuple(se))
    def res(x,st,L): return [content(x,st,i[2]) if i[1]=='own' else (nt[i[1]] if i[0]=='top' else cx[i[1:]]) for i in L]
    f0,x0,_=finish(s,P,l,fee,collections.defaultdict(int),seats,sigs)
    st0=tuple((('s',u),0) for u in range(-(-C_(q.n)//SH)))+tuple((('a',g),0) for g in range(q.R))
    if on('Z.nonempty') and not all(lists): return 'guard'
    if on('Z.fit') and not all(fits(r,L,res(x0,st0,L)) for L in lists if L): return 'guard'
    if on('Z.full') and not all(i[0]=='full' for i in new_ if i[1]=='own'): return 'guard'
    sk=set(OPT.get('gskip',()))-OFF; OFF.update(sk)
    g=ok(s,blk(f0,st0,[Seal(tuple(L),0,slong(L) if on('Z.long') else slong(L)-2) for L in lists]),skipf='own',skips=range(len(Xs),len(Xs)+len(lists)),nopool=True)
    OFF.difference_update(sk)
    if not g: return 'guard'
    ss={}; used=set(); e0=x0.e
    for J,o in enumerate(P.os):
        i=0
        while not o:
            y=G('try',m,i); i+=1; nn=[name(d_y(y,e0+d)) for d in range(x0.p+1)]
            if (on('Z.s1') and y in used) or (on('Z.s2') and any(a in s.files.get(e0+d,()) for d,a in enumerate(nn))) or (on('Z.s3') and xn&set(nn)): continue
            ss[J]=y; used.add(y); break
    f,x,wits=finish(s,P,l,fee,ss,seats,sigs); pr=provef(x,wits,new())
    if pr is None: w.why='prove'; return 'WIN'
    own=release('own',f,pr[0],pr[1],ap); st=own.forms[0][2]; mat={**Xo.mat,**own.mat}; se=[]
    for L in lists:
        y=seal(r,L,res(x,st,L),[mat.get(nname(nt[i[1]])) if i[0]=='top' else mat.get(i) for i in L])
        if y is None: w.why='seal'; return 'WIN'
        se.append(y)
    w.last=ok(s,blk(f,st,se)); return 'ok' if w.last else 'WIN'
