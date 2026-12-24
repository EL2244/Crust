# light wallet, sender and reader rules; absence of old nullifiers is read directly from the chain view
# Each rule has a flag in DEF. A flag that defaults to 1 is a rule in force (0 deletes it); one that defaults to 0 switches on a variant; other values are dials or levels of a rule. SET='dict(flag=value)' overrides defaults.
from ledger import *
import copy,functools,os
class R: pass
DEF=dict(aboveW=1,adj=0,agreed=1,allnamed=1,ancagreed=1,audit=1,audlab=1,audnf=1,audseen=1,Bcap=1,belief=0,belowtop=1,Bhead=1,Bloan=1,both=1,byaddr=1,chain=1,chk=1,classrow=1,
  close=1,cut=1,date=0,dbl=1,deadm=1,deadO=1,dropfut=1,E=1,each=1,eraseinv=1,file=1,filednf=1,finalin=1,finalparent=1,
  finfirst=1,fitzero=1,fromstart=1,gate=1,gdouble=1,gone=0,height=1,hide=0,hist=1,hitraise=1,hitstay=1,home=1,inherit=1,insmatch=1,keepany=1,keepe=1,keepm=1,largein=0,last=1,lbits=1,
  leadstop=1,leaveasked=1,linger=1,listunshown=1,loanrule='',lock=1,lockall=1,look=1,lowest=1,lowshare=1,M=1,m0=1,Maddr=0,mem=1,merge=1,Mfile=1,nearnum=1,newc=0,
  newcur=1,nf=1,nfjoin=1,noless=1,Oerase=1,Olen=1,Olent=1,Oloan=1,onreach=1,opencheck=1,ownout=1,ownplace=0,ownpk=1,ownzero=1,P0=1,Pa=1,pageh=1,path=1,pfin=1,pfinal=1,Pg=1,
  placetest=1,Plow=1,Pm=1,postaud=0,Preach=1,prevcut=1,proot=1,psi=1,reachcr=1,recpost=1,redo=1,retest=1,rival=1,safe=1,short=1,shut=1,shutend=1,shutlent=1,
  skip=1,spans=1,stalehit=1,step=1,stopfiles=1,stoplock=1,sweep=1,text=1,tie=1,token=1,trigD=1,twice=1,two=1,twoW=0,unused=1,W=1,Wabs=1,Wadd=1,Wanc=1,Waud=1,
  wbind=1,Weach=1,Wfin=1,Wfinal=1,Wfor=1,Wheld=1,Wlist=1,Wmark=1,Wmax=1,Wmedian=1,Wneed=1,Wnolend=1,Wphi=1,Wsync=1,Wsyncset=1,Wthis=1,Wview=1,xround=1,zeroseen=1,b=2,
  G=16,g=2,labs=512,names=128,opens=2,rows=4,rr=8,TR=8,V=4,word=0)
DEF.update(eval(os.environ.get('SET','{}')))
def setR(**k):
    for a,v in {**DEF,**k}.items(): setattr(R,a,v)
setR()
FMT=12   # format byte
par=H('par',FMT)
def F(k,t,*x,n=32): return H('F',k,par,t,*x,n=n) if n>64 else H('F',k,par,t,*x,n=64)[:n]   # t: role; here coins (roles 3, 21) are drawn at random, the toy KEM key takes the first of its two seeds (4, 5) and addresses pass without the registry (8, 9)
le=lambda v,n:v.to_bytes(n,'little'); n8=lambda b:int.from_bytes(b,'little'); lo=lambda x:x[:8]
CLOCK=[0]; TRUE=[None]
class Keys:
    def __init__(s,seed):
        s.seed=seed; s.vr=H('vr',seed); s.avk=H('avk',seed); s.ik,s.ovk,s.chg=[F(s.vr,i) for i in range(3)]; s.c={}
    def akn(s,j): return H('ak',s.avk,H('beta',s.vr,j)),H('nkd',s.vr,j)
    def d(s,a): return F(s.ik,4,a)
    def lab(s,a,i): u=F(s.ik,6,a,i,n=9); return u+xor(le(4*a+i,7),F(s.ik,7,u,n=7))
    def addr(s,a):
        if a not in s.c:
            ek=keygen(s.d(a)); pk=pkof(*s.akn(a)); ls=tuple(s.lab(a,i) for i in range(4))
            s.c[a]=(ls,pk,ek,H('fp',par,bytes([FMT])+pk+b''.join(ls)+ek))
        return s.c[a]
    def inv(s,l):
        x=n8(xor(l[9:16],F(s.ik,7,l[:9],n=7))); return (x>>2,x&3) if s.lab(x>>2,x&3)==l else None
    def __deepcopy__(s,m): return s
def T(K,m): return F(K,11,m,n=6)
def chan(ovk,ad,i): ct,K0=encaps(ad[2],F(ovk,10,ad[3],i&3,i>>2)); return ct,H('K',par,K0,ad[3],i&3,H('ct',ct))   # i = label + 4 r
def ent(k,y,tg,fld): return tg+F(k,12,lo(y),tg,n=3)+xor(le(fld,7),F(k,13,y if R.psi else Z,tg,n=7))
def rcmof(k,psi,tg,fld,m0,tx): return F(k,14,psi if R.psi else Z,tg,fld,m0*R.m0,H('text',tx if R.text else b''))
OL=1620
def opening(ovk,ad,i,ct,D): u=ad[0][i&3][:9]; return ad[0][i&3]+F(ad[3],12,lo(D),u,n=3)+xor(ad[3]+bytes([i>>2]),F(ovk,20,D,u,n=33))+ct
def mk(ents,ops,tail): return bytes([FMT,len(ops)])+b''.join(ents)+b''.join(ops)+tail
@functools.lru_cache(maxsize=20000)
def _parse(m,n,c):
    if len(m)<2 or m[0]!=FMT: return None
    o=2+16*n; e=o+OL*m[1]
    if len(m)<e: return None
    tl=(len(m)-e)//c
    return [m[2+16*i:18+16*i] for i in range(n)],[m[e+tl*j:e+tl*(j+1)] for j in range(c)],[m[o+OL*i:o+OL*(i+1)] for i in range(m[1])]
def parse(f): return _parse(f.memo,len(f.pairs)+bool(f.mint),len(f.D))
def feekey(k,tgs): return k.akn(F(k.chg,18,*tgs)),F(k.chg,19,*tgs)
def open_own(k,f):
    q=parse(f)
    if not q: return None,[]
    fee=None; outs=[]
    for i,e in enumerate(q[0]):
        if F(k.chg,12,lo(f.A),e[:6],n=3)==e[6:9] and not fee:
            w=n8(xor(e[9:],F(k.chg,13,f.A if R.psi else Z,e[:6],n=7)))
            if w>=f.fee:
                akn,rc=feekey(k,[w*R.wbind]+[e[:6] for e in q[0]]+[f.mint or Z]+f.D[:-1]); n=Note(*akn,rc,f.A,w-f.fee)
                if n.cm==f.cmchg: fee=n
        if i<len(f.pairs):
            a=k.akn(F(k.chg,15,f.pairs[i][1])); o=open_ent(k.chg,a,f,i)
            if o: n=Note(*a,*o[:3]); n.j=o[3]; outs.append(n)
    return fee,(outs if fee else [])
def open_ent(K,pk,f,i):
    q=parse(f)
    if not q or i>=len(f.pairs): return None
    e=q[0][i]; c,psi=f.pairs[i]
    if F(K,12,lo(psi),e[:6],n=3)!=e[6:9]: return None
    if isinstance(pk,tuple): pk=pkof(*pk)
    fld=n8(xor(e[9:],F(K,13,psi if R.psi else Z,e[:6],n=7))); v=fld&((1<<54)-1); x=fld>>54
    tl=q[1][i//4]; tx=xor(tl,F(K,16,psi,n=max(len(tl),1))) if x==1 else b''
    rc=rcmof(K,psi,e[:6],fld,int(e[:6]==T(K,0)),tx)
    return (rc,psi,v,tx,c) if cmof(kof(rc,pk),psi,v)==c else None
def open_op(k,f,j):
    o=parse(f)[2][j]; ai=k.inv(o[:16])
    if not ai: return None
    ad=k.addr(ai[0]); ct=o[52:]
    if o[16:19]!=F(ad[3],12,lo(f.A),o[:9],n=3): return None
    K0=decaps(k.d(ai[0]),ct)
    if K0==H('J',k.d(ai[0]),ct): return None
    K=H('K',par,K0,ad[3],ai[1],H('ct',ct))
    if R.fitzero and not any(e[:6]==T(K,0) and open_ent(K,ad[1],f,i) for i,e in enumerate(parse(f)[0])): return None
    return ai[0],ai[1],K
def resync(k,tip):
    notes={};ch=set(); fs=[f for b in tip.path for f in b.forms if parse(f)]
    for f in fs:
        fee,outs=open_own(k,f)
        for n in [fee]*bool(fee)+outs: notes[n.cm]=n
        for n in outs:
            if R.recpost and n.j and len(n.j)>=510:
                for u in range(n8(n.j[24:26])): z=n.j[30+42*u:72+42*u]; ch.add((n8(z[:7])>>2,n8(z[:7])&3,z[7:39]))
        for j in range(len(parse(f)[2])):
            o=open_op(k,f,j)
            if o: ch.add(o)
    for f in fs:
        for i in range(len(f.pairs)):
            for a,_,K in ch:
                o=open_ent(K,k.addr(a)[1],f,i)
                if o: notes[o[4]]=Note(*k.akn(a),*o[:3])
    return notes,ch
def stubs(f,y):
    q=parse(f); out=[(('w',p[y-f.e][:7]),None,None,i) for i,p in enumerate(f.pairs)]
    if f.mint: out.append((('w',f.mint[:7]),None,None,0))
    if q:
        out+=[(('e',e[:6]),e[6:9],lo(f.pairs[i][1]) if i<len(f.pairs) else lo(f.A),i) for i,e in enumerate(q[0])]
        out+=[(('o',o[:16]),o[16:19],lo(f.A),j) for j,o in enumerate(q[2])]
    return out
def off(x,y):
    nz=lambda b:max([0]+[c.l for c in b.path[-40:] if c.forms]); l=min(nz(x),nz(y)); return x.path[l].id!=y.path[l].id
def lg(n,p):
    j=0
    while n>p<<j: j+=1
    return j
class Fake:
    def __init__(s,f,**k): s.__dict__.update(f.__dict__); s.__dict__.update(k)
    def __deepcopy__(s,m): return s
class Server:
    def __init__(s): s.log=[]; s.clear()
    def clear(s): s.omit=set(); s.plant=[]; s.spoil=set(); s.swap={}
    def index(s,b,last=False):
        y=(b.l-1)//P.E; hon=not(s.omit or s.swap or (last and s.plant))
        if hon and 'i' in b.cache: return b.cache['i']
        ix={}
        for f in b.forms+([f for f in s.plant if y-f.e in (0,1)] if last else []):
            if f.txid in s.omit: continue
            f=s.swap.get(f.txid,f)
            for n,c,l,i in stubs(f,y): ix.setdefault(n,[]).append((c,l,f,i))
        if hon: b.cache['i']=ix
        return ix
class Wallet:
    def __init__(s,k,gen,mints,rng,name=''):
        s.k=k; s.tip=gen; s.cur=gen; s.aud=gen; s.na=0; s.mints=mints; s.name=name
        s.notes={}; s.ch={}; s.lseen={}; s.own={}; s.gone={}; s.q=[]; s.tried=set(); s.mk={}; s.place={}
        s.plans=[]; s.wipe=None; s.pi={}; s.backlog=0; s.looked={}; s.stall=0; s.want=False; s.h={}; s.failed=set(); s.closed=0; s.told=0; s.nxt={}; s.crow=set(); s.foreign=False; s.credit={}; s.tr1=set(); s.bad1=set(); s.refs={}; s.num={}; s.Ds=set(); s.pend=[]; s.inaud=0; s.rel_=0; s.byaud=set(); s.meas=[]; s.lb={}; s.pb=None; s.hc={}; s.sz=[]; s.pad=4; s.pv=[0,0]; s.all=0; s.rnd=[0]*9; s.plant=None
    def issue(s): s.na+=1; return s.k.addr(s.na-1)
    # points where a wallet with history asks answers differently; here the chain view a is read directly
    def rowsok(s,n,b0,e,a): return not any(n.nf(y) in a.T.get(y,()) for y in range(b0,e))
    def absent(s,n,b,top,a): return s.rowsok(n,(b.l-1)//P.E,top,a)
    def usable(s,n,b): return True
    def settled(s,p): return True
    def stale(s,hi): return hi-R.TR
    def flag(s,n,b): return 0
    def flagged(s,cms,b,c): pass
    def readspent(s,n,K): return R.hist or not K
    def live(s): return [x for c,x in s.notes.items() if c not in s.gone and x[0].v>0]
    def shown_bal(s):
        qn={z[2] for z in s.q}; y1=(s.tip.l-1)//P.E
        return [n for n,b,K in s.live() if not R.nf or (s.h.get(('w',n.nf(y1)[:7]),0)>=s.tip.l and not any(('w',n.nf(y)[:7]) in qn or s.h.get(('w',n.nf(y)[:7]),1<<30)<min(s.tip.l,(y+1)*P.E) for y in range(max(y1-3,0),y1+1)))]
    def top(s,c,upto=1<<30):
        t=c['top']
        for m in sorted(m for m,b in c['seen'].items() if b.l<=upto):
            if m>t and (m<=t+R.g or not R.step): t=m
        return t
    def names(s,aud=False,ask=False):
        "needs: (priority, name, chk key, meta, first height, last height)"
        N=[]; hi=s.tip.l; big=1<<30
        if not aud or R.audnf:
            ns=[(n,b) for n,b,_ in s.live() if n.v>10 or aud or s.all] if R.nf else [(n,s.notes[n.cm][1]) for p in s.plans if p['plan'].txid not in s.own for n in p['plan'].ins if n.cm in s.notes]
            for n,b in ns:
                for y in range(max(b.l-1,(s.aud.l if aud else min(s.cur.l,s.closed*P.E)))//P.E,(hi-1)//P.E+1): N.append((0,('w',n.nf(y)[:7]),None,('s',),max(b.l,y*P.E,s.base),(y+1)*P.E))
            if R.filednf: N+=[(0,('w',n.nf(y)[:7]),None,('s',),max(s.cur.l,y*P.E),(y+1)*P.E) for n in {n for p in s.plans if p['plan'].txid not in s.own for n in p['plan'].ins if (n.cm not in s.notes or n.v<=10) and n.cm not in s.gone and p['plan'].emax+1>=s.closed} for y in range(s.cur.l//P.E,(hi-1)//P.E+1)]
            N+=[(0,('w',c[:7]),None,('s',),s.base,big) for c in s.mints if c not in s.gone]
        if not aud: N+=[(1+a,('o',s.k.addr(a)[0][i]),s.k.addr(a)[3],('o',),s.cur.l,big) for a in range(s.na+R.G) for i in range(R.V) if (a,i) not in s.lseen]
        hm={}
        for z in s.q:
            if z[6][0]=='t' and R.hitraise: hm.setdefault(z[6][1],[]).append(z[6][2])
        for K,c in s.ch.items():
            top=s.top(c); st=c['seen'][top].l if top in c['seen'] else s.base+1 if c.get('post') else max(c['b'].l,s.base+1)
            if R.newcur: st=s.al.get(c['a'],s.cur.l)+1
            tq=top
            for m_ in sorted(hm.get(K,())):
                if tq<m_<=tq+R.g: tq=m_
            if aud and R.audseen: ms=range(0,top+R.g+1)
            else:
                ms=[m for m in range(max(top-7,0),tq+(s.gm*R.g if ask else R.g)+1) if m not in c['seen'] and m not in c['s0']]
                if R.linger: ms+=[m for m in range(c['low'],max(top-7,0)) if m not in c['seen'] and m not in c['s0']]
            N+=[(1+c['a'],('e',T(K,m)),K,('t',K,m),st-1,big) for m in ms]
        return N
    base=0
    def stands(s,view):
        "the greatest height up to which the held digests are the server's; without the rule chain, memos are compared only over the next table"
        l=min(s.tip.l,view.l); o,v=s.tip.path,view.path
        if R.chain:
            while v[l].cum!=o[l].cum: l-=1
            return l
        while v[l].id!=o[l].id: l-=1
        return min([l]+[j-1 for j in range(max(view.l-R.TR,0)+1,l+1) if v[j].dig!=o[j].dig])
    def roll(s,view):
        l=s.stands(view); on=lambda b:b.l<=l
        if R.dropfut:   # needs for nullifiers of epochs that the view has not reached are forgotten
            for n in {x[0] for x in s.notes.values()}|{n for p in s.plans for n in p['plan'].ins}:
                for y in range(l//P.E+1,(s.tip.l-1)//P.E+1): s.h.pop(('w',n.nf(y)[:7]),0)
        if s.tip.l-l>P.fin: s.want=True
        if s.cur.l>l: s.cur=view.path[l]
        if s.aud.l>l: s.aud=view.path[l]
        if R.cut:
            s.ch={K:c for K,c in s.ch.items() if on(c['b'])}; s.lseen={a:b for a,b in s.lseen.items() if on(b)}
            for c in s.ch.values(): c['seen']={m:x for m,x in c['seen'].items() if on(x)}; c['low']=min(c['low'],max(s.top(c)-7,0))
        s.notes={c:x for c,x in s.notes.items() if on(x[1]) and not(x[2] and x[2] not in s.ch)}
        s.own={t:x for t,x in s.own.items() if on(x[1])}; s.gone={c:x for c,x in s.gone.items() if on(x[0])}
        for z in s.q:
            if z[6][0]=='c': s.h[z[2]]=min(s.h.get(z[2],0),z[3].l-1)
        s.q=[z for z in s.q if on(z[3]) and z[6][0]!='c']; s.tried=set(); s.crow=set(); s.h={n:min(v,l) for n,v in s.h.items()}; s.base=min(s.base,l); s.hc={c:min(v,xl(l)) for c,v in s.hc.items()}; s.pv=[min(v,l) for v in s.pv] if R.prevcut else s.pv; s.al={a:min(v,l) for a,v in s.al.items()}; s.closed=min(s.closed,xl(l))
    def leaf(s,c,b): return (not R.path) or b.leaf.get(c)==b.l-1
    def row(s,f,b,i,meta):
        if R.tie and not any(g is f for g in b.forms) and not getattr(f,'forged',0): return False
        if getattr(f,'forged',0): s.forged=min(s.forged or b.l,b.l)
        if meta[0]=='o':
            o=open_op(s.k,f,i)
            if not o or not s.leaf(f.cmchg,b): return False
            a,li,K=o; s.lseen.setdefault((a,li),b); s.na=max(s.na,a+1) if a<s.na+64 else s.na
            if K not in s.ch: s.ch[K]=dict(a=a,i=li,b=b,seen={},low=0,top=0,s0=set())
            for j in range(len(f.pairs)):
                if parse(f)[0][j][:6]==T(K,0): s.row(f,b,j,('t',K,0))
            return True
        if meta[0]=='t':
            K=meta[1]
            if K not in s.ch: return False
            if R.reachcr and meta[2] is not None and meta[2]>s.top(s.ch[K])+R.g:
                if open_ent(K,s.k.addr(s.ch[K]['a'])[1],f,i): s.ch[K]['seen'].setdefault(meta[2],b); s.pend.append((f,b,i,meta))
                return False
            if R.belowtop and not s.inaud and meta[2] is not None:
                c_=s.ch[K]
                if c_['top']>=meta[2]+8 or any(m_>=meta[2]+8 and b_.l<b.l for m_,b_ in c_['seen'].items()): c_['seen'].setdefault(meta[2],b); return False
                s.num[f.pairs[i][0]]=(K,meta[2],b)
            if R.lowest and not s.inaud and meta[2] in s.ch[K]['seen'] and not s.rel_: return False
            for a in ([s.ch[K]['a']] if R.ownpk else range(s.na)):
                o=open_ent(K,s.k.addr(a)[1],f,i)
                if o and (o[2]>0 or R.zeroseen) and s.leaf(o[4],b):
                    if meta[2] is not None: s.ch[K]['seen'].setdefault(meta[2],b)
                    s.notes.setdefault(o[4],(Note(*s.k.akn(a),*o[:3]),b,K)); s.place[o[4]]=(f,i); s.credit.setdefault(o[4],(s.tip.l,o[3])); return True
            return False
        w={p[0] for p in f.pairs}; sp=[n for n in {x[0] for x in s.notes.values()}|{n for p in s.plans for n in p['plan'].ins if R.filednf and not p.get('old')} if n.nf(f.e) in w and s.leaf(n.nf(f.e),b)]
        fee,outs=open_own(s.k,f); ok=fee and s.leaf(fee.cm,b)
        if meta[0]=='s':
            if not sp and f.mint not in s.mints: return False
            if not ok: return False
            mine=[p for p in s.plans+s.dropped if p['plan'].txid==f.txid and not p.get('old')]
            if R.adj and R.path:   # places only: the n leaves before the fee note
                lv=[w_ for g in b.forms for w_ in [p[0] for p in g.pairs]+[g.cmchg]]; j_=lv.index(f.cmchg)
                if lv[max(j_-len(f.pairs),0):j_]!=[p[0] for p in f.pairs]: return False
            # the second server is not simulated here: a row counts as agreed unless a single liar made it up or its block is off the true chain
            if R.agreed and not mine and ((isinstance(f,Fake) and not getattr(f,'both',0)) or (TRUE[0] and not TRUE[0].has(b))): s.retry=1; return False
            if R.insmatch and mine and any(n.mk not in [x_.mk for x_ in mine[0]['plan'].ins] for n in sp): return False
            if not mine and (R.trigD or any(n not in [x_ for p in s.plans for x_ in p['plan'].ins] for n in sp)) and f.A not in s.Ds and not (R.aboveW and s.wipe and b.l<=s.wipe[0]+P.fin*R.Wphi) and f.txid not in s.own :
                if not s.foreign: s.pre=set(s.notes); s.prelive={x[0].cm for x in s.live()}
                s.foreign=True; s.trig+=1
                for p in s.plans:
                    if R.stopfiles and R.Wfor: p['stop']=True; p['shut']=R.shut
            for n in sp: s.gone.setdefault(n.cm,(b,f.txid))
            if f.mint in s.mints: s.gone.setdefault(f.mint,(b,f.txid))
            s.own.setdefault(f.txid,(f,b)); s.Ds.add(f.A)
        for n in [fee]*bool(ok)+outs:
            if R.ownplace and meta[0]=='c' and (n is fee)!=(i==255): continue
            if s.leaf(n.cm,b): s.notes.setdefault(n.cm,(n,b,None)); s.mk[n.cm]=f.txid; s.place[n.cm]=(f,254 if R.ownplace and n is not fee else 255)
        return True
    dropped=[]; forged=0
    def session(s,srv,lo_,hi,free=False,aud=False,again=False,q=None,tried=None,asked=None):
        ix=[(b,srv.index(b,b is s.tip)) for b in s.tip.path[lo_+1:hi+1]]; prog=False
        if q is None: q,tried=s.q,s.tried
        for ph in 'on':
            N=[z for z in s.names(aud,True) if (not s.oo or z[1][0]=='w') and (z[1][0]=='o')==(ph=='o') and z[5]>lo_ and (min(z[4],s.h.get(z[1],z[4]))<hi or ((again or free) and z[1][0]!='w'))]
            if not R.hitstay: nn={z[1] for z in s.names(aud)}; q[:]=[z for z in q if z[2] in nn]
            if asked is not None: N=[z for z in N if z[1] not in asked]
            else:
                if not again: N=[z for z in N if s.h.get(z[1],z[4])<min(hi,z[5]) and (s.only is None or z[0] in s.only)]
                s.sz.append(lg(len(N),R.labs if ph=='o' else 64 if s.oo else R.names))
            for pr,n,k,m,h0,h1 in N:
                if asked is not None: asked.add(n); prog=True
                if h0 is not None and not aud:
                    h=s.h.setdefault(n,h0)
                    if h>=lo_ or not R.height: s.h[n]=max(h,hi)
                st=[(b,)+z for b,x in ix for z in x.get(n,())]
                pr2=10**6 if (n in s.failed and R.last) else pr
                if len(st)>1 and st[0][1]:
                    if not R.classrow: st=st[:1]
                    else:
                        key=(n,)+tuple(z[0].id+z[3].txid for z in st)
                        if key not in s.crow and not free:
                            if any((b.id,f.txid,n,i) not in tried for b,c,l,f,i in st) and all(z[7]!=key for z in q): q[:]=[z for z in q if not(z[2]==n and z[6][0]=='c')]+[(pr2,0,n,next(z_[0] for z_ in st if not R.pageh or (z_[0].id,z_[3].txid,n,z_[4]) not in tried),None,st,('c',k,m,pr),key)]
                            continue
                        st=[z for z in st if not R.chk or F(k,12,z[2],n[1][:9],n=3)==z[1]]
                for b,c,l,f,i in st:
                    key=(b.id,f.txid,n,i)
                    if key not in tried and all(z[7]!=key for z in q): q.append((pr2,len([1 for z in q if z[0]==pr2]),n,b,f,i,m,key))
            if not aud: s.cursor()
            q.sort(key=lambda z:(z[0]>0,z[6][2] if z[6][0]=='t' else 0,z[3].l)); bud=b0=10**6 if R.dbl else (R.opens if ph=='o' else R.rows); keep=[]
            for z in list(q):
                if z[6]==('s',) and z[4].txid in s.own and s.own[z[4].txid][0] is z[4]: tried.add(z[7]); s.row(z[4],z[3],z[5],z[6]); continue
                if (z[6][0]=='o')!=(ph=='o') or not lo_<z[3].l<=hi or (bud<=0 and not free) or z[7] in s.tr1 or (s.oo and z[2][0]!='w') or (s.only is not None and s.adr(z)+1 not in s.only): keep.append(z); continue
                bud-=1
                if z[6][0]=='c':
                    s.crow.add(z[7]); prog=True
                    for b,c,l,f,i in z[5]:
                        key=(b.id,f.txid,z[2],i)
                        if key in tried: continue
                        if R.chk and F(z[6][1],12,l,z[2][1][:9],n=3)!=c: tried.add(key)
                        elif all(y[7]!=key for y in q): keep.append((z[6][3],0,z[2],b,f,i,z[6][2],key))
                    continue
                if z[4].txid in srv.spoil: keep.append(z); s.tr1.add(z[7]); continue
                if R.tie and isinstance(z[4],Fake) and not getattr(z[4],'forged',0): s.failed.add(z[2]); s.bad1.add(z[2]); s.h[z[2]]=min(s.h.get(z[2],0),z[3].l-1); asked is None or tried.add(z[7]+(1,)); continue
                prog=True; tried.add(z[7])
                s.retry=0
                if not s.row(z[4],z[3],z[5],z[6]): s.failed.add(z[2]); s.waste+=1
                if s.retry and asked is None: tried.discard(z[7])
            if R.onreach:
                s.rel_=1
                for z in s.pend:
                    if z[3][1] in s.ch and s.tip.has(z[1]) and z[3][2]<=s.top(s.ch[z[3][1]]): s.row(*z)
                s.pend=[z for z in s.pend if z[3][1] in s.ch and s.tip.has(z[1]) and z[3][2]>s.top(s.ch[z[3][1]])]; s.rel_=0
            if R.retest and not s.inaud:   # tested again whenever a number is seen, before credits show
                for c_,(K_,m0,b0_) in list(s.num.items()):
                    if K_ in s.ch and c_ in s.notes and c_ not in s.gone and s.notes[c_][1] is b0_ and any(m_>=m0+8 and b_.l<b0_.l for m_,b_ in s.ch[K_]['seen'].items()): del s.notes[c_]; s.credit.pop(c_,0); del s.num[c_]
            q[:]=keep; s.sz.append(lg(b0-bud,R.opens if ph=='o' else 2 if s.oo else s.pad))
        return prog
    oo=0; ownses=0; trig=0; gm=1; only=None; waste=0   # ownses, oo: a short session that asks own names only
    def start(s,lo_):
        "heights of new needs; a label waits for a full session, and starts at the start of its table"
        for z in s.names():
            if z[1][0]!='o': s.h.setdefault(z[1],z[4])
            elif lo_ is not None and not s.oo: s.h.setdefault(z[1],max(z[4],lo_))
    def sess(s,srv,lo_,hi,base,bound):
        out=[]; s.tr1=set(); only=None; belowW=s.wipe and s.pv[1]<s.wipe[0]+P.fin*R.Wphi; s.all=belowW
        if belowW: bound=hi; base=max(base,1+R.twoW)
        s.oo=s.ownses and not belowW
        while len(out)<40:
            s.start(lo_)
            s.only=only; s.sz=[]; s.gm=2**min(max(len(out)-base+1,0),6) if R.gdouble else 1; s.session(srv,lo_,hi,again=not out); s.gm=1; out.append(tuple(s.sz))
            s.start(lo_)
            s.cursor()
            hit=[z for z in s.q if lo_<z[3].l<=bound and z[7] not in s.tr1]
            need=[z for z in s.names() if (z[1][0]!='w' or (R.nfjoin and (base>1 or belowW) and bound==hi and z[5]>lo_)) and lo_<=s.h.get(z[1],z[4])<min(bound,z[5]) and z[1] not in s.bad1]
            if s.oo: hit=[z for z in hit if z[2][0]=='w']; need=[z for z in need if z[1][0]=='w']
            if R.byaddr and len(out)>=base: only={z[0] for z in need}|{s.adr(z)+1 for z in hit}
            if len(out)>=base and not (R.xround and (hit or need)): break
        s.rnd[6]+=bool(s.oo); s.rnd[7]+=bool(s.oo) and any(x[2] for x in out); s.rnd[8]+=bool(s.oo) and any(x[3] for x in out); s.oo=0; s.all=0; s.only=None; nn={z[1] for z in s.names()}; s.h={n:v for n,v in s.h.items() if n[0]!='e' or n in nn}
        s.start(None)
        s.rnd[5]+=len(out)>=40; s.rnd[0]+=1; s.rnd[1]+=len(out)>base; s.rnd[2]+=any(any(x) for x in out); s.rnd[3]+=base>1; s.rnd[4]+=base>1 and (len(out)>base or any(any(x) for x in out)); s.tr1=set(); s.bad1=set(); return tuple(out)
    def rest(s,srv,lo_,aud=False):
        s.all=1; s.inaud=aud; n0_=set(s.notes); asked=set(); q,tr=([],set()) if aud else (s.q,s.tried)
        for _ in range(999):
            if not s.session(srv,lo_,s.tip.l,True,aud,False,q,tr,asked): break
        s.all=0; s.inaud=0
        if aud: s.byaud|=set(s.notes)-n0_
    def cursor(s):
        c=min([s.tip.l]+[z[3].l-1 for z in s.q]+[s.h.get(z[1],z[4]) for z in s.names() if s.h.get(z[1],z[4])<z[5]])
        al={}
        for a_,h_ in [(z[0]-1,s.h.get(z[1],z[4])) for z in s.names() if z[0]>0 and z[1] in s.h]+[(s.adr(z),z[3].l-1) for z in s.q]: al[a_]=min(al.get(a_,s.tip.l),h_)
        s.al=al; s.cur=s.tip.path[c]; s.backlog=c<s.tip.l
    al={}
    def adr(s,z):
        m=z[6][2] if z[6][0]=='c' else z[6]
        return s.ch[m[1]]['a'] if m[0]=='t' and m[1] in s.ch else (s.k.inv(z[2][1]) or [-1])[0] if z[2][0]=='o' else -1
    def sync(s,srv,view,free=False):
        if s.tok: s.restore(srv,view); return True
        if not R.belief and (view.l<s.tip.l or (view.l==s.tip.l and view.id!=s.tip.id)): return False
        if R.Bhead and s.forged and not srv.swap: c=s.tip.path[min(s.forged-1,s.tip.l)]; w=s.want; s.roll(c); s.want=w; s.tip=c; s.forged=0   # head words differ: cut back
        if s.stands(view)<s.tip.l:
            l=s.stands(view); s.roll(view)
            if s.pb and s.pb.l>l:
                s.pb=None
                if R.redo: s.want=True; s.aud=view.path[0]   # the post is gone: read again from the post before (here: from the start of the chain)
        s.tip=view; hi=view.l; log=[]
        if free: s.rest(srv,s.cur.l); s.closed=xl(hi); s.pv=[hi,hi]; s.cursor(); srv.log.append((s.name,'free',s.cur.l,hi,0)); return True
        h0=dict(s.h); s.tried=set(s.tried)
        if hi-R.TR<=s.pv[0]: s.pad=R.rows; log.append(('t',hi,s.sess(srv,max(hi-R.TR,0),hi,1,min(s.pv[1],hi))))
        elif R.spans and 2*R.TR<P.E and hi-2*R.TR<=s.pv[0]: s.pad=R.rows; log.append(('t2',hi,s.sess(srv,max(hi-2*R.TR,0),hi,1,min(s.pv[1],hi))))
        elif R.spans and hi-P.E<=s.pv[0]: s.pad=2*R.rows; log.append(('T',hi,s.sess(srv,max(hi-P.E,0),hi,1,min(s.pv[1],hi))))
        else:
            s.pad=2*R.rows
            for y in range(s.pv[0]//P.E,(hi-1)//P.E+1): e_=min(hi,(y+1)*P.E); log.append(('e',y,s.sess(srv,y*P.E,e_,1+R.twice,e_ if e_==(y+1)*P.E else min(s.pv[1],hi))))
        if not s.ownses: s.pv=[s.pv[1],hi]
        for K,c in ({} if s.ownses else s.ch).items():
            t=s.top(c)
            for m in range(c['low'],t-7):
                nm=('e',T(K,m))
                if m not in c['seen'] and m not in c['s0'] and ((R.leaveasked and (h0 if R.two else s.h).get(nm,0)<c['seen'][t].l) or any(z[2]==nm for z in s.q)): break
                c['low']=m+1
        if R.close:   # history rows of closed files, tested on the anchor; a word found there needs its row (one read of that epoch, logged)
            go=True
            while go:
                go=False
                for n,b0,_ in s.live():
                    for y in range(max(s.hc.get(n.cm,0),(b0.l-1)//P.E),xl(hi)):
                        nm=('w',n.nf(y)[:7])
                        if n.nf(y) not in view.T.get(y,()): s.h[nm]=(y+1)*P.E; s.hc[n.cm]=y+1; continue
                        s.h[nm]=y*P.E; s.told+=1; log.append(('h',y))
                        for b in view.path[y*P.E+1:(y+1)*P.E+1]:
                            for c_,l_,f,i in srv.index(b).get(nm,()):
                                if f.txid not in srv.spoil: go|=s.row(f,b,i,('s',))
                        break
        s.closed=xl(hi)
        if R.stalehit and not s.ownses and any(z[3].l<=s.stale(hi) for z in s.q): s.told+=1; log.append(('old',s.cur.l//P.E)); s.rest(srv,s.cur.l)
        s.cursor(); s.stall+=s.backlog
        fb=view.path[max(s.agr()-P.fin,0)]
        for p in s.plans:   # finally invalid: an input is out of view and each anchor sent is off the final chain, or the date has passed
            if R.eraseinv and not p['stop'] and p['plan'].txid not in s.own and (xl(fb.l)>p['plan'].emax+1 or (any(n.cm not in view.leaf for n in p['plan'].ins) and all(off(f.anc,fb) for f in p['forms']))): p['stop']=True
        s.plans=[p for p in s.plans if not (p.get('old') and p['plan'].txid not in s.own and (s.looked[p['ad'][3]].discard(p['plan'].txid) or 1))]   # rows are reader state
        if s.foreign and R.Wfor: s.want=True
        if R.gone:
            cx=(s.tip.path[max(hi-P.fin,0)],False,[]); keep=[]
            for p in s.plans:
                if s.dead(p,cx): s.dropped=s.dropped+[p]
                else: keep.append(p)
            s.plans=keep
        srv.log.append((s.name,'sync',tuple(log),hi,0)); return True
    def audit(s,srv,view,why='clock'):
        if view.id!=s.tip.id: return
        st=s.aud.l
        if R.Wsync and s.foreign and why!='wipe': st=max(st,min(s.cur.l,view.l-R.TR))
        if R.audit and (R.Waud or why=='clock'):
            if R.audlab:
                for b in view.path[st+1:]:
                    for n,z in srv.index(b).items():
                        if n[0]=='o' and s.k.inv(n[1]) and not (R.Wsync and (why=='wipe' or s.foreign) and s.k.inv(n[1]) in s.lseen):
                            for c,l,f,i in z: s.row(f,b,i,('o',))
            n0=len(s.notes)
            if not (R.Wsync and (why=='wipe' or s.foreign)): s.rest(srv,st,True)
            s.cursor()
            if s.want or why=='wipe' or len(s.notes)>n0: s.rest(srv,min(s.cur.l,st)); s.cursor()
            srv.log.append((s.name,'audit',st,view.l,0))
        if (s.foreign and R.Wfor) or why=='wipe': T_=max(view.l,TRUE[0].l if TRUE[0] and R.Wmax else 0); s.wipe=(T_,xl(T_+P.fin*R.Wphi),{c for c in s.notes},set() if why=='wipe' else s.pre,s.wipe if R.Wadd and s.wipe and s.wipe[1]+4>xl(view.l) else None,set() if why=='wipe' else s.prelive)
        full=not (R.Wsync and (why=='wipe' or s.foreign)); s.want=s.foreign=False
        if full: s.aud=view.path[max(view.l-P.fin,st)]
    # ---- sender
    def anc(s): return s.tip.path[max(min(s.tip.l-R.b,s.agr() if R.ancagreed else 1<<30),0)]
    def ancs(s,ins):
        out=set(); st=[n.cm for n in ins]
        while st:
            c0=st.pop(); t=s.mk.get(c0)
            if t and t not in out and t in s.own and s.own[t][0].cmchg==c0: out.add(t); st+=[c for c,x in s.gone.items() if x[1]==t]
        return out
    def safe(s,t,cx):
        a,lent,ins=cx[:3]
        if t not in s.own or not a.has(s.own[t][1]): return False
        if R.loanrule in ('depth','final'): return s.agr()-s.own[t][1].l>=P.fin or t in s.ancs(ins)
        return not lent or not R.safe or (not R.Bloan and s.tip.l-s.own[t][1].l>=P.fin) or (len(cx)>3 and s.agr()-s.own[t][1].l>=P.fin) or t in s.ancs(ins)
    def dead(s,p,cx):
        pl=p['plan']; a=cx[0]
        if pl.txid in s.own: return False
        for c in [n.cm for n in pl.ins]+[pl.mint]:
            if c in s.gone and s.gone[c][1]!=pl.txid and s.safe(s.gone[c][1],cx):
                if not R.placetest or c==pl.mint or any(r['plan'].txid==s.gone[c][1] and not r.get('old') for r in s.plans): return True
                if not cx[1]:
                    b=s.gone[c][0]; lv=[w_ for g in b.forms for w_ in [q[0] for q in g.pairs]+[g.cmchg]]; k_=[t[0]=='in' and t[1].cm==c for t in pl.sl].index(True); o_=[t[0] for t in pl.sl].index('out'); t=pl.sl[o_]
                    j_=lv.index(pl.sl[k_][1].nf(s.own[s.gone[c][1]][0].e))+o_-k_
                    if not (0<=j_<len(lv) and lv[j_]==cmof(t[1],t[3],t[2])): return True
        if R.date and xl(a.l)>=pl.emax+2 and not (cx[1] and R.Bloan):
            ws=[w for t in pl.sl if t[0]=='out' for w in (cmof(t[1],t[3],t[2]),t[3])]
            if not any(w in a.T.get(y,()) for y in range(p['x'],pl.emax+2) for w in (ws or [n.nf(y) for n in pl.ins])): return True
        if p.get('shut') and (not p['lent'] or not R.shutlent) and R.shutend and not cx[1] and xl(a.l)>=pl.emax+2 and any(s.rowsok(n,p['x'],pl.emax+2,a) for n in pl.ins): return True
        if R.deadO and not (p.get('shut') and not (not R.shutend and s.agr()-P.fin>end(pl.emax))) and (R.loanrule not in ('depth','final') or not any(n.cm in a.leaf for n in pl.ins)) and (p['stop'] or not R.Oerase) and (not p['lent'] or not R.Olent) and not p.get('old') and (not p['forms'] if cx[1] and R.Oloan else all(off(f.anc,a) if R.Olen else not a.has(f.anc) for f in p['forms'])): return True
        return False
    def fate(s,p,a):
        k=R.loanrule; R.loanrule=''; r=s.fate_(p,a); R.loanrule=k; return r
    def fate_(s,p,a): return 'prior' if p['plan'].txid in s.own else 'met' if s.dead(p,(a,False,[])) else 'open'
    def status(s,d):
        ps=[s.fate(p,s.tip) for p in s.plans if p['debt']==d and p['ad']]
        return 'none' if not ps else 'paid' if 'prior' in ps else 'open' if 'open' in ps else 'dead'
    def final(s,d,v,text): return any(p['debt'] in (d,('old',v,text)) and p['ad'] and p['plan'].txid in s.own and s.agr()-s.own[p['plan'].txid][1].l>=P.fin for p in s.plans)   # the user counts a debt as paid once a payment is final
    def canform(s,d): return any(p['debt']==d and p['ad'] and not p['stop'] and s.Pok(p) and (xl(s.anc().l)<=p['plan'].emax or (R.keepe and s.tip.l<end(p['x']))) and all(n.cm in s.anc().leaf for n in p['plan'].ins) for p in s.plans)
    maybe=True; homes=0
    def inW(s): return s.wipe is not None and (s.maybe or not R.Wmark) and (R.Wabs or xl(s.anc().l)<s.wipe[1]+3)
    def lookup(s,ad):
        if not R.look: return
        have={p['plan'].txid for p in s.plans if p['ad'] and p['ad'][3]==ad[3]}; dn=s.looked.setdefault(ad[3],set()); filed={p['plan'].txid for p in s.plans if not p.get('old')}
        for t,(f,b) in s.own.items():
            if t in have or t in dn or t in filed: continue
            dn.add(t)
            for i in range(4*R.rr):
                K=chan(s.k.ovk,ad,i)[1]
                for j in range(len(f.pairs)):
                    o=open_ent(K,ad[1],f,j)
                    if o:
                        m=next((u for u in range(1024) if T(K,u)==parse(f)[0][j][:6]),None)
                        if m==0 and R.opencheck and opening(s.k.ovk,ad,i,chan(s.k.ovk,ad,i)[0],f.A) not in parse(f)[2]: m=None
                        if m is not None: s.plans.append(dict(plan=f.plan,debt=('old',o[2],o[3][:8]),ad=ad,i=i,m=m,forms=[f],stop=True,lent=True,old=True,x=f.e,dl=[]))
    def stopped(s,p): return p['stop'] or s.dead(p,(s.tip,False,[])) or xl(s.tip.l)>p['plan'].emax+1 or any(n.cm not in s.tip.leaf for n in p['plan'].ins)
    def parent(s,ps,cx):
        c7=cx+(1,) if R.finalparent else cx
        sf={p['m'] for p in ps if (s.safe(p['plan'].txid,c7 if p['m'] else cx) or (R.finalparent and p['m']==0 and s.safe(p['plan'].txid,c7))) and not (R.ownzero and p['m']==0 and p.get('old'))}
        if R.P0:
            if 0 not in sf: return None
            if cx[1] and R.Pa and not R.Bloan and not any(p['m']==0 and p['plan'].txid in s.ancs(cx[2]) for p in ps): return None
        elif not sf: return 0 if ps and not R.Pg else None
        if not R.Pg: return 1<<20
        if not R.Preach: return max(sf)
        top=0 if R.P0 else min(sf)
        for m in sorted(sf):
            if top<m<=top+R.g: top=m
        return top
    def Wp(s,p):
        w=s.wipe; s.wipe=p['W']; r=s.Wok(p['plan'].ins,p['lent'],p['lst']); s.wipe=w; return r
    def Wset(s,lent=False):
        o=set(); w=s.wipe
        while w: o|=set(s.Wone(w,lent)); w=w[4]
        return o
    def Wone(s,w,lent):
        t=w[0]; a=s.anc(); x=w[1]; pre=w[3]
        return [n for n,b,K in s.notes.values() if n.v>10 and not (R.Wsyncset and n.cm in s.byaud) and b.l<=t+P.fin*R.Wphi and s.gone.get(n.cm,(0,0))[1]!=b'?'
          and not (xl(a.l)>=x+3 and not (lent and R.Bloan) and s.absent(n,b,x+3,a))
          and (n.cm not in pre or (R.Wheld and (n.cm in w[5] or n.cm not in s.gone)))
          and (R.Wfin or n.cm not in s.gone or s.gone[n.cm][0].l>t)]
    def Wok(s,ins,lent,lst):
        if R.Wanc and (s.anc().l<=s.wipe[0]+P.fin*R.Wphi or s.anc().l>s.agr()): return False
        if R.Wneed and s.cur.l<s.wipe[0]+P.fin*R.Wphi: return False
        if lent and R.Wnolend:
            g_=s.agr()-P.fin
            if g_<=s.wipe[0]+P.fin*R.Wphi: return False
            if any((s.notes[n.cm][1].l if n in ins or n.cm not in s.gone else s.gone[n.cm][0].l)>g_ for n in s.Wset(False)): return False
            lent=False
        if not R.Wview and any(c not in s.notes for c in s.wipe[2]): return False
        return all(n in ins or (n.cm in s.gone and (s.gone[n.cm][1] in lst or not R.Wlist or any(p['plan'].txid==s.gone[n.cm][1] and not p.get('old') for p in s.plans)) and s.safe(s.gone[n.cm][1],(s.anc(),lent,ins))) or (not R.Wthis and any(p.get('W') is s.wipe and n in p['plan'].ins for p in s.plans)) for n in s.Wset(lent))
    def agr(s):
        if not (R.Bcap and TRUE[0]): return s.tip.l
        l=min(s.tip.l,TRUE[0].l)
        while TRUE[0].path[l].id!=s.tip.path[l].id: l-=1
        return l
    def chp(s,fp,i): return [r for r in s.plans if r['ad'] and r['ad'][3]==fp and r['i']==i]
    def lowok(s,ps,m,cx):
        cx=cx+(1,) if R.finalparent else cx
        return not R.Plow or all(s.safe(p['plan'].txid,cx) or s.dead(p,cx) or (R.lowshare and any(n in cx[2] for n in p['plan'].ins)) for p in ps if p['m']<=m-8)
    def Pok(s,p,cx=None):
        cx=cx or (s.anc(),p['lent'],p['plan'].ins); sh=lambda r:any(n.cm==x.cm for n in r['plan'].ins for x in p['plan'].ins)
        if R.W and R.Weach and p.get('W') and p['ad'] and (R.Wabs or xl(s.anc().l)<p['W'][1]+3) and not s.Wp(p): return False
        if R.M:
            for r in s.plans:
                if r is p: break
                if R.Mfile: bar=r['plan'].txid in p['dl']
                else: bar=r['ad'] and ((p['debt'] is not None and r['debt']==p['debt']) or (p['ad'] and r['ad'][3]==p['ad'][3])) and r['plan'].txid not in s.own and s.stopped(r)
                if bar and not sh(r) and not s.dead(r,cx): return False
        if p['ad'] and R.Pm and R.nearnum and R.unused:
            for r in s.chp(p['ad'][3],p['i']):
                if r is p: break
                if (r['m']==p['m'] or r['m']>=p['m']+8 and not r.get('old')) and not sh(r) and not s.dead(r,cx+(1,) if R.finalparent else cx): return False
        if not p['ad'] or p['m']==0: return True
        ps=[r for r in s.chp(p['ad'][3],p['i']) if r is not p]; t=s.parent(ps,cx)
        return t is not None and t>=p['m']-R.g and s.lowok(ps,p['m'],cx)
    def pay(s,debt,ad,v,rng,lent=False,post=False,text=None,kill=False,maybe=True):
        s.maybe=maybe and bool(ad); s.refs[debt]=s.refs.get(debt,-1)+1
        if lent and R.home:
            s.merge=0; r=s.pay_(debt,ad,v,rng,True,post,text,kill)
            ok=isinstance(r,dict)
            if isinstance(r,str) and r!='paid': s.homes+=1; r=s.pay_(debt,ad,v,rng,False,post,text,kill)
            if isinstance(r,dict) and ad: s.meas.append((s.tip.l,ok))
            return r
        s.merge=0; r=s.pay_(debt,ad,v,rng,lent,post,text,kill)
        if lent and R.merge and isinstance(r,str) and r!='paid': s.merge=1; r=s.pay_(debt,ad,v,rng,lent,post,text,kill)
        return r+'-loan' if lent and isinstance(r,str) and r!='paid' else r
    def pay_(s,*a):
        s.barred=s.nbar=0; r=s.pick(*a)
        while r=='wait:P' and s.barred<=s.nbar: s.barred+=1; r=s.pick(*a)   # one freed note of a plan that bars Parent, each in turn; then one from every such plan
        return r
    def pick(s,debt,ad,v,rng,lent,post,text,kill):
        a=s.anc()
        if post and len(s.pi.get(xl(min(a.l,s.agr())),()))>=4: return 'wait:nopost'
        if s.want and s.foreign: return 'wait:W-audit'
        if R.gate and s.wipe and s.cur.l<min(s.wipe[0]+P.fin*R.Wphi,a.l): return 'wait:W-gate'
        if s.tok: return 'wait:W-gate'
        if ad: s.lookup(ad)
        mn=lambda p:p['plan'].txid in s.own
        vis=[p for p in s.plans if not R.hide or not (mn(p) and s.agr()-s.own[p['plan'].txid][1].l>=P.fin) or p.get('old') or (ad and p['ad'] and p['ad'][3]==ad[3]) or (R.listunshown and p.get('shown',debt)==debt) or (R.mem and 'shown' in p)]   # what the request lists, or the user recalls
        if ad:
            for p in vis:
                if mn(p) and s.settled(p): p.setdefault('shown',debt)
            if any(p['debt'] in (debt,('old',v,text)) and p['ad'] and mn(p) for p in vis): return 'paid'
        named=[p for p in vis if debt is not None and p['debt']==debt]
        for p in named: p['stop']=True
        if R.inherit and ad and any(p.get('doubt') for p in named): s.maybe=True   # naming passes the doubt on
        near=[p for p in s.plans if p['ad'] and (p in named or (ad and p['ad'][3]==ad[3])) and p['plan'].txid not in s.own and s.stopped(p)]
        if not R.Maddr: near=[p for p in near if p in named]
        ripe={n.cm:n for n,b,K in s.live() if a.has(b) and s.usable(n,b)}; ag=s.agr(); dep=lambda n:ag-s.notes[n.cm][1].l
        lock={n.cm for p in s.plans if not s.stopped(p) and s.fate(p,a)=='open' for n in p['plan'].ins} if R.lock else set()
        ins=[]; fm=10
        if R.W and s.inW():
            ws=s.Wset(lent); ins=[n for c,n in ripe.items() if R.sweep and c not in lock and (n in ws or (lent and c in s.mk))]
            if ad and not s.Wok(ins,lent,s.own): return 'wait:W'
        fe=[n for c,n in ripe.items() if c in s.mk and c not in lock and n.psi==s.own.get(s.mk[c],[Fake(s,A=0)])[0].A]
        sp_=[p for p in s.plans if p['plan'].txid not in s.own and not p.get('old') and p not in named and s.stopped(p) and not s.dead(p,(a,lent,ins))]
        old_=lambda p:not R.stoplock or xl(a.l)>(p['plan'].emax+1 if p['lent'] or R.lockall else max([-2]+[f.e+1 for f in p['forms']])); soft={n.cm for p in sp_ if not old_(p) for n in p['plan'].ins}-{n.cm for p in named for n in p['plan'].ins}
        if R.leadstop:
            c=[n for p in sorted(sp_,key=lambda p:not (ad and p['ad'] and p['ad'][3]==ad[3])) if old_(p) for n in p['plan'].ins if n.cm in ripe and n.cm not in lock and n.cm not in soft and n not in ins]
            bp=[p for p in sp_ if ad and p['ad'] and p['ad'][3]==ad[3]]; bar=list(dict.fromkeys(n for n in c for p in bp if n in p['plan'].ins)); c=sorted(c,key=lambda n:-n.v); s.nbar=len(bar)*(len(bar)>1)
            if s.barred>len(bar)>1:
                for p in bp:
                    if not any(n in ins for n in p['plan'].ins): ins+=[n for n in bar if n in p['plan'].ins][:1]
            elif s.barred and bar: ins.append(bar[s.barred-1])
            elif c and (c[0].v>=v+fm+2 or not any(n.v>=v+fm+2 for k_,n in ripe.items() if k_ not in lock)): ins.append(c[0])
        if lent and R.rival and not R.home:
            for p in near:
                rv={s.gone[n.cm][1] for n in p['plan'].ins if n.cm in s.gone}; c=[n for n in fe if rv&s.ancs([n])]
                if c and not rv&s.ancs(ins): ins.append(c[0])
        if lent and s.merge: ins+=[n for n in fe if n not in ins]
        if R.M and R.allnamed: ins+=[ripe[c] for c in dict.fromkeys(n.cm for p in near for n in p['plan'].ins) if c in ripe and c not in lock and ripe[c] not in ins]
        if R.M:
            for p in near:
                if not s.dead(p,(a,lent,ins)) and not any(n in ins or n.cm in [x.cm for x in ins] for n in p['plan'].ins):
                    c=[n for n in p['plan'].ins if n.cm in ripe and n.cm not in lock]
                    if not c: return 'wait:M'
                    ins+=[ripe[n.cm] for n in (c if R.allnamed else c[:1]) if n not in ins]
        fr=[n for c,n in ripe.items() if c not in lock and n not in ins and c not in soft]; so=[n for c,n in ripe.items() if c in soft and c not in lock and n not in ins and R.short]
        for cl in ([[n for n in fr if dep(n)>=P.fin],[n for n in fr if dep(n)<P.fin]] if R.finfirst else [fr])+[so]:
            if sum(x.v for x in ins)>=v+fm+2: break
            f2=sorted([n for n in cl if n in fe and (dep(n)>=P.fin or not R.finfirst)],key=dep)[:1]
            def cnt(L_):
                t_=sum(x.v for x in ins); k_=0
                for n in L_:
                    if t_>=v+fm+2: break
                    t_+=n.v; k_+=1
                return k_
            big=sorted(cl,key=lambda n:-n.v)
            if cnt(f2+[n for n in big if n not in f2])>cnt(big): f2=[]
            if post: f2=sorted([n for n in cl if n.v>=fm+2 ],key=lambda n:n.v)[:1]
            for n in f2+sorted([n for n in cl if n not in f2],key=lambda n:-n.v):
                if sum(x.v for x in ins)>=v+fm+2: break
                ins.append(n)
        if sum(x.v for x in ins)<v+fm+2 or (R.largein and not any(x.v>10 for x in ins)): return 'wait:funds'
        if (lent or R.loanrule=='final') and R.finalin and not any(dep(n)>=P.fin and n.v>10 for n in ins): return 'wait:final'
        i=m=None
        if ad:
            cx=(a,lent,ins); sh=lambda p:any(n.cm==x.cm for n in p['plan'].ins for x in ins); ch=None; fresh=[]; reuse=None; busy=False; keep=None
            for j in range(R.V):
                js=[p['i'] for p in s.plans if p['ad'] and p['ad'][3]==ad[3] and p['i']&3==j]; j0=[p['i'] for p in s.plans if p['ad'] and p['ad'][3]==ad[3] and p['i']&3==j and p['m']==0 and not p.get('old')]
                j=j0[-1] if j0 else js[-1] if js else j+4*rng.randrange(R.rr)
                K=chan(s.k.ovk,ad,j)[1]; ps=s.chp(ad[3],j)
                u=max([s.nxt.get(K,0)]+[p['m']+1 for p in ps if p['m']<=2*len(ps)+8 or not R.Preach])
                if not R.unused: u=max([0]+[p['m']+1 for p in ps if p['plan'].txid in s.own])
                if R.lbits and s.lb.get(ad[3][:8],0)>>(j&3)&1 and not any(p['m']==0 and not (R.ownzero and p.get('old')) for p in ps): continue
                if ps and R.P0 and not any(p['m']==0 and not (R.ownzero and p.get('old')) for p in ps): continue
                if u==0: fresh.append(j); continue
                t=s.parent(ps,cx); free=lambda w:all(sh(p) or s.dead(p,cx+(1,) if R.finalparent else cx) or (not R.unused and p['plan'].txid not in s.own) for p in ps if p['m']==w)
                high=lambda w:not R.nearnum or all(sh(r) or s.dead(r,cx) for r in ps if r['m']>=w+8 and not r.get('old'))
                if t is not None and R.unused and R.Pg: u=next(w for w in range(t+1,1<<16) if all(p['m']!=w or (p['stop'] and not p['forms'] and not p['lent']) for p in ps))
                kp=[p['m'] for p in ps if R.keepm and p in named and (R.keepany or (sh(p) and not s.dead(p,cx))) and p['plan'].txid not in s.own and free(p['m']) and (p['m']==0 or (t is not None and p['m']<=t+R.g)) and s.lowok(ps,p['m'],cx) and high(p['m'])]
                if kp: keep=keep or (j,min(kp)); continue
                if t is not None and u<=t+R.g and s.lowok(ps,u,cx) and high(u): ch=ch or (j,u); continue
                c=[w for w in (range(t+1 if R.nearnum else 1,min(t+R.g+1,u)) if t is not None else [0]) if free(w) and s.lowok(ps,w,cx) and high(w)]
                if c: reuse=reuse or (j,c[0])
                else: busy=True
            ch=keep or ch
            if R.newc: ch=(rng.randrange(R.V)+4*rng.randrange(R.rr),0)
            if not ch:
                if reuse and (R.deadm or not fresh): ch=reuse
                elif busy and not reuse and not (fresh and (s.refs.get(debt,0)>=R.word if R.word else rng.random()<.1 and lent and not R.home)): return 'wait:P'
                elif fresh: ch=(rng.choice(fresh),0)
                else: return 'wait:labels'
            i,m=ch; K=chan(s.k.ovk,ad,i)[1]
            if R.file or not kill: s.nxt[K]=max(s.nxt.get(K,0),m+1)
        return s.build(debt,ad,v,i,m,ins,None,0,lent,post,rng,text,kill,[p['plan'].txid for p in near])
    def mintcoin(s,coin,val,rng): return s.build(None,None,0,0,0,[],coin,-val,False,False,rng,None,False,[])
    def build(s,debt,ad,v,i,m,ins,mint,vbal,lent,post,rng,text,kill,dl,file=True,lie=None):
        a=s.anc(); z=rng.randbytes(32); pl=Plan(z,ins,mint,vbal); k=s.k; fm=10; x=xl(min(a.l,s.agr())); tot=sum(n.v for n in ins)-vbal-v
        outs=[]; truth=[]; ops=[]; oo=bool(ad or mint or post or R.ownout); n_=len(ins)+oo; c=(n_+3)//4; hd=2+16*(n_+bool(mint))+OL*bool(ad and m==0)
        tl=(-hd)%32
        while tl//c<8: tl+=32
        tx=b''
        if post: tx=s.mkpost(lie); tl=len(tx)*c
        if ad:
            ct,K=chan(k.ovk,ad,i); psi=pl.psi(1); tg0=T(K,m); pk=ad[1]; tx=text+bytes(tl//c-8) if text else b''
        elif oo:
            v=max((tot-fm)//2,1); tot-=v; K=k.chg; psi=pl.psi(0); pk=pkof(*k.akn(F(K,15,psi))); tg0=H('coin',z,0)[:6]
            if post: u=s.pi.setdefault(x,set()); b=rng.choice([w for w in range(4) if w not in u] or [0,1,2,3]); u.add(b); tg0=F(K,22,x,b,n=6)
        if oo:
            fld=v|(1<<54 if tx else 0); rc=rcmof(K,psi,tg0,fld,int(bool(ad) and m==0),tx); outs.append((kof(rc,pk),v,int(bool(ad)))); truth.append((ad[3] if ad else k.seed,cmof(kof(rc,pk),psi,v),(rc,psi,v,tx)))
        em=x+1 if R.E else 10**6; pl.seal(outs,Z,tot,fm,em,0)
        tg=[tg0 if t[0]=='out' else H('coin',z,j+1)[:6] for j,t in enumerate(pl.sl)]+([H('coin',z,99999)[:6]] if mint else [])
        akn,rc=feekey(k,[tot*R.wbind]+tg+[mint or Z]+pl.D[:-1])
        pl.seal(outs,kof(rc,pkof(*akn)),tot,fm,em,0); D=pl.A
        ents=[ent(K,psi,tg0,fld) if t[0]=='out' else ent(k.chg,D,tg[j],tot) for j,t in enumerate(pl.sl)]+([ent(k.chg,D,tg[-1],tot)] if mint else [])
        tls=[F(k.chg,17,Dj,n=tl//c) for Dj in pl.D]
        if tx: tls[[t[0] for t in pl.sl].index('out')//4]=xor(tx,F(K,16,psi,n=len(tx)))
        if ad and m==0: ops=[opening(k.ovk,ad,i,ct,D)]
        pl.setmemo(mk(ents,ops,b''.join(tls)+F(k.chg,17,D,1,n=8)[:tl%c]))
        pl.truth=truth; pl.debt=debt; pl.owner=k; pl.ispay=bool(ad); pl.kinds=['own' if t[0]=='in' else 'num' if ad else 'post' if post else 'own' for t in pl.sl]
        p=dict(plan=pl,debt=debt,ad=ad,i=i,m=m,forms=[],stop=False,lent=lent,x=x,dl=dl,doubt=s.maybe and bool(ad) and s.wipe is not None,W=s.wipe if R.W and s.inW() else None,lst=set(s.own))
        if file and (R.file or not kill): s.plans.append(p)
        APPROVED.add(pl.txid); return p
    def form(s,p,fee):
        if p['stop'] or ((R.each or not p['forms']) and not s.Pok(p)): return None
        a=s.anc(); f=None
        if R.keepe and xl(a.l)==p['x']+1 and s.tip.l<end(p['x']):   # prove at the last anchor of epoch e, lift to a
            f=prove(p['plan'],a.path[(p['x']+1)*P.E+P.lag],fee)
            if f: f.anc=a
        if R.noless and xl(a.l)<p['x']: return None
        f=f or prove(p['plan'],a,fee)
        if f: p['forms'].append(f)
        return f
    def plc(s,f,b,i): return le(b.l,4)+bytes([[g.txid for g in b.forms].index(f.plan.txid) if any(g.txid==f.plan.txid for g in b.forms) else 0,i])
    def mkpost(s,lie=None):
        c=max(min(s.cur.l,s.tip.l-P.fin*R.pfin),0)
        if R.postaud: c=min(c,s.aud.l)
        ns=[x for cm,x in s.notes.items() if x[1].l<=c and x[0].v>0 and (cm not in s.gone or s.gone[cm][0].l>c or lie=='spent')]
        out=dict(s.lb)
        for p in s.plans:
            if p['ad']: out[p['ad'][3][:8]]=out.get(p['ad'][3][:8],0)|1<<(p['i']&3)
        ch=[(K,x) for K,x in s.ch.items() if x['b'].l<=c or x.get('post')]
        if s.plant: ch.append(s.plant)
        if lie=='empty': ch=[];ns=[];out={}
        if lie=='bits': out={}
        y=le(c,4)+s.tip.path[c].id[:16]+le(s.na,4)+le(len(ch),2)+le(len(out),2)+le(len(ns),2)
        for K,x in ch: tp=s.top(x,c); S={m for m,z in x['seen'].items() if z.l<=c}|x['s0']; y+=le(4*x['a']+x['i'],7)+K+le(tp,2)+bytes([sum(1<<u for u in range(8) if tp-u in S)])
        for k_,v_ in out.items(): y+=k_+bytes([v_])
        for n,b,K in ns: z_=bytearray(s.plc(s.place[n.cm][0],b,s.place[n.cm][1])); z_[3]=128*s.flag(n,b); y+=bytes(z_)
        w=512
        while w-2<len(y): w*=2
        return y+bytes(w-2-len(y))
    tok=0; birth=0
    def killed(s,srv,view):   # token written, then a kill
        if R.token: s.tok=1
        else: s.restore(srv,view); s.wipe=None   # rows saved, W not
    def rereadW(s,ls):
        if R.Wmedian: t=sorted(ls)[1]; s.wipe=(t,xl(t+P.fin*R.Wphi))+s.wipe[2:]
    def resync(s,srv,view): s.aud=s.cur=view.path[0 if R.fromstart else s.birth]; s.base=s.aud.l; s.h={}; s.closed=xl(s.base); s.want=True; s.audit(srv,view)
    def restore(s,srv,view):
        s.tok=0; got=None
        for b in reversed(view.path[1:]):
            ix=srv.index(b); yy=(b.l-1)//P.E
            for x in range(max(yy-2,0),yy+1):
                for j in range(4):
                    for c,l,f,i in ix.get(('e',F(s.k.chg,22,x,j,n=6)),()):
                        o=i<len(f.pairs) and open_ent(s.k.chg,s.k.akn(F(s.k.chg,15,f.pairs[i][1])),f,i)
                        if not o or len(o[3])<510 or not open_own(s.k,f)[0]: continue
                        y=o[3]; c=n8(y[:4]); s.pi.setdefault(x,set()).add(j)
                        if c>view.l or (R.pfinal and R.redo and view.l-b.l<P.fin) or (R.proot and view.path[c].id[:16]!=y[4:20]): continue
                        got=got or (y,c,b)
            if got: break
        c=0
        if got:
            y,c,pb=got; s.pb=pb; s.na=n8(y[20:24]); o=30; cb=view.path[c]
            def at(z):
                l=n8(z[:3])
                return (view.path[l].forms[z[4]],view.path[l],z[5]) if l<=view.l and z[4]<len(view.path[l].forms) and parse(view.path[l].forms[z[4]]) else None
            for _ in range(n8(y[24:26])):
                ai=n8(y[o:o+7]); tp=n8(y[o+39:o+41]); S={tp-u for u in range(8) if y[o+41]>>u&1}
                s.ch[y[o+7:o+39]]=dict(a=ai>>2,i=ai&3,b=pb,post=1,seen={},low=max(tp-7,0),top=tp,s0=S); s.lseen[(ai>>2,ai&3)]=pb; o+=42
            for _ in range(n8(y[26:28])): s.lb[y[o:o+8]]=y[o+8]; o+=9
            for _ in range(n8(y[28:30])):
                r=at(y[o:o+6]); o+=6; n1_=set(s.notes)
                if not r: continue
                if r[2]>=254: s.row(r[0],r[1],r[2],('c',))
                else:
                    for K in list(s.ch): s.row(*r,('t',K,None))
                if y[o-3]: s.flagged(set(s.notes)-n1_,r[1],c)
            for n,b,K in s.live():
                if s.readspent(n,K) and spent(cb,n): s.gone[n.cm]=(cb,b'?')
            for cn in s.mints:
                if cn in cb.ids: s.gone[cn]=(cb,b'?')
            s.tip=s.cur=s.aud=cb; s.base=c; s.closed=c//P.E
        s.sync(srv,view,free=True)
        if R.both: s.h={}; s.tried=set(); s.cur=view.path[c]; s.rest(Server(),c); s.cursor()
        s.audit(srv,view,'wipe')
        if R.skip: s.na+=R.G//4+n8(H('skip',view.id,s.k.seed)[:2])%(R.G//2)
        return c
fpof=lambda ad:ad[3]
mktext=lambda i:le(i,8)
def ktags(f):
    q=parse(f); return [(f.plan.kinds[i],e[:6]) for i,e in enumerate(q[0][:len(f.pairs)])]+[('first',o[:16]) for o in q[2]]
def padreuse(fs):
    d={}
    for f in fs:
        for o,cm,x in f.plan.truth:
            if isinstance(x,tuple): d.setdefault(xor(parse(f)[0][[p[0] for p in f.pairs].index(cm)][9:],le(x[2]|(1<<54 if x[3] else 0),7)),set()).add(cm)
    return sum(len(v)>1 for v in d.values())
def advb(g,tip,outs,memo,n=1):
    pl=Plan(g.randbytes(32),[],g.randbytes(32),-1000); o=outs(pl); o+=[(g.randbytes(32),0,20+j) for j in range(n-len(o))]
    pl.seal(o,g.randbytes(32),1000-sum(x[1] for x in o),10,10**6,0); pl.setmemo(memo(pl)); APPROVED.add(pl.txid); pl.truth=[]; return prove(pl,tip,5)
def junk(adv,allf,pend,tip,g):
    f=g.choice(pend) if pend and g.random()<.6 else g.choice(allf); q=parse(f)
    if not q: return None
    if g.random()<.4: return advb(g,tip,lambda pl:[],lambda pl:mk(q[0][:len(f.pairs)]+[g.randbytes(16)],q[2],b''.join(q[1])),len(f.pairs))
    e=g.choice(q[0]); return advb(g,tip,lambda pl:[],lambda pl:mk([e]*4,q[2]*3,b''),3)
def hostile(adv,hb,tip,g,m=None,i=None,z=None,v=None,off=None,ad=None):
    ad=ad or g.choice(hb); i=g.randrange(4) if i is None else i; ov=H('ov',g.randrange(2) if z is None else z); ct,K=chan(ov,ad,i); pk=ad[1]
    if m is None:
        m=0 if g.random()<.4 else g.choice([1,2,3,4,5,40])
        if g.random()<.15: pk=g.choice(hb)[1]
    v=g.choice([0,1,7]) if v is None else v; fld=v; tg=T(K,m)
    good=lambda pl:mk([ent(K,pl.psi(1),tg,fld),g.randbytes(16)],[opening(ov,ad,i,ct,pl.A)] if m==0 else [],b'')
    off=(g.random()<.15) if off is None else off
    f=advb(g,tip,lambda pl:[(kof(rcmof(K,pl.psi(1),tg,fld,int(m==0),b''),pk),v,1)],(lambda pl:b'\0'*64) if off else good)
    if off: f.fake=Fake(f,memo=good(f.plan))
    return f,(m==0 and g.random()<.3)
def falsepost(adv,h,tip,g,lie=None):
    h=copy.deepcopy(h); p=h.build(None,None,0,0,0,[],g.randbytes(32),-20,False,True,g,None,False,[],False,lie or g.choice(['empty','spent'])); p['plan'].truth=[]; p['plan'].owner=None
    return prove(p['plan'],tip,5)
def swap(srv,h,tip,g,forged=0):
    rec=[(f,b) for b in tip.path[h.cur.l+1:] for f in b.forms]
    for f,b in rec:
        if hasattr(f,'fake'): f.fake.forged=forged; srv.swap[f.txid]=f.fake
        elif getattr(f.plan,'owner',None) is h.k and f.plan.ispay and g.random()<.5:
            o=[r for r in b.forms if r is not f and getattr(r.plan,'owner',None) is h.k and r.e==f.e and r.plan.ins]
            if o and g.random()<.7:
                r=o[0]; j=[t[0] for t in r.plan.sl].index('in'); k=[t[0] for t in f.plan.sl].index('in'); pp=list(r.pairs); pp[j]=f.pairs[k]
                srv.swap[f.txid]=Fake(r,pairs=pp,forged=forged); srv.omit.add(r.txid)
            else: srv.swap[f.txid]=Fake(f,txid=g.randbytes(32),memo=g.randbytes(64),A=g.randbytes(32))
def badhost(h,ad,g):
    h=copy.deepcopy(h); a=h.anc(); c=[n for n,b,K in h.live() if a.has(b) and n.v>40]
    if not c: return None
    p=h.build(None,ad,5,g.randrange(4),g.choice([1,3,40]),[g.choice(c)],None,0,True,False,g,None,False,[],False); p['plan'].truth=[]; return p
# flag -> fault modes in which the random runs flip it
CONTROLS=dict(height='intact',Pg='intact',unused='intact')
