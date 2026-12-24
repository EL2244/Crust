# hostile.py: what suite.py and walks.py share: hostile provers and miners made of honest parts.
import os; os.environ.setdefault('SUB',str(1<<53))
from parties import *
import ledger as lg,copy,contextlib,random,re,sys,traceback
RE=pf.REAL; SEED=ev('SEED',1); rnd=random.Random(SEED); rb=rnd.randbytes
@contextlib.contextmanager
def off(*r):
    r=set(r)-OFF; OFF.update(r)
    try: yield
    finally: OFF.difference_update(r)
@contextlib.contextmanager
def dial(**k):
    k.update(dict(GROUPS=k['ROOM']//2) if 'ROOM' in k else{}); T=[x.__dict__ for x in RU+[lg]*(set(k)<=set(RN[5:21]))]; o=[{a:x[a] for a in k} for x in T]; [x.update(k) for x in T]      # suites overwrite the record's fields in place; restored afterwards
    try: yield
    finally: [x.update(y) for x,y in zip(T,o)]
def fork(W): V=Twin(); V.F=W.F.upto(W.F.t); V.P=copy.deepcopy(W.P); return V
def why(f,*a,**k):
    try: f(*a,**k); return ''
    except Bad as e: return str(e) or 'bad'
def tr(W,raw): a,b=why(valid,W.F,raw),why(valid,W.P,raw); assert a==b,(a,b); return a
def refit(f,W,sm=1,cm=1,nf=1):      # all that a prover who owns the plan derives anew from a witness
    s=0; a=[]; e=ix(f.l)
    for g,w in enumerate(W):
        kd=h('po',w['rp'],w['hv'],w['tw'])
        for i in w['in']:
            if i['re']: i['c']=wd(cmf(owf(i['rcm'],pkf(kd,i['bl'],i['nk'])),i['al'],i['j'],i['v']%LIM),0); i['kx']=kxf(i['nk'],i['rcm'],i['c'])
            else: i['c'],i['kx']=Z,i['s']
        s=(s+sum(i['v'] for i in w['in'])-w['vo'][1]-w['w']-f.vbal*(g<1))%2**64
        if sm: w['th']=w['th'][:32]+le(s)+w['th'][40:]
        w['D']=D0(w['ow'][0]*(g<1),w['w'],w['cap'],w['lm'],f.idw,*[i['c'] for i in w['in']]); a.append(name(Bf(w['th'],w['D'],kd,f.n,g)))
    for g,w in enumerate(W): w['thp'],w['Dp']=W[g-1]['th'],W[g-1]['D']
    f=f.but(a=a); I=[i for w in W for i in w['in']][:f.n]
    return f.but(cm=[cmf(W[x//2]['ow'][x%2],f.al[x//2],x%2,W[x//2]['vo'][x%2]%LIM) for x in range(f.n)] if cm else f.cm,nf=[[name(yf(i['re'],i['kx'],i['c'],e+d)) for i in I] for d in range(len(f.nf))] if nf else f.nf)
def seats(W,pl,a,key,st=None):      # pl: place by group or None; honest state words unless st
    ac,rm=0,W[0]['tw']
    for g,(w,p) in enumerate(zip(W,pl)):
        w['pe']=0 if p is None else 1<<p; ac|=w['pe']; rm>>=p is not None
        if p is not None: w['Y'],w['uw']=key(p); w['pp']=a.pp[p]
        if st and g in st: ac,rm=st[g]
        w['th']=w['th'][:40]+le(ac|rm<<16)
zof=lambda H,p:H.devs[p].z(H.devs[p].file(H.fx(p))[1])[0]
def zrel(H,p,S,edit=None,own=None,aps={},ts=None,**k):      # no press: approvals from the keys the adversary owns (own: places; None: all), else from a key of its own
    T=[]; f,b=H.prove(p,S,rb(32),any_=1,edit=lambda f,W:(T.append(W),edit and edit(f,W))[1],**k); P=lib(f.br); zs={Fz(y):y for y in p.zs+[zof(H,i) for i in(range(len(H.devs)) if own is None else own)]+[H.devs[0].z(('c',H.x))[0]]*(own is None)}
    A=[aps.get(g) or P.approve(rb(32),zs.get(w['Y'],p.zs[0]),w['k'],f.m,g) for g,w in enumerate((T[0]*2)[:f.R])]
    r=Rel(f.but(aps=[x[0] for x in A],ts=H.evid(p,p.q['tp'][:1]==b'\2' and H.devs[0].sig(H.x,f.m),T[0][0]) if ts is None else ts),b,[x[1] for x in A])
    for c,w in zip(r.fill(S),T[0]) if 'l' in RE else(): q=pf.rel(c.hd,dict(w,vo=[v%LIM for v in w['vo']]),c.tab.R); k=not q[2] and pf.tie(c.hd,q[0]),bool(P.check(c)); AGR[k]=AGR.get(k,0)+1; k[0]==k[1] or print('relation',k[0],'Check',k[1],q[2])
    return r
AGR={}      # (relation and Tie in integers, the leaf's Check) -> groups; the rows hold 51 bits of a value
ob=lambda x:x if type(x) is Obj else join(x if type(x) is list else [x])
def forge(S,L,mv=(),fs=None,seals=None,log=None,col=None,hdr=None,mint=(),to=None,more=0,out=None):      # a miner that tests nothing it can skip
    L=list(map(ob,L)); o=join(L); fs=o.forms() if fs is None else fs; d=native(S,fs); br=brat(S.t)[1]; P=lib(br); idx={k:i for i,k in enumerate(d.ct)}; T=[x.tops for x in L]; lw=wlog(P,T,idx,mv) if fs else b''
    if seals is None:
        c={k:copy.copy(y) for k,y in d.ct.items()}
        for x in L:
            for k,v in x.x.items():
                if k not in c: continue
                if type(v) is tuple: c[k].body,c[k].ab=v
                else: c[k].head=v
        I,_=items(P,T,mv,c)
        try: seals=[P.close(l,sctx(P,S.t,j)) or P.close(l,sctx(P,S.t,j),1) for j,l in enumerate(I)]; must(all(seals),'no seal')
        finally: drop(P,I)
    lw=log(lw) if log else lw; raw=mkblk(S.t,S.hd,S.peek(d),cbo(br,d,to,mint,more) if out is None else out,mint,fs,lw,seals)
    if col: n=132+32*isQ(S.t+1); r=Rd(raw,n+32); c=[r.get(r.leb()) for _ in range(12)]; col(c); raw=raw[:n]+cdg(c)+J(leb(len(x))+x for x in c)
    return hdr(raw) if hdr else raw
def anyhead(c):      # the head of a body, true or false
    P=c.P
    if 'l' not in RE: return c.body[:416]
    n=P.l.test_head(c.hd,c.tab.b,c.stub,c.body,P.o[1]); return P.o[1].raw[:n]
def node(S,o,sl,ty=None):      # one node over slots: tops of o, None, or (stub nodes) dead from birth
    P=o.P; ty=ty or T4(P); c=o.ct(S); ch=[]; x=dict(o.x); sl=sl+[None]*(P.nt[ty][0]-len(sl))
    for t in sl:
        if type(t) is Nd: q,w=derive(P,t,c,set()); ch.append((q,w-(-w//32),t.body))
        elif t is None or t[0]=='D': ch.append((None,t and t[2] or 0,None))
        else: c[t].head=anyhead(c[t]); ch.append((P.leafrec(c[t]),8,c[t])); must(ch[-1][0],'vderive'); x[t]=c[t].head
    n=Nd(ty,None,None,sl); must(P.merge([(n,ch)]) or P.merge([(n,ch)],1),'no node'); P.free(P.noderec(n,[y[:2] for y in ch])); [P.free(y[0]) for y in ch if y[0]]; return Obj(o.fs,[n]+[t for t in o.tops if not any(t is y or t==y for y in sl)],x)
T4=lambda P:min(t for t,v in P.nt.items() if v[0]==4); T1=lambda P:min([t for t,v in P.nt.items() if v[0]==1] or [T4(P)])
flip=lambda b,i,m=1:b[:i]+bytes([b[i]^m])+b[i+1:]
def RULES():
    s=''.join(open(HERE+'/'+f).read() for f in('ledger.py','proofs.py','wallet.py')); return {x for x in re.findall(r"\b(?:need|on)\('([\w.]+)'[,)]",s)}|{x for x in USED if x[0] in'rtuv'}|{'vname.0','vname.1'}
