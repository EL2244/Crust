# parties.py: objects, merger, closer, miner. All parties exchange bytes.
from wallet import *
import pickle,sys
def pmap(f,xs,n=None):      # fork n workers; results and timers come back
    xs=list(xs); n=min(n or pf.THR,len(xs)); ps=[]; ids=[]
    if n<2: return list(map(f,xs))
    sys.stdout.flush()
    for k in range(n):
        r,w=os.pipe()
        ids.append(os.fork())
        if not ids[-1]:
            try: pf.CNT.clear(); o=[f(x) for x in xs[k::n]],pf.CNT
            except BaseException as e: o=e
            with os.fdopen(w,'wb') as y: pickle.dump(o,y)
            os._exit(0)
        os.close(w); ps.append(os.fdopen(r,'rb'))
    o=[None]*len(xs); R=[pickle.load(r) for r in ps]; [os.waitpid(i,0) for i in ids]
    for k,x in enumerate(R):
        if type(x) is not tuple: raise x
        o[k::n]=x[0]; [pf.CNT.setdefault(a,[]).extend(b) for a,b in x[1].items()]
    return o
class Obj:      # forms, tops (Nd with body, or a bare content), x: key -> head, or (body, approval)
    def __init__(s,fs,tops,x): s.fs,s.tops,s.x=fs,tops,x
    keys=lambda s:[k for t in s.tops for k in(t.live() if type(t) is Nd else [t])]
    forms=lambda s:[s.fs[w] for w in dict.fromkeys(k[0] for k in s.keys())]      # forms stand in tree order
    idx=lambda s:{k:i for i,k in enumerate((f.wid,g) for f in s.forms() for g in range(f.C))}; P=property(lambda s:lib(next(iter(s.fs.values())).br)); log=lambda s:wlog(s.P,[s.tops],s.idx())
    def wire(s): w=lambda *a:J(leb(len(y))+y for y in a); F=s.forms(); return leb(len(F))+J(map(fwire,F))+s.log()+J(w(t.body,*map(s.x.get,t.live())) if type(t) is Nd else w(s.x[t][0],s.x[t][1] or b'') for t in s.tops)
    def ct(s,S):
        c={y.key:y for f in s.forms() for y in contents(S,f)}
        for k,y in c.items():
            v=s.x.get(k)
            if type(v) is tuple: y.body,y.ab=v
            else: y.head=v
        return c
    def cut(s,gone):      # gone: a test on forms
        g=lambda k:gone(s.fs[k[0]]); T=[y for y in(t.cut(g) if type(t) is Nd else None if g(t) else t for t in s.tops) if y]; return Obj({w:f for w,f in s.fs.items() if not gone(f)},T,{k:v for k,v in s.x.items() if not g(k)})
    def check(s,S):      # anchor, cover and node rules, Check or Open, phi, Tie; fills what cuts keep
        c=s.ct(S); I,_=items(s.P,[s.tops],(),c)
        try: must(all(s.P.ncheck(*i[1:]) if i[0]>1 else s.P.open(i[1]) if i[0] else i[1].ok() for i in I[0]),'body'); return s
        finally: drop(s.P,I)
def robj(b):
    r=Rd(b); F=[rwire(r) for _ in range(r.leb())]; must(F and len({f.br for f in F})==1); L,_=rlog(lib(F[0].br),r,[(f.wid,g) for f in F for g in range(f.C)]); must(len(L)==1); T=L[0]; x={}; g=lambda:r.get(r.leb())
    for t in T:
        if type(t) is Nd: t.body=g(); x.update((k,g()) for k in t.live())
        else: x[t]=g(),g() or None
    r.end(); return Obj({f.wid:f for f in F},T,x)
bare=lambda r:Obj({r.f.wid:r.f},[(r.f.wid,g) for g in range(r.f.C)],{(r.f.wid,g):(b,r.ab[g] if g<len(r.ab) else None) for g,b in enumerate(r.b)})
def join(O):
    o=Obj({},[],{})
    for x in O: x=bare(x) if type(x) is Rel else x; o.fs.update(x.fs); o.tops+=x.tops; o.x.update(x.x)
    return o
def merge(S,o,levels=99,top=1,ty=2,batch=None,any_=0):      # level by level, a level in batches under shared roots, till top tops are left or a cap binds
    P=o.P; c=o.ct(S); x=dict(o.x); f=P.nt[abs(ty)][0]; T=[]; pi=lambda w:w-(-w//32); ht=lambda t:1+max(map(ht,t.s)) if type(t) is Nd else 0
    for t in o.tops:
        if type(t) is Nd: q,w=derive(P,t,c,set()); T.append((t,q,pi(w),t.body))
        else: must(c[t].ok() or any_,'body'); T.append((t,P.leafrec(c[t]),8,c[t])); must(T[-1][1],'vderive')
    ty+=max([y.P.st for y in c.values()]+[t.ty-2&-4 for t in o.tops if type(t) is Nd])      # the highest step below
    while levels and(len(T)>top or f<2):
        levels-=1; Gs=[[]]
        for t in T:
            if len(Gs[-1])==f or sum(y[2] for y in Gs[-1])+t[2]>P.ru.SCAP or any(ht(y[0])>=P.ru.HCAP for y in Gs[-1][:1]+[t]): Gs.append([])
            Gs[-1].append(t)
        jb=[(Nd(ty,None,None,[y[0] for y in g]+[None]*(f-len(g))),[y[1:] for y in g]+[(None,0,None)]*(f-len(g))) for g in Gs if len(g)>1 or f<2 and g]
        if not jb: break
        for i in range(0,len(jb),batch or P.cap): must(P.merge(jb[i:i+(batch or P.cap)],any_),'merge')
        it=iter(jb); T=[]
        for g in Gs:
            if len(g)<2<=f or not g: T+=g; continue
            n,ch=next(it); q=P.noderec(n,[y[:2] for y in ch]); assert q; T.append((n,q,pi(sum(y[1] for y in ch)),n.body))
            for y in g:
                P.free(y[1])
                if type(y[0]) is not Nd: x[y[0]]=y[3].head      # the body shrinks to a head
        if f<2: break
    [P.free(t[1]) for t in T]; return Obj(o.fs,[t[0] for t in T],x)
def seal(S,o,t,j=0,any_=0):
    I,_=items(o.P,[o.tops],(),o.ct(S))
    try: s=o.P.close(I[0],sctx(o.P,t,j),any_); must(s,'close'); return s
    finally: drop(o.P,I)
def cbo(br,d,to,mint,more=0):      # all that the coinbase may take (+ more), in the fewest coins below 2^51
    for k in range(1,99*bool(to)):
        v=purse(br,d,len(mint)+k)-sum(x[2] for x in mint)+more
        if v<=k*(LIM-1): return [(to,v//k+(i<v%k)) for i in range(k)]*(v>0)
    return []
def mine(S,L=(),mint=(),to=None,any_=0,more=0):      # L: lists, Obj or (Obj, seal); the coinbase takes what it may
    L=[x if type(x) is tuple else(x,None) for x in L]; o=join(x[0] for x in L); fs=o.forms(); d=native(S,fs); br=brat(S.t)[1]; lg=wlog(lib(br),[x[0].tops for x in L],o.idx()) if fs else b''
    if any(y is None for _,y in L):
        I,_=items(o.P,[x[0].tops for x in L],(),o.ct(S))
        try: L=[(x,y or o.P.close(I[j],sctx(o.P,S.t,j),any_)) for j,(x,y) in enumerate(L)]; must(all(y for _,y in L),'close')
        finally: drop(o.P,I)
    return mkblk(S.t,S.hd,S.peek(d),cbo(br,d,to,mint,more),mint,fs,lg,[y for _,y in L])
def fits(S,f):
    try: native(S,[f]); return True
    except Bad: return False
class Twin:      # an unpruned and a pruned validator that must agree
    def __init__(s): s.F,s.P,s.n=Full(),Pruned(),[0,0]
    def add(s,raw):
        r=[]
        for v in s.F,s.P:
            try: v.add(raw); r.append('')
            except Bad as e: r.append(str(e))
        assert r[0]==r[1] and s.F.anchor(s.F.t)==s.P.anchor(s.P.t) and(s.F.t%E or s.F.recs(ixc(s.F.t))==s.P.recs(ixc(s.F.t))) and s.F.pool==s.P.pool and s.F.ut==s.P.ut,r; s.n[bool(r[0])]+=1; return r[0]
    def back(s,k): [s.P.undo() for _ in range(k)]; s.F=s.F.upto(s.F.t-k); assert s.F.hd==s.P.hd
    def mine(s,*a,n=1,**k):
        for _ in range(n): b=mine(s.F,*a,**k); r=s.add(b); assert not r,r
        return b

# DUMP=dir: every block tested under the true rules, with its verdict, for other validators
import ledger as lg,json
if os.environ.get('DUMP'):
    _v,_s,_k=lg.valid,set(),0
    def valid(S,raw):
        k=G('x',raw); x=any(y[:1] not in'hdow' for y in OFF) or any(a.__dict__!=b['rules'] for a,b in zip(RU,NET['BR'])) or k in _s or type(S) not in(Full,Pruned)
        def out(v):
            if x: return
            _s.add(k); f='%s/%s-%s-%d.ch'%(os.environ['DUMP'],os.path.basename(sys.argv[0])[:-3],os.environ.get('SEC',''.join(sys.argv[1:2])).replace(' ','.'),os.getpid())
            with open(f,'ab') as o:
                if not o.tell(): o.write(json.dumps(dict(NET,pid=PID.hex(),pre=[y.hex() for y in PRE])).encode()+b'\n')
                o.write(le(len(raw),4)+raw+le(len(v),1)+v.encode())
        try: r=_v(S,raw)
        except Bad as e: out(str(e) or 'bad'); raise
        out(''); return r
    lg.valid=valid
