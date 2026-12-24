# pool.py: pool, relay and template policy, both stages. Parties exchange bytes only.
import os,sys; sys.path.insert(1,os.path.dirname(os.path.abspath(__file__))+'/../../systems/logged-design/chain')
from parties import *
import collections,random,ledger as lg
KEYS=random.Random(ev('SEED',1))      # the nodes' secret keys, seeded so that runs repeat
U,TICK,DUE,AGE,KEEP,NOFF,SLOTS,SMAX,FEW=2560,10,(30,4),50,ev('KEEP',DL),(1<<9,1<<18),128,100000,ev('FEW',1)      # up to FEW items stay direct
body=lambda S:128000+240*brat(S.t)[3]; PAD='l' not in pf.REAL      # bytes a group at most; stub bodies are charged so
K_=dict(W=lg.BCAP-3*2**17,lane=48*U,ws=0,cap=ev('LIST'))      # tests lower W, and set ws, cap
Wt=lambda:K_['W']; WS=lambda:K_['ws'] or -(-Wt()//24); POOL=lambda c:Wt()*(6,1)[c]; lcap=lambda br:K_['cap'] or 2**21//(1536+2*brof(br)[3])      # full items a list
own=lambda:(Wt(),Wt(),60,96,224,5000000); far_=lambda:(Wt(),Wt()+SMAX,63,120,256,6000000)      # room for pooled items; for a thin closer's pulled covers
tags=lambda f:sum(f.nf,[])+tpp(f.tp)[0]; tip=lambda f:f.fee-f.floor; grp=lambda F:sum(f.C for f in F); fees=lambda o:sum(f.fee for f in o.fs.values()); ntag=lambda f:2*f.C+len(tpp(f.tp)[0]); ftm=lg.ftm
def tg(f):
    if 'tg' not in f.c: f.c['tg']=[G('tg',x,n=12) for x in tags(f)]
    return f.c['tg']
wf=lambda f:max(len(f.pack)+128*f.C,U*ntag(f)//2*on('r.u')); ask=lambda w,b:PRC*w-(-PRC*w*4**b//10)      # weight of a form; least fee of band b
band=lambda fee,w:(max(10*(fee-PRC*w)//(PRC*w),0).bit_length()+1>>1)-1; bf=lambda f:band(f.fee,wf(f))
q1=lambda n:enc([n.ty,[i and i[:3] for i in n.inf],n.r[0]]); nds=lambda o:[n for t in o.tops if type(t) is Nd for n in t.nodes()]; wt=lambda t:(-sum(i[1] for i in t.inf if i),min(t.live())) if type(t) is Nd else(0,0)
only=lambda o,A:o.cut(lambda f:f.wid not in A); swire=lambda o,s:enc([[fwire(f) for f in o.forms()],o.log(),s]); order=lambda F:sorted(F,key=lambda f:(-bf(f),f.wid))      # by band, then wid
def rseal(b): F,g,s=dec(b)[0]; F=[rwire(Rd(x)) for x in F]; r=Rd(g); (T,),mv=rlog(lib(F[0].br),r,[(f.wid,g) for f in F for g in range(f.C)]); r.end(); must(not mv); return Obj({f.wid:f for f in F},T,{}),s
def use(S,L):      # what lists (object, seal or None) on whole forms take: forms' weight, bytes in the worst coding, seals, slow items, nodes and unsealed tops over groups, us
    o=join(x for x,_ in L); c=o.ct(S); N=nds(o); return [sum(map(wf,o.fs.values())),sum(len(f.pack) for f in o.fs.values())+len(wlog(o.P,[x.tops for x,_ in L],o.idx()))+40*len(N)+2*len(c)+sum(len(y)+3 if y else 256*len(x.tops)+8*len(x.keys()) for x,y in L),sum(bool(y) for _,y in L),sum(o.P.thin(x.tops,c) for x,_ in L),max(len(N)+ntop(L)*on('r.ntop')-len(c),0),sum(stm(x.tops,c) for x,_ in L)+sum(map(ftm,o.fs.values()))+sum(ntm(n,c) for n in N)]
weigh=lambda u:max(-(-x*Wt()//c) for x,c in list(zip(u,own()))[:6 if on('r.w') else 1]); within=lambda Us:all(sum(x)<=c for *x,c in zip(*Us,far_())) or not on('r.far')
def still(S,f): e=ix(f.l); return f.br==brat(S.t)[1] and S.t<f.l+LA and S.t<=(f.exp or S.t) and alive(S.t) and not any(S.has(e+k,y) for k,x in enumerate(f.nf) for y in x) and all(map(S.coin,tpp(f.tp)[0]))      # the form's validity checks again, on a longer chain
def trial(S,L,mint=(),to=None):      # '' iff these lists make a valid block
    try: valid(S,mine(S,L,mint,to)); return ''
    except Bad as e: return str(e) or 'bad'
class Breach(BaseException): pass
BREACH=[]
def holds(ok,w):
    if not(ok or OFF):
        BREACH.append(w)
        if ev('STRICT'): raise Breach(w)      # test runs only
def safe(f):      # false or malformed bytes ban, never crash
    def g(s,p,*a):
        try: return f(s,p,*a)
        except Exception as e:
            if not on('r.safe'): raise
            s.kick(p,str(e) if type(e) is Bad else 'malformed')
    return g
class It:      # a pooled item: k 0 a release, 1 a lone seal
    def __init__(s,k,f,u,x,t): s.k,s.f,s.u,s.x,s.t0=k,f,u or [wf(f),wf(f),0,0,0,ftm(f)+1100*f.C],x,t; s.w=w=weigh(s.u); s.id=bytes([k])+(G('si',swire(*x)) if k and on('r.id') else f.wid); s.b=band(f.fee,w); s.c=int(w>3*U and on('r.two')); s.of=[s.id,w,f.fee,tg(f),2 if k else f.C]      # a seal is charged as 2 groups
    wire=lambda s:swire(*s.x) if s.k else s.x.wire()
class Net:      # one clock; a message takes lat seconds, an answer also its bytes at the link's rate
    def __init__(s): s.now,s.q,s.cut,s.N,s.lat=0,collections.deque(),None,[],ev('LAT',1)
    up=lambda s,a,b:not s.cut or(a.name in s.cut)==(b.name in s.cut)
    def flow(s):
        while 1:
            while s.q and s.q[0][3]+s.lat<=s.now:
                a,b,m,_=s.q.popleft()
                if s.up(a,b) and a not in b.ban: b.got['ann']+=len(enc(m)); b.hear(a,m)
            if not any([n.pump() for n in s.N]): break
    def step(s,dt=1):
        for _ in range(dt):
            s.now+=1
            for n in s.N:
                if n.kap: n.bud=min(n.bud,0)+n.kap
                if(s.now+n.ph)%TICK==0: n.tick()
            s.flow()
    def run(s):      # till nothing is on its way
        s.flow()
        while s.q or any(a[3] for n in s.N for a in n.op): s.step()
class Node:
    least,ph,upl,gk,hk=32,0,ev('UPL',125000000),ev('GK',12500000),125000      # groups of a tree; second of the tick; bytes a second: uplink, grant, a host's
    dn,hold,meter,upq,blq,dq=0,0,0,0,0,(0,0)      # set by cases: a shared downlink (bytes a second); no answer before this time; blocks take time on the uplink. Queues: uplink, blocks, strangers' answers
    def __init__(s,net,name,fat,full=0,mode=None,lane=0,kap=0):      # mode of a fat closer: merge | few | direct; kap: bytes a second, 0 unbounded
        s.net,s.name,s.fat,s.mode,s.lane,s.kap,s.bud=net,name,fat,mode,lane,kap,kap or 1<<99; s.S=(Pruned,Full,int)[full](); s.hi=T0; s.bk,s.ch,s.lie={},[],None; s.cho,s.sub,s.src,s.pe,s.lst,s.ban,s.fr=[],[],[],{},set(),set(),{}; net.N.append(s)
        s.pool,s.tg,s.bd,s.gr,s.own,s.park,s.pul,s.kn,s.ln,s.bnd={},{},({},{}),{},{},{},{},{},{},{}; s.hand,s.top,s.out,s.shut,s.pre,s.op=[],[],[],[],[],[]; s.wb,s.cnt,s.got,s.n=[collections.Counter() for _ in range(4)]; s.key=KEYS.randbytes(32); s.fresh()
    def fresh(s): s.of,s.ref,s.mark,s.redo={},set(),{},set(); s.told,s.E,s.by=[collections.Counter() for _ in range(3)]      # no verdict, floor or offer outlives a tip
    live=property(lambda s:{x.f.wid:x.f for x in s.pool.values()}); from_=property(lambda s:s.src,lambda s,o:(setattr(s,'src',list(o)),[x.lst.add(s) for x in o]))      # pulls are agreed on both sides
    def link(s,*o):      # s chooses o and is offered their pools, as far as their uplinks bear
        for x in[x for x in o if(s not in x.sub and s not in x.ban or not on('r.one')) and(s in x.pe or not x.full(s))]: s.cho.append(x); s.pe[x]=x.pe[s]=1; x.sub+=[s]*(x.gk>=8*(body(x.S)+U) and x.gk*(len(x.sub)+1)<=x.upl or not on('r.grant'))
    full=lambda s,p:len({p,*s.pe,*s.of,*s.park,*(a[1] for a in s.op)}-{*s.cho}-s.ban)>SLOTS
    def wire(s,p,n):      # when n bytes from p are in
        t=max(s.fr.get(p,0),s.net.now,p.hold,p.upq); e=t+n/(min(p.gk,p.upl/len(p.sub)) if s in p.sub else p.hk)
        if s.dn and p not in s.cho: a,b=s.dq; a,b=(a,b) if t<=b else(t,t); e=max(e,b+n/s.dn*(4 if on('r.link') else 1)); s.dq=a,e      # strangers are read at their quarter
        elif s.dn and not on('r.link') and s.dq[0]<e<s.dq[1]: e=s.dq[1]      # or else their burst holds up everyone
        s.fr[p]=e; return e+s.net.lat
    def send(s,p,n):      # a block on a metered uplink: inside the grant, after all granted traffic, or (rule off) ahead of it
        if not on('r.last'): s.upq=s.blq=max(s.upq,s.net.now)+n/s.upl
        elif p in s.sub: p.wire(s,n)
        else: s.blq=max(s.blq,s.net.now)+n/max(s.upl-s.gk*len(s.sub),1)
    def say(s,*m): s.net.q.extend((s,p,m,s.net.now) for p in s.pe)
    def kick(s,p,e):      # late: muted till the tip; false: a ban
        s.n['ban '*(e!='late')+e]+=1; on('r.mute') and(s.ban,s.ref)[e=='late'].add(p); [d.pop(p,0) for d in(s.of,s.pul,s.park,s.bnd)]; s.op=[a for a in s.op if a[1] is not p]; s.sub=[a for a in s.sub if a not in s.ban]
    @safe
    def hear(s,p,m): must(len(m)==3 and m[0] in('o','b')); (s.on_o if m[0]=='o' else s.on_b)(p,*m[1:])
    def get(s,p,k,*a,w=0):
        b=safe(lambda p,s:p.serve(s,k,*dec(enc(a))[0]))(p,s) if s.net.up(s,p) and s not in p.ban else None; b=p.lie(k,b) if p.lie and b else b; s.got['ask']+=len(enc(a)); s.got[k]+=len(b or b''); s.bud-=len(b or b'')*(k!='blk'); must(b or w,'late'); return b
    def serve(s,p,k,i,A=()):
        if k=='blk': b=s.bk[i].raw if i in s.bk else None; b and s.meter and s.send(p,s.meter); return b
        if k=='rel': x=s.own.get(i) or(s.told[p,i]<2 and(p in s.sub or p in s.lst) or not on('r.once')) and(s.pool.get(i) or s.gr.get(i,[0])[0]); x and s.told.update([(p,i)]); x and A!=s.S.hd and s.redo.add((p,i)); return x and x.wire()      # twice a tip at most; A is the tip that the ask names
        need('r.list',p in s.lst)
        if k=='lane':      # light releases that share no tag with the asker's template, half by age in ticks, half by band
            A=set(A); X=sorted((x for x in s.pool.values() if s.S.hd in A and not(x.k or x.w>3*U or s.net.now-x.t0<AGE or A&set(x.of[3]))),key=lambda x:G('ln',s.key,x.id)); o={}; r=0
            for h,Y in(2,sorted(X,key=lambda x:x.t0)),(1,sorted(X,key=lambda x:(-x.b,x.t0))):
                for x in Y:
                    if x.id not in o and r+x.w<=i//h: o[x.id]=1; r+=x.w
            return enc(sorted(o))
        L=s.bnd[p]=s.out if k=='have' or not on('r.bind') else s.bnd[p]; o=join(x for x,_ in L)      # the last template, as cut; what was shown is served
        if k=='have': return enc([s.S.hd,[f.wid for f in o.forms()],L and wlog(o.P,[x.tops for x,_ in L],o.idx()),[y and G('sl',y) for _,y in L]])
        T=[t for x,y in L if not y for t in x.tops]; return enc([[fwire(o.fs[w]) for w in i],[o.x[tuple(y)] for y in A[0]],[T[j].body for j in A[1]],[L[j][1] for j in A[2]]])
    # ---- pool entry and eviction
    def want(s,w,fee,T):      # the rivals it would oust, or None
        b=band(fee,w); O={s.tg[x] for x in T if x in s.tg}; c=int(w>3*U and on('r.two'))
        if(all(x.b<b for x in O) or not on('r.band')) and(fee>=sum(x.f.fee for x in O) or not on('r.sum')):
            if sum(v for(d,a),v in s.wb.items() if d==c and a>=b)<POOL(c): return O
            s.mark[b]=1
    def enter(s,x,O):
        [s.leave(y) for y in O]; s.pool[x.id]=x; s.tg.update((t,x) for t in x.of[3]); B=s.bd[x.c]; B.setdefault(x.b,{})[x.id]=x; s.wb[x.c,x.b]+=x.w; s.gr.pop(x.id,0); s.E[x.b]+=x.w; s.n['in']+=x.f.C; s.n['repl']+=bool(O)
        while 1:
            y=next(reversed(B[min(B)].values()))      # the newest of the lowest band
            if sum(v for(d,a),v in s.wb.items() if d==x.c)-y.w<POOL(x.c): break
            s.leave(y); s.mark[y.b]=1; s.n['trim']+=1
        holds(x.id in s.pool,'entry'); s.offer([x],s.sub)
    def leave(s,x,t=0):      # served 14 s more; mined ones KEEP blocks
        del s.pool[x.id]; B=s.bd[x.c]; del B[x.b][x.id]; B[x.b] or B.pop(x.b); s.wb[x.c,x.b]-=x.w; [s.tg.pop(y) for y in set(x.of[3])]; s.gr[x.id]=x,s.net.now+TICK+DUE[1],t
    def owed(s,j): a=sum(1/(1+4**i/10) for i in range(j,40)); F=(Wt()-WS())*PRC*(1+4**j/10); return F if any(b>=j for b in s.mark) else min(F,PRC*sum(v for b,v in s.E.items() if b>=j)/a)      # fees that a template holds at bands >= j
    def test(s,k,raw,big=0):      # the block and form checks on own tables; a seal as a block of one list
        if k: o,y=rseal(raw); (f,)=o.forms(); need('r.dead',not any(type(z_) is tuple and z_[0]=='D' for n in nds(o) for z_ in n.s)); x=o,y
        else: x=rrel(raw); f=x.f
        i=It(k,f,k and use(s.S,[x]),x,s.net.now//TICK*TICK); need('r.size',i.w<=Wt() if big else i.w<=WS() and ntag(f)<=32); need('r.tip',i.b>=0)
        if k: need('r.lone',not trial(s.S,[x])); nds(o) and drop(o.P,items(o.P,[o.tops],(),o.ct(s.S))[0])
        else: native(s.S,[f]); must(all(c.ok() for c in x.fill(s.S)),'body')
        i.an=s.at(f.l); return i
    at=lambda s,l:l>T0 and s.ch[l-1-T0].hd
    # ---- offers and relay
    def offer(s,X,to):
        for p in [p for p in to if p not in s.ban]:
            Y=[]
            for x in X:
                if(x.id in s.own or s.told[p,x.id]<=((p,x.id) in s.redo)) and(x.k or p.fat) and s.cnt[p,1]+68<=NOFF[p in s.sub]: s.cnt[p,1]+=4+len(x.of[3]); Y.append(x.of)
            Y and s.net.q.append((s,p,('o',s.S.hd,Y),s.net.now))
    def tick(s,tp=0):
        now=s.net.now; tp or s.cnt.clear(); s.of={p:{i:y for i,y in q.items() if y[6]+TICK>=now} for p,q in s.of.items()}; s.fr={p:t for p,t in s.fr.items() if t>now}; s.gr={i:y for i,y in s.gr.items() if y[1]>now or y[2]>s.S.t or not on('r.grace')}
        for p,(x,t) in list(s.park.items()):      # parked: while its link repeats it and no rival is pooled
            if s.want(*x.of[1:4])==set() and s.busy().isdisjoint(x.of[3]): s.enter(x,())
            if t+TICK<now or any(y in s.tg for y in x.of[3]): del s.park[p]
            else: s.gr[x.id]=x,now+TICK+DUE[1],0
        s.offer(s.own.values(),s.cho); on('r.again') and s.offer(sorted({*s.pool.values(),*(x for x,_ in s.park.values())},key=lambda x:-x.b),s.sub)
    def on_o(s,p,hd,L):
        c=p in s.cho; n=1+max(len(enc(L))//32,sum(4+len(y[3]) for y in L)); s.cnt[p]+=n; c and s.wire(p,12*n); need('r.ids',s.cnt[p]<=3*NOFF[c])
        if hd!=s.S.hd or p in s.ref or p not in s.pe and s.full(p): return
        for i,w,fee,T,g in L:
            must(len(i)==33 and i[0]<2 and 0<w and 0<g and T and all(len(t)==12 for t in T)); need('r.offer',len(T)<=64 and g<17 and max(U*len(T)//4,U*g)<=w<=WS() and band(fee,w)>=0); x=not c and i not in s.pool and on('r.park') and s.gr.get(i,[0])[0]; must(not x or x.of==[i,w,fee,T,g],'offer')
            if x and not(on('r.echo') and any(x is y for y,_ in s.park.values())): k=s.cnt[p,3]*on('r.echo'); s.cnt[p,3]=1; x=not k and x.an==s.at(x.f.l) and not any(t in s.tg for t in T) and fits(s.S,x.f) and x      # parks are tested at each tip; others once a link and tick
            if x: s.park[p]=x,s.net.now
            elif(s.fat or i[0]) and i not in s.pool and(p,i) not in s.ref: q=s.of.setdefault(p,{}); q[i]=-band(fee,w),i,w,fee,T,g,s.net.now,q[i][7] if i in q else s.net.now
    busy=lambda s,c=0:{t for a in s.op if a[1] in s.cho or not(c or on('r.lock')) for t in a[2][4]}
    def pump(s):      # three bytes in four to chosen peers, by band, one open ask a tag; one to strangers, by turns
        now=s.net.now; n=0; bz=s.busy; B=body(s.S); sz=lambda y:y[2]+B*y[5]
        for c in 1,0:      # a stranger's answer waits for chosen peers' on its tags
            busy=bz(1)
            for a in [a for a in s.op if a[0]<=now and(a[1] in s.cho)==c and(c or not a[3] or busy.isdisjoint(a[2][4]) or not on('r.yield'))]:
                if a in s.op: s.op.remove(a); n+=1; s.take(*a[1:]) if a[3] else s.kick(a[1],'late')
        if s.bud<=0 or not s.of: return n
        Q={p:sorted(q.values(),key=lambda y:(-y[0],-y[7])) for p,q in s.of.items()}; busy=bz(); win=collections.Counter(); [win.update({a[1]:sz(a[2])}) for a in s.op]
        def head(p):
            q=Q[p]
            while q:
                y=q[-1]
                if y[6]+TICK<now or y[1] in s.pool or s.want(*y[2:5]) is None and(p in s.cho or s.cnt[p,2] or any(t in s.tg for t in y[4]) or not on('r.park')): del s.of[p][y[1]]
                elif busy.isdisjoint(y[4]): return y
                q.pop()
        while s.bud>0:
            H=[{p:y for p in Q if p in s.of and(p in s.cho or not on('r.turn'))!=t for y in [head(p)] if y and(not win[p] or win[p]+sz(y)<=2*min(p.gk,s.gk)*(1-t))} for t in(0,1)]
            if not any(H): break
            t=bool(H[1]) and(not H[0] or 3*s.by[1]<=s.by[0] or not on('r.share')); h=H[t]; p=min(h,key=lambda p:(-(-(s.by[p]+sz(h[p]))//(3*B+3*U)) if t else h[p][0]*on('r.order'),h[p][7])); y=Q[p].pop(); del s.of[p][y[1]]; s.cnt[p,2]|=s.want(*y[2:5]) is None; t or s.ref.add((p,y[1]))
            b=s.get(p,'rel',y[1],s.S.hd,w=1) or b''; n+=1
            if len(b)>sz(y)+64 and on('r.read'): s.bud+=len(b)-sz(y); s.by[t]+=sz(y)*all(H); s.kick(p,'long'); busy=bz(); continue
            e=(y[1][0] or PAD)*(B-2000)*y[5]*bool(b); z_=sz(y)*(not b); s.bud-=e+z_; s.by[t]+=(len(b)+e+z_)*all(H); s.by[p]+=sz(y); e*=1-y[1][0]; s.got['rel']+=e
            if b and not p.hk: s.take(p,y,b,s.S.hd); continue
            e,d=b and s.wire(p,len(b)+e),now+DUE[p in s.cho]; s.op.append((e,p,y,b,s.S.hd) if b and e<=d else(d,p,y,b'',0)); busy=bz(); win[p]+=sz(y)
        s.of={p:q for p,q in s.of.items() if q}; return n
    @safe
    def take(s,p,y,b,hd):
        must(y[1] not in s.pool or s.pool[y[1]].of==list(y[1:6]) or not on('r.same'),'offer')
        if y[1] in s.pool or hd!=s.S.hd and on('r.cross') and not fits(s.S,rseal(b)[0].forms()[0] if y[1][0] else rwire(Rd(b))) or hd not in[q.hd for q in s.ch[-2:]]+[s.S.hd]: return      # a tip came between: no ban for what it voids
        need('r.w',len(b)<=y[2]+64+y[5]*(1-y[1][0])*body(s.S)); x=s.test(y[1][0],b); must(x.of==list(y[1:6]),'offer'); x.x=p.pool[x.id].x if x.id in p.pool and not(p.lie or x.k) else x.x; O=s.want(*y[2:5])
        if O is not None: s.enter(x,O)
        elif on('r.park') and p not in s.cho and not any(t in s.tg for t in y[4]): s.park[p]=x,s.net.now; s.gr[x.id]=x,s.net.now+TICK+DUE[1],0; s.n['parked']+=1; s.offer([x],s.sub)
        else: s.n['lost']+=x.f.C
    def pay(s,raw,k=0): x=rseal(raw) if k else rrel(raw); x=It(k,x[0].forms()[0] if k else x.f,k and use(s.S,[x]),x,0); s.own[x.id]=x; s.offer([x],s.cho); return x      # a host offers its own items to the nodes it dials, at each tip and tick
    def submit(s,raw,k=0,hk=0):      # a host on a new link, one offer; hk = 0 (scripts): its answer takes no time
        u=Node(Net(),s.name,1,2); u.S,u.hk=s.S,hk
        try: x=u.pay(raw,k)
        except Exception: return False
        s.hear(u,('o',s.S.hd,[x.of])); s.pump(); return x.id in s.pool
    def give(s,raw):      # the miner's own choice: never pooled, never relayed
        try: s.hand.append(s.test(0,raw,1)); return True
        except Exception: return False
    # ---- chain
    def on_b(s,p,hd,t):
        if t<s.S.t or(p,hd) in s.ref: return
        new=[]; at={b.hd:b.t+1 for b in s.ch[-DL-1:]}; at.update({Z32:T0} if len(s.ch)<=DL else {}); s.ref.add((p,hd))
        while hd not in at:
            b=s.bk.get(hd) or Blk(s.get(p,'blk',hd)); must(b.hd==hd,'body'); need('r.high',b.t==t-len(new))
            if b.t<s.hi-DL: s.n['no depth']+=1; raise Bad('late')
            new.append(b); hd=b.prev
        s.move(at[hd],[b.raw for b in new[::-1]])
    def move(s,t,raws):
        def back(t):
            o=s.ch[t-T0:]; del s.ch[t-T0:]
            if type(s.S) is Full: s.S=s.S.upto(t) if o else s.S
            else: [s.S.undo() for _ in o]
            return o
        def add(r): b=s.S.add(r); s.ch.append(b); s.bk[b.hd]=b
        lost=back(t); bad=0
        try: [add(r) for r in raws]
        except Exception:      # a true prefix that is longer stays
            bad=1
            if s.S.t<=t+len(lost) or not on('r.prefix'): back(t); [add(b.raw) for b in lost]; raise Bad('body')
        s.hi=max(s.hi,s.S.t); s.n['reorg %d'%len(lost)]+=bool(lost); s.say('b',s.S.hd,s.S.t-1); s.tip(t,lost); must(not bad,'body')
    def tip(s,t,lost):      # a new tip; an anchor above the fork point is another anchor
        s.fresh(); no=lambda f:f.l>t or not(fits if lost and on('r.anew') else still)(s.S,f); m={f.wid for b in s.ch[t-T0:] for f in b.fs}; [s.leave(x,(s.S.t+KEEP)*(x.f.wid in m)) for x in list(s.pool.values()) if no(x.f)]
        for x in sorted((y[0] for y in s.gr.values() if(y[2] or on('r.back')) and not no(y[0].f) and(y[0].an==s.at(y[0].f.l) and fits(s.S,y[0].f) or not on('r.stale'))),key=lambda x:-x.b):
            O=s.want(*x.of[1:4])
            if O is not None: s.enter(x,O); s.n['back']+=1
        s.E.clear(); s.park={p:y for p,y in s.park.items() if not no(y[0].f)}; s.own,s.hand,s.ln={i:x for i,x in s.own.items() if not no(x.f)},[x for x in s.hand if not no(x.f)],{}; s.put((s.shut,s.out),no); s.pul={p:cut(L,no) for p,L in s.pul.items()}; lost and s.kn.clear(); s.tick(1)
    again=lambda s:(s.say('b',s.S.hd,s.S.t-1),s.tick(1))
    # ---- templates, pulls and lanes
    def tops(s):      # own trees, cut to pooled releases; kept while they weigh what their forms weigh
        A={x.f.wid for x in s.pool.values() if not x.k}; s.top=[o for o in(only(o,A) for o in s.top) if o.tops and(lambda u:weigh(u)==u[0] or not on('r.tight'))(use(s.S,[(o,None)]))]; return s.top
    def grow(s,X,k=99):      # trees on pooled releases in the order given, one band and W / 8 at most; kept
        R=[[]]; o=[]
        for x in X:
            if R[-1] and(R[-1][0].b!=x.b or sum(y.w for y in R[-1])+x.w>Wt()//8): R.append([])
            R[-1].append(x)
        for r in [r for r in R if grp(x.f for x in r)>=s.least and(k>1 or sum(x.w for x in r)>Wt()//16)][:k]: o.append(merge(s.S,join(x.x for x in sorted(r,key=lambda x:x.id)))); s.top.append(o[-1]); s.n['merged']+=1
        return o
    def merge(s): A={w for o in s.tops()+[o for o,_ in s.shut] for w in o.fs}; return s.grow(sorted((x for x in s.pool.values() if not(isQ(s.S.t) or x.k or x.f.wid in A)),key=lambda x:(-x.b,G('own',s.key,s.S.hd,x.f.wid))),1)      # idle: one tree ahead, over W / 16
    def up(s,o):
        o.tops.sort(key=wt)
        try: return merge(s.S,o)
        except Bad: s.n['no join']+=1; need('x',on('r.join')); return o      # no type admits them all: they stay tops
    def pick(s,keep,quick=0):      # greedy by band, then what is closed, then a secret coin; an item is taken if it fits all six rooms
        T=[o for o in(only(o,{w for w,f in o.fs.items() if keep(f)}) for o in s.tops()) if o.tops] if s.mode=='merge' else []; A={w for o in T for w in o.fs}; cl={w:j for j,(o,_) in enumerate(s.shut) for w in o.fs}; r=own()[:6 if on('r.w') else 1]; o=[]; us=set()
        I=[(x.b,x.u,x,x.f.wid) for x in[*s.pool.values(),*(x for x in s.hand if not any(t in s.tg for t in x.of[3]))] if keep(x.f) and x.f.wid not in A]+[(bf(y.forms()[0]),(lambda u:u[:3]+[0]+u[4:])(use(s.S,[(y,None)])),y,min(y.fs)) for y in T]      # own trees are joined: no slow place
        for y in sorted(I,key=lambda y:(-y[0],min(cl.get(y[3],99)//64+bool(cl.get(y[3],1)),2),G('own',s.key,s.S.hd,y[3]) if on('r.coin') else y[3])):
            g=y[2].of[3] if type(y[2]) is It else()
            e=quick and g and not y[2].k and y[1][0]
            if all(a<=b for a,b in zip(y[1],r)) and us.isdisjoint(g) and(not e or e<quick): quick-=e or 0; r=[b-a for a,b in zip(y[1],r)]; o.append(y); us.update(g)
        return o
    def fatt(s,keep,quick=0):      # quick, the first template at a tip: one list; trees and W / 8 of bare releases
        m1=s.mode=='merge' and not isQ(s.S.t); y=s.pick(keep or bool,quick*m1*Wt()//8); F=collections.Counter(); m=max([WS()]+[Wt()//8]*bool(s.top)); g={w for _,_,x,_ in y for w in([x.f.wid] if type(x) is It else x.fs)}
        for b,_,x,_ in y: F[b]+=x.f.fee if type(x) is It else fees(x)
        for j in()if keep or quick else range(12): v=sum(F[b] for b in F if b>=j)+(m-WS())*PRC*(1+4**j/10)+1; holds(v>=s.owed(j),'Keep'); holds(v>=(Wt()-WS())*PRC*(1+4**j/10) or all(x.f.wid in g for B in s.bd for x in B.get(j,{}).values()),'Full')      # the fee bound, at each template
        if s.same(g): return
        T=[x for _,_,x,_ in y if type(x) is Obj]; l=[x for _,_,x,_ in y if type(x) is It and not x.k]; T+=s.grow(x for x in l if x.id in s.pool and m1); A={w for o in T for w in o.fs}; l={x.f.wid:x.x for x in l if x.f.wid not in A}; o=join(l[f.wid] for f in order(x.f for x in l.values()))
        if s.mode!='direct' and not isQ(s.S.t) and len(o.tops)+2*len(T)>FEW: o=s.up(o) if len(o.tops)>3 else o; L,A=[s.up(join(T+[o]))],[]
        else:      # lists by groups, cut at ends of pooled forms; long rings take several; a closed first list stays while two lists are needed and do
            c=lcap(brat(s.S.t)[1])-15 if on('r.split') else 1<<30; A=[x for x in s.shut[:1] if set(x[0].fs)<set(l) and c<len(o.tops)<=c+len(x[0].tops) and whole(x[0])]; t=[a for a in o.tops if not A or a[0] not in A[0][0].fs]; n=len(t); k=-(-n//c)
            if quick and k>1 and on('r.first'):      # the first list: by band and the secret order
                Z,m=set(),0
                for x in sorted(l.values(),key=lambda x:(-bf(x.f),G('own',s.key,s.S.hd,x.f.wid))):
                    if m<n//k: Z.add(x.f.wid); m+=x.f.C
                t.sort(key=lambda a:a[0] not in Z); n,k=m,1
            e=[j+-t[j][1]%(o.fs[t[j][0]].C if o.fs[t[j][0]].C<17 else 1) for j in(j*n//k for j in range(k))]+[n]; L=[Obj({a[0]:o.fs[a[0]] for a in t[i:j]},t[i:j],{a:o.x[a] for a in t[i:j]}) for i,j in zip(e,e[1:]) if i<j]; L=L[:1] if quick and L and whole(L[0]) else L
        return A+[(x,None) for x in L]+srt(x.x for _,_,x,_ in y if type(x) is It and x.k)
    @safe
    def pull(s,p):      # a chosen peer's template, valid as a whole at this tip or a ban; never pooled, never passed on as it came
        S,kn=s.S,s.kn; hd,W,g,H=dec(s.get(p,'have',0))[0]
        if hd!=S.hd or not W or kn.get(p,[0])[0]==(hd,g,W,H): return
        must(len(W)<=Wt()//U and len(g)<=Wt(),'long'); new=[w for w in W if w not in kn]; b=s.get(p,'cov',new,[[]]*3); must(len(b)<=lg.BCAP,'long'); F={w:kn[w][0] for w in W if w in kn}; F.update((f.wid,f) for f in(rwire(Rd(x)) for x in dec(b)[0][0])); F=[F[w] for w in W]; need('r.alone',all(still(S,f) for f in F)); c=native(S,F).ct; P=lib(F[0].br); r=Rd(g); T,mv=rlog(P,r,list(c)); r.end(); must(not mv and len(H)==len(T))
        L=[Obj({},t,{}) for t in T]; U_=[t for x,y in zip(T,H) if not y for t in x]; must(len(U_)<=16 and all(type(t) is Nd for t in U_),'tops')
        for o in L: o.fs={k[0]:c[k].f for k in o.keys()}
        must(within([use(S,[(o,y and b'.') for o,y in zip(L,H)])]),'caps'); I,_=items(P,T,(),c)
        try:
            q=[i[1] for l,y in zip(I,H) if not y for i in l if i[0]>1]; a=[k for t in U_ for k in t.live()],[P.rname(x) for x in q],[y and G('sk',y,P.sst(l,0)) for l,y in zip(I,H)]; A=[[j for j,k in enumerate(x) if k and k not in kn] for x in a]; b=s.get(p,'cov',[],[[a[0][j] for j in A[0]],*A[1:]]); must(len(b)<=2*lg.BCAP,'long'); v=dec(b)[0][1:]; must(list(map(len,v))==list(map(len,A)))
            must(all(P.open(c[a[0][j]],x) for j,x in zip(A[0],v[0])) and all(P.ncheck(q[j],x) for j,x in zip(A[1],v[1])) and all(G('sl',x)==H[j] and P.verify(I[j],sctx(P,0,0),x) for j,x in zip(A[2],v[2])),'body')
        finally: drop(P,I)
        for x,y,z_ in zip(a,A,v): kn.update((x[j],[w]) for j,w in zip(y,z_))
        for t,k in zip(U_,a[1]): t.body=kn[k][0]
        L=[(o,k and kn[k][0]) for o,k in zip(L,a[2])]; [o.x.update((k,kn[k][0]) for k in o.keys()) for o,y in L if not y]; must(within([use(S,L)]),'caps'); kn.update((f.wid,[f]) for f in F); kn[p]=(hd,g,W,H),S.t,[p,*W,*a[0],*a[1],*filter(None,a[2])]; s.pul[p]=L; s.kn={k:kn[k] for q in s.pul if q in kn for k in kn[q][2]}; s.n['pulled']+=1
    @safe
    def ask_lane(s,p,r,us):
        o=[]; W=dec(s.get(p,'lane',r,[s.S.hd,*sorted(us)]))[0]; must(len(W)<=r//U); us=set(us)
        for i in W: x=s.ln[i]=s.ln.get(i) or s.test(0,s.get(p,'rel',i,s.S.hd)); r-=x.w; must(x.id==i and x.w<=3*U and r>=0 and us.isdisjoint(x.of[3]),'lane'); us.update(x.of[3]); o.append(x.x)
        return o
    def thin(s,keep,quick=0):      # one template a chosen peer, that peer first; the one with most fees; then the lane
        R=[p for p in s.src[:8] if s.net.up(s,p) and p not in s.ban|s.ref]; [s.pull(p) for p in R]; C=sorted((cut(L,lambda f:keep and not keep(f)) for L in s.pul.values()),key=lambda L:-sum_(L)); X=[[x.x] for _,_,x,_ in s.pick(keep or bool)]; best=-1,
        for i in range(len(C) or 1) if on('r.best') else [0]:
            L,Us,us,N,Rs=[],[],set(),set(),[]
            for c in(C[i:i+1]+C[:i]+C[i+1:]+X)[::1 if on('r.best') else -1]:
                A={k[0] for o,_ in c for n in nds(o) if q1(n) in N and on('r.twin') for k in n.live()}; c=cut(c,lambda f:f.wid in A or not us.isdisjoint(tg(f))); u=c and use(s.S,c); v=c and rest(s.S,c,u); m=[0,sum(40*len(nds(o))+2*len(o.keys()) for o,_ in L+c)*bool(L)*on('r.hop'),0,0,0,0]      # what the joint log may add
                if c and within(Us+[u,m]) and(ntop(L+c)<=16 or not on('r.tops')) and(paid(Rs+[v,m]) or not on('r.paid')): L+=c; Rs.append(v); Us.append(u); us.update(t for o,_ in c for f in o.fs.values() for t in tg(f)); N.update(q1(n) for o,_ in c for n in nds(o))
            best=max(best,(sum_(L),-i,L,us))
        _,_,L,us=best; l={}; R=[p for p in R if p.fat and p not in s.ban|s.ref]*s.lane
        for p in R: y=s.ask_lane(p,K_['lane']//len(R),us) or(); l.update((r.f.wid,r) for r in y if not keep or keep(r.f)); us.update(t for r in y for t in tg(r.f))
        if s.same({*l,*(w for o,_ in L for w in o.fs)}): return
        o=join(x for x,y in L if not y); j=s.mode and len(o.tops)>1 and[(s.up(o),None)]+[x for x in L if x[1]]; u=j and use(s.S,j); o=j[0][0] if j and(within([u]) and paid([rest(s.S,j,u)]) or not on('r.paid')) else o; o.tops.sort(key=wt); s.pre=[(o,None)]+srt(x for x in L if x[1]); o=join([o]+[l[f.wid] for f in order(r.f for r in l.values())]); s.n['lane']+=len(l); return [(o,None)]*bool(o.tops)+srt(x for x in L if x[1])
    same=lambda s,g:g and g=={w for o,_ in s.shut for w in o.fs}      # nothing new to close
    def make(s,keep=None,sl=1,quick=0):      # (closed lists, what is served); sl = 0: a merger
        L=(s.fatt if s.fat else s.thin)(keep,quick)
        if L is None: return s.shut,s.out
        Z_=closer(s.S,L) if sl else L; return Z_*sl,cut([x if all(type(t) is Nd for t in x[0].tops) else y for x,y in zip(L,Z_)] if s.fat else s.pre,lambda f:0,1)      # thin: less its lane
    def put(s,y,no=lambda f:0): s.shut,L=cut(y[0],no),cut(y[1],no); s.out=L if L and within([use(s.S,L)]) and ntop(L)<=16 else []      # what would earn a ban is not served
    def cur(s,mint=(),to=None):      # what it mines on: the closed lists that still apply, and lone seals
        L=list(s.shut); Us=[use(s.S,L)] if L else []; us={t for o,_ in L for f in o.fs.values() for t in tg(f)}
        for x in sorted((x for x in s.pool.values() if x.k and us.isdisjoint(x.of[3])),key=lambda x:(-x.b,x.id)):
            u=use(s.S,[x.x])
            if within(Us+[u]): Us.append(u); L.append(x.x)
        return mine(s.S,srt(L),mint,to)
    def build(s,keep=None,mint=(),to=None,quick=0):      # built, closed, tested; what fails is tried again on half, by the coin
        must(len(cbb([],mint))<=90000,'coinbase')
        for d in range(14):
            try: y=s.make(keep if d<1 else lambda f:(not keep or keep(f)) and d<13 and num(G('hf',s.key,s.S.hd,d,f.wid))%2**d<1,1,quick); e='' if y[0] is s.shut else trial(s.S,y[0],mint,to)
            except Bad as x: e=str(x)
            holds(not e,'Fit '+e)
            if not e: return y
            need(e,on('r.half')); s.n['halved']+=1
    def block(s,keep=None,mint=(),to=None): s.put(s.build(keep,mint,to)); return mine(s.S,s.shut,mint,to)
    def found(s,**k): s.move(s.S.t,[s.block(**k)]); s.net.run(); return s.ch[-1]
srt=lambda L:sorted(L,key=lambda x:[(-bf(f),w) for w,f in x[0].fs.items() if len(x[0].fs)<2 and f.C<17 and on('r.slo')])      # lists of one form last, by band and wid
whole=lambda o:len(o.keys())==grp(o.fs.values()); ntop=lambda L:sum(len(x.tops) for x,q in L if not q)
sum_=lambda L:sum({w:f.fee for o,_ in L for w,f in o.fs.items()}.values())
def cut(L,no,bare_=0):      # trees are cut; a sealed list falls whole, and takes its rings along
    A={w for o,y in L for w,f in o.fs.items() if no(f) or bare_ and not y and not all(type(t) is Nd for t in o.tops)}; n=-1
    while n<len(A): n=len(A); [A.update(o.fs) for o,y in L if y and not A.isdisjoint(o.fs)]
    return [x for x in((o if A.isdisjoint(o.fs) else o.cut(lambda f:f.wid in A),y) for o,y in L) if x[0].tops]
def closer(S,L):
    if all(y for _,y in L): return L
    o=join(x for x,_ in L); I,_=items(o.P,[x.tops for x,_ in L],(),o.ct(S))
    try: L=[(x,y or o.P.close(I[j],sctx(o.P,S.t,j))) for j,(x,y) in enumerate(L)]; must(all(y for _,y in L),'close'); return L
    finally: drop(o.P,I)
def rest(S,c,u):      # the use of a cover less its lone seals that pay as items; False if a form is under band 0
    R=[x for x in c if not(x[1] and len(x[0].fs)<2 and whole(x[0]) and band(fees(x[0]),weigh(use(S,[x]) if c[1:] else u))>=0)]; return all(bf(f)>=0 for o,_ in R for f in o.fs.values()) and(u if len(R)==len(c) else use(S,R) if R else[0]*6)
paid=lambda V:all(V) and all(weigh([sum(x)+b-d for *x,b,d in zip(*Y,own(),far_())])<=sum(v[0] for v in Y) for Y in([V] if on('r.slack') else[[v] for v in V]))      # less ONE gap, the set weighs what its forms weigh
