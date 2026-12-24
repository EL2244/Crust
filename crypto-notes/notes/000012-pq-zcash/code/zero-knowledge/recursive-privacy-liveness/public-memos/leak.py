# The leak theorem with public memos. One honest program runs on values (Real) and on terms (Leak + Sim), on coupled coins.
# Faults: outputs or records differ, an observer's recomputation differs, or Leak reads a secret value.
# Switches: byplace, lag, grind vary the plays; byacct, notok, ownorder, anyreq each weaken one clause of Leak or of the moves.
# Modes of authority: qu, sp, cy, eo; eo is the either-order option, whose tokens are made under the token key tk.
# Under lag one device refuses every plan; quietrun and nohost leave out key moves and the hostile member.
# Usage: python3 leak.py PLAYS
import random, sys, collections
M=(1<<64)-1; C=2
ROWS={1:('qu',2),2:('sp',1),3:('cy',4),4:('eo',4),5:('sp',2)}
def pub(r): return ((r*0x9E3779B97F4A7C15+1)&M)|1          # toy key map; honest keys are odd
def sign(r,m): return (pub(r)*3+m)&M
def ver(vk,m,s): return s==(vk*3+m)&M if vk&1 else (s==7 and m&1==0)   # even keys: accept 7 iff msg is even (legal: only correctness is asked)
class Fault(Exception): pass
class N:
    def __init__(s,t,a,dec): s.t,s.a,s.dec,s.kn,s.op,s.ix,s.v,s.sent=t,a,dec,False,False,None,None,False
class Coup:   # common coins; never read by Leak's logic
    def __init__(s,seed,rseed): s.R=random.Random(seed); s.Rr=random.Random(rseed); s.Rc=random.Random(seed+5); s.fresh={}; s.pt={}
    def word(s,dec=None): return (s.Rr if dec=='r' else s.Rc if dec=='c' else s.R).getrandbits(64)|(1<<40)
    def lazy(s,p): return s.fresh.setdefault(p,None) or s.fresh.__setitem__(p,s.word()) or s.fresh[p]
class Sim:
    def __init__(s,cp,mut): s.cp,s.T,s.sh,s.rec,s.mut=cp,{},[],set(),mut
    def H(s,p):
        if p not in s.T:
            x=s.cp.pt.get(p); s.T[p]=x.v if x and x.op and not x.dec and x.ix is None else s.cp.lazy(p)
        return s.T[p]
    def ev(s,r): return r[1] if r[0]=='w' else s.sh[r[1]] if r[0]=='s' else s.H((r[1],)+tuple(s.ev(x) for x in r[2]))
    def msg(s,m,draw=None):
        if m[0]=='new': s.sh.append(draw); return draw
        if m[0]=='newv': s.sh.append(m[1]); return m[1]
        if m[0]=='open':
            p=(m[2][1],)+tuple(s.ev(x) for x in m[2][2])
            if p in s.T and s.T[p]!=s.sh[m[1]]: raise Fault('point asked before it is programmed')
            s.T[p]=s.sh[m[1]]; return
        if m[0]=='rec':
            if not(m[1]=='tok' and 'notok' in s.mut): s.rec.add((m[1],)+tuple(s.ev(x) for x in m[2]))
            return
        return s.ev(m)
class Real:
    def __init__(s,cp): s.cp,s.T,s.rec,s.calls,s.at=cp,{},set(),{},{}
    def H(s,p):
        if p not in s.T: x=s.cp.pt.get(p); s.T[p]=x.v if x else s.cp.lazy(p)
        return s.T[p]
    def h(s,t,*a,dec=None): v=s.H((t,)+a); s.calls[(t,)+a]=v; return v
    def atom(s,n): return s.at[n]
    def eq(s,a,b): return a==b
    def dec(s,x,who=None): return x
    def val(s,x): return x
    def show(s,l): return list(l)
    def put(s,k,*a): s.rec.add((k,)+a)
    def has(s,k,*a): return (k,)+a in s.rec
class Leak:
    def __init__(s,cp,sim,real,mut): s.cp,s.S,s.real,s.mut,s.tb,s.all,s.at,s.log,s.own=cp,sim,real,mut,{},[],{},[],{}
    def nrm(s,a): return (a.v if a.kn else a) if isinstance(a,N) else a
    def atom(s,n):
        if n not in s.at: x=s.at[n]=N(None,(),None); x.v=s.real.at[n]=s.cp.word(); s.all.append(x)
        return s.at[n]
    def key(s,t,a): return (t,)+tuple(id(y) if isinstance(y,N) else ('w',y) for y in map(s.nrm,a))
    def h(s,t,*a,dec=None):
        k=s.key(t,a)
        if k in s.tb: return s.tb[k]
        x=s.tb[k]=N(t,a,dec); s.all.append(x); p=(t,)+tuple(y.v if isinstance(y,N) else y for y in a)
        if all(not isinstance(s.nrm(y),N) for y in a): x.op=x.kn=True; x.v=s.S.H(p)
        else:
            if p in s.cp.pt or p in s.S.T: raise Fault('shared point '+t)
            x.v=s.cp.word(dec); s.cp.pt[p]=x
        return x
    def eq(s,a,b): a,b=s.nrm(a),s.nrm(b); return a is b if isinstance(a,N) or isinstance(b,N) else a==b
    def dec(s,x,who=None):
        if not(x.dec or x.kn): raise Fault('decode opaque')
        if 'ownorder' in s.mut and x.dec=='r' and who=='sort' and (not x.kn or id(x) in s.own): return s.own.setdefault(id(x),s.cp.word())
        if 'byacct' in s.mut and x.dec=='c':
            f=s.own.setdefault(id(x),who); return x.v if f==who else s.own.setdefault((id(x),who),s.cp.word())
        return x.v
    def val(s,x):
        if isinstance(s.nrm(x),N): raise Fault('reads secret '+str(x.t))
        return s.nrm(x)
    def rcp(s,x,top=False):
        if not isinstance(x,N): return ('w',x)
        if x.ix is not None and not top: return ('s',x.ix)
        if not x.op: raise Fault('no recipe '+str(x.t))
        return ('h',x.t,[s.rcp(y) for y in x.a])
    def send(s,m,d=None): s.log.append(m); return s.S.msg(m,d)
    def show(s,l):
        new=[x for x in l if isinstance(x,N) and not x.kn]; K=set(id(x) for x in new); op=[]; ch=True
        while ch:
            ch=False
            for x in s.all:
                if x.t and not x.op and all(not isinstance(y,N) or y.kn or id(y) in K for y in x.a): x.op=True; K.add(id(x)); op.append(x); ch=True
        for x in new+[y for y in op if y.dec]:
            if x.ix is None and (not x.op or x.dec): x.ix=len(s.S.sh); s.send(('newv',x.v)) if x.dec else s.send(('new',),x.v)
        for x in op:
            if x.ix is not None: s.send(('open',x.ix,s.rcp(x,True)))
        for x in new+op: x.kn=True
        s.tb={}
        for x in s.all:
            if x.t:
                k=s.key(x.t,x.a)
                if k in s.tb and s.tb[k].v!=x.v: raise Fault('two nodes on one term')
                s.tb.setdefault(k,x)
        return [s.send(s.rcp(x)) for x in l]
    def put(s,k,*a): s.send(('rec',k,[s.rcp(x) for x in a]))
    def has(s,k,*a): return (k,)+tuple(s.val(x) for x in a) in s.S.rec
class O: pass
def tree(W,t,l,d): return 0 if not l else l[0] if d==0 else W.h(t,tree(W,t,l[:1<<d-1],d-1),tree(W,t,l[1<<d-1:],d-1))
class Hon:   # honest code
    def __init__(s,W,mut): s.W,s.mut,s.A,s.P,s.cor=W,mut,{},{},set()
    def keys(s,d,ty,lb):
        W=s.W; sd=W.atom(('seed',d)); s1=W.h('c1',sd); sk=W.h('acc',s1,ty,lb); ask=W.h('ask',W.h('c2',sd),ty,lb)
        return dict(d=d,s1=s1,sk=sk,r=W.h('key',sk,5,dec='r'),tk=W.h('tk',ask))
    def km(s,a): return [a.thr,a.hv]+[x for p in a.pl if p['r'] is not None for x in(p['r'],p['tk'])]+[a.kr,a.avk]
    def name(s,i,lb,thr,mem,lz):
        W=s.W; a=O(); ty=int(len(mem)>1); pl=[s.keys(m,ty,lb) if isinstance(m,int) else dict(d=None,r=None,vk=m[0],tk=m[1],part=m[2]) for m in mem]
        loud=any(p['d'] is None or p['d'] in s.cor for p in pl); out=W.show([x for p in pl if p['r'] is not None for x in(p['r'],p['tk'])]) if loud else []
        for p in pl:
            if p['r'] is not None: p['vk']=pub(W.dec(p['r']))
        pl.sort(key=lambda p:pub(W.dec(p['r'],'sort')) if p['r'] is not None else p['vk'])
        if len(set(p['vk'] for p in pl))<len(pl) or any(W.eq(p['tk'],q['tk']) for p in pl for q in pl if p is not q): return out+[0]
        lv=[W.h('lf',p['vk'],p['tk']) for p in pl]; a.kr=tree(W,'kr',lv,2); a.lv=lv
        if ty:
            for p in pl: p.setdefault('part',None); p['part']=p['part'] if p['d'] is None else W.h('part',p['s1'],lb,lz,thr,*lv)
            a.vr=W.h('vr',lb,lz,*[p['part'] for p in pl])
        else: a.vr=W.h('key',pl[0]['sk'],4)
        a.hv=W.h('hv',a.vr); a.thr,a.pl,a.ty=thr,pl,ty; a.avk=W.h('pol',thr,a.kr,a.hv); a.id=i
        for n,p in enumerate(pl):
            if p['d'] is not None: p['mac']=W.h('mac',W.h('mk0',p['s1']),a.avk,ty,lb,n,p['vk'])
        s.A[i]=a; return out+(W.show(s.km(a)+[a.vr]+[p['part'] for p in pl if ty]) if loud else [])+[1]
    def ad(s,i,k):
        W=s.W; a=s.A[i]; be=W.h('key',a.vr,1,k); nk=W.h('key',a.vr,2,k); ak=W.h('ak',a.avk,be); return be,nk,ak,W.h('pk',ak,W.h('nk',nk))
    def note(s,n):
        if n[0]=='w': return n[1:]
        P=s.P[n[1]]; return P.outs[n[2]] if n[0]=='o' else (P.pk,P.w-n[2],P.As[-1],P.rc)
    def cm(s,n): return s.W.h('cm',s.W.h('own',n[3],n[0]),n[2],n[1])
    def mk(s,i,k,n): b,nk,ak,pk=s.ad(i,k); return s.W.h('mk',nk,ak,n[3],n[2])
    def place(s,a,x): return x if isinstance(x,int) else [p['d'] for p in a.pl].index(x[1])
    def plan(s,pid,i,z,br,ins,pay,chg,idw,sg,link,lag):
        W=s.W; a=s.A[i]; md,lam=ROWS[br]; P=O(); ins=[(k,s.note(n)) for k,n in ins]; pay=[(s.ad(*p)[3] if isinstance(p,tuple) else p,v) for p,v in pay]
        sg=sorted(set(s.place(a,x) for x in sg)); n=len(ins)+len(pay); c=n//C; cms=[s.cm(x) for k,x in ins]
        if any(W.eq(x,y) for u,x in enumerate(cms) for y in cms[:u]) or any(not W.eq(x[0],s.ad(i,k)[3]) for k,x in ins) or not(ins or idw): return [0]
        if a.thr>lam*c or (md=='qu' and a.thr>lam) or any(a.pl[p]['d'] in lag for p in sg): return [0]
        P.wide=md=='sp' and a.thr>lam and bool(ins); bd=[sg[lam*j+lam-1] if P.wide and lam*j+lam-1<a.thr else 0 for j in range(c)]; P.lam=lam
        P.pk=s.ad(i,chg)[3]; P.w=1; vb=sum(x[1] for k,x in ins)-sum(v for p,v in pay)-1; link=int(link and not a.ty and bool(ins))
        rq=[br,idw,link,P.pk]+bd+[y for k,x in ins for y in(k,)+tuple(x)]+[y for p in pay for y in p]
        z=W.atom(('z',z[1])) if z[0]=='f' else z[1]; hk=W.h('key',a.vr,3); P.coins=[]
        def co(j,dec=None):
            x=W.h('co',hk,z,len(ins),*rq,j,dec=dec); dec!='c' and P.coins.append(x); return x
        od=sorted(range(n),key=lambda u:W.dec(co(u,'c'),i)); sig=W.dec(co(50,'c'),i)&255
        if ins: K=a
        else:
            K=O(); K.thr=1; K.pl=[dict(d='host',r=co(51,'r'),tk=W.h('tk',co(52)))]; K.pl[0]['vk']=pub(W.dec(K.pl[0]['r'])); K.hv=co(53)
            vkarg=K.pl[0]['vk']; K.kr=tree(W,'kr',[W.h('lf',vkarg,K.pl[0]['tk'])],2); K.avk=W.h('pol',1,K.kr,K.hv)
        P.tau=co(54); fs=min([u for u in range(n) if od[u]<len(ins)] or [0]); P.g=W.h('pub',idw) if idw else cms[od[fs]]; P.clr=0 if idw else fs//C
        rho=P.rho=W.h('rho',P.tau,P.g); P.rc=co(55); P.kx=W.h('own',P.rc,P.pk); P.outs=[None]*len(pay); P.cells=[]; P.As=[]
        for j in range(c):
            q=O(); q.acts=[]; q.be=[]; q.th=co(60+j); q.ze=W.h('spr',q.th,j,bd[j],lam) if P.wide else co(70+j); q.ga=W.h('rng',q.ze,0,c); al=[]; q.bd=bd[j]
            for u in range(j*C,j*C+C):
                t=co(80+u); x=od[u]
                if x<len(ins): k,nt=ins[x]; q.be.append(s.ad(i,k)[0]); q.acts.append(('s',nt,t,k)); al.append(W.h('sp',t,cms[x])); sig+=nt[1]
                else: sx=co(100+u); nt=(pay[x-len(ins)][0],pay[x-len(ins)][1],W.h('pad',rho,sx),co(120+u)); P.outs[x-len(ins)]=nt; q.be.append(co(140+u)); q.acts.append(('o',nt,t,sx)); al.append(W.h('out',t,s.cm(nt))); sig-=nt[1]
            sig=(sig-(vb if j==0 else 0)-(1 if j==c-1 else 0))&255; q.sig=sig; q.o=int(j<P.clr); q.ak=[W.h('ak',K.avk,b) for b in q.be]
            q.B=W.h('acts',*al,W.h('fee',P.kx,1,1) if j==c-1 else 0); q.rk=W.h('rk',q.ga,*q.ak); q.rest=W.h('link',q.B,rho,sig,q.o); P.As.append(W.h('cell',q.rk,q.rest)); P.cells.append(q)
        P.eff=[n,vb&255,idw,br]; P.tx=W.h('tx',*P.eff,*P.As); P.msg=W.h('msg',P.tx,0,c); P.s=[W.h('S',P.As[j],P.tx,j,P.As[j-1]) for j in range(c)]
        P.a,P.K,P.i,P.ins,P.md,P.br,P.c,P.link,P.req,P.hand=a,K,i,ins,md,br,c,link,False,{}; P.sg=sg if ins else [0]; P.dv=sg
        if md=='eo':
            P.e1=co(56); P.eta=W.h('eta',P.e1,P.As[0]); P.ot=W.h('ot',P.eta,a.pl[0]['tk']) if link else W.h('ot',co(57),W.h('tk',co(58))); P.cc=W.h('cc',P.ot,P.s[0],c,br)
        s.P[pid]=P; return [1]
    def bk(s,P,p): return s.W.h('ot',P.eta,P.K.pl[p]['tk'])
    def slots(s,P):
        W=s.W; ok=[]
        for p in P.sg:
            x=P.K.pl[p]
            if x['r'] is not None: ok.append(p)
            elif p in P.hand:
                if P.md=='eo': g=W.has('tok',W.h('ot',P.hand[p],x['tk']),P.s[0])
                elif 'anyreq' in s.mut and isinstance(W,Leak) and isinstance(W.nrm(P.msg),N): g=True
                else: g=ver(x['vk'],W.val(P.msg),P.hand[p])
                g and ok.append(p)
        return len(ok)>=P.K.thr and (not P.wide or all(ok[P.lam*j+P.lam-1]<=P.cells[j].bd<ok[P.lam*j+P.lam] for j in range(P.c) if P.lam*j+P.lam<P.K.thr)) and ok
    def request(s,pid,u):
        W=s.W; P=s.P[pid]; p=P.dv[u%len(P.dv)]; x=P.a.pl[p]; P.req=True
        l=s.km(P.a)+[p,P.K.avk,P.pk,P.rc,P.rho]+P.eff+P.As+([x['mac']] if x['r'] is not None else [])+([P.a.vr] if P.a.ty else [])
        for q in P.cells: l+=[q.ze,q.sig,q.o]+q.be+[y for t in q.acts for y in(int(t[0]=='s'),t[2])+tuple(t[1])]
        if P.md=='eo' and P.ins: l.append(P.e1)
        o=W.show(l)+W.show([W.h('nm',0,s.cm(n)) for k,n in P.ins])
        if P.ins and x['r'] is not None:
            if P.md=='eo': o+=W.show([s.bk(P,p)]); W.put('tok',s.bk(P,p),P.s[0])
            else: o.append(sign(W.val(x['r']),W.val(P.msg)))
        return o
    def hand(s,pid,w):
        P=s.P[pid]
        if not(P.req or 'anyreq' in s.mut): return [0]
        for p in P.sg:
            if P.K.pl[p]['r'] is None: P.hand[p]=w
        return [1]
    def nf(s,i,k,n,f): return s.W.h('nf',s.mk(i,k,n),f)
    def credit(s,i,k,n,ch): W=s.W; n=s.note(n) if isinstance(n[0],str) else n; return [int(W.eq(n[0],s.ad(i,k)[3]) and any(W.eq(s.cm(n),x) for x in ch.lv) and not any(W.eq(s.nf(i,k,n,f),x) for f,x in ch.t0))]
    def release(s,pid,ch,e,fee):
        W=s.W; P=s.P[pid]
        if not all(s.credit(P.i,k,n,ch)[0] for k,n in P.ins) or any(W.eq(s.nf(P.i,k,n,f),x) for k,n in P.ins for f,x in ch.F if f<e) or not s.slots(P): return [0]
        pr=[[y for t in q.acts for y in((s.nf(P.i,t[3],t[1],e),s.nf(P.i,t[3],t[1],e+1)) if t[0]=='s' else(s.cm(t[1]),t[1][2]))] for q in P.cells]; cx=s.cm((P.pk,1-fee,P.As[-1],P.rc))
        o=W.show(P.eff+[e,fee,cx]+P.As+sum(pr,[])+([P.ot] if P.md=='eo' else [])); d=0
        for j in range(P.c): d=W.h('jn',d,W.h('jn',W.h('V',e,P.As[j-1],P.As[j],*pr[j],*([fee,cx] if j==P.c-1 else [])),W.h('dl',P.As[j],P.cc) if P.md=='eo' else P.s[j]))
        W.put('root',P.br,W.h('it',d,ch.an)); P.md=='eo' and W.put('tok',P.ot,P.s[0]); return [1]+o
    def job(s,pid,j):
        W=s.W; P=s.P[pid]; j%=P.c; q,r=P.cells[j],P.cells[j-1]; l=[P.As[j],P.As[j-1],r.rk,r.B,r.sig,r.o,q.ga,P.rho,q.o]+q.ak+([P.tau,P.g] if j==P.clr else [])+([P.kx] if j==P.c-1 else [])
        for t in q.acts: l+=[1,t[1][1],t[2],s.ad(P.i,t[3])[1],t[1][2],t[1][3]] if t[0]=='s' else [0,t[1][1],t[2],W.h('own',t[1][3],t[1][0]),t[3],t[1][2],s.cm(t[1])]
        return W.show(l)
    def jobs(s,pid,j):
        W=s.W; P=s.P[pid]; j%=P.c; q,r=P.cells[j],P.cells[j-1]; ok=s.slots(P)
        if not ok: return [0]
        l=s.km(P.K)+ok+[P.As[j],q.rest]+q.be
        if P.md=='eo':
            o=W.show(l+[P.cc,P.ot,P.s[0],q.ze,P.eta]); hs=[p for p in ok if P.K.pl[p]['r'] is not None and not P.link]; o+=W.show([s.bk(P,p) for p in hs]); [W.put('tok',s.bk(P,p),P.s[0]) for p in hs]; return o
        o=W.show(l+[P.tx,P.As[j-1],q.ga]+([q.th,q.bd,r.th,r.bd,r.be[0],r.rest]+r.ak if P.wide else []))
        if P.md=='cy': return o+W.show([W.h('ok',0,sum(1<<p for p in ok),P.msg,P.K.avk)])
        return o+[sign(W.val(P.K.pl[p]['r']),W.val(P.msg)) for p in ok if P.K.pl[p]['r'] is not None]
    def steal(s,pid):
        W=s.W; P=s.P[pid]
        if not any(p['d'] in s.cor for p in P.a.pl): return [0]
        o=W.show(s.km(P.K)+P.coins+P.As+P.eff+[y for q in P.cells for y in[q.sig]+[x for t in q.acts for x in t[1]]]+[P.pk])
        if P.md=='eo': W.put('tok',P.ot,P.s[0]); [W.put('tok',s.bk(P,p),P.s[0]) for p in P.sg if P.K.pl[p]['r'] is not None]
        return o
    def cache(s,i,k,n,ch,e):
        W=s.W; n=s.note(n)
        if any(W.eq(s.nf(i,k,n,f),x) for f,x in ch.F if f<e): return [0]
        m=s.mk(i,k,n); return W.show([m,W.h('cr',ch.an,ch.an,W.h('un',0,e,m))])
    def view(s,i): return s.W.show(s.km(s.A[i])+[s.A[i].vr])
    def corrupt(s,d): s.cor.add(d); return s.W.show([s.W.atom(('seed',d))]+[y for a in s.A.values() if d in[p['d'] for p in a.pl] for y in s.km(a)+[a.vr]+[p['part'] for p in a.pl if a.ty]])
    def address(s,i,k): return s.W.show([s.ad(i,k)[3]])
    def open(s,n): return s.W.show(list(s.note(n)))
    def list(s,i,k,n,f): return s.W.show([s.nf(i,k,s.note(n),f)])
def play(seed,mut,rseed=None,moves=34,cnt=None):
    R=random.Random(seed); cp=Coup(seed*7+1,seed*7+2 if rseed is None else rseed); re=Real(cp); si=Sim(cp,mut); lk=Leak(cp,si,re,mut); hl,hr=Hon(lk,mut),Hon(re,mut); K=set(); asked=set(); tr=[]
    def Hq(*p):
        a,b=si.H(p),re.H(p)
        if a!=b: raise Fault('answer '+p[0])
        K.add(a); return a
    def mv(f,*a):
        n0=len(lk.log); x=getattr(hl,f)(*a); y=getattr(hr,f)(*a); cnt is not None and cnt.update([f+('-' if x==[0] else '')]); tr.append((f,x==[0],lk.log[n0:]))
        if x!=y: raise Fault('output '+f)
        if si.rec!=re.rec: raise Fault('record '+f)
        K.update(x); K.update(pub(w) for w in x); ch=True
        while ch:
            ch=False
            for p in list(re.calls):
                if p not in asked and all(w<1<<20 or w in K for w in p[1:]): asked.add(p); Hq(*p); ch=True
        return x
    def w(): x=R.getrandbits(64)|1<<40; K.add(x); return x
    chs=[]
    for _ in range(2): c=O(); c.lv,c.t0,c.F,c.an=[],[],[],w(); chs.append(c)
    lag={3} if 'lag' in mut else set(); acc={}; quiet=set(); ask=w(); hv=(w()&~1 if R.random()<.5 else pub(ask)); K.add(hv); host=(hv,Hq('tk',ask),w())
    spec=[(0,1,[0]),(0,2,[0,1,2]),(0,3,[1,2,3,0]),(1,2,[1,host]),(0,2,[0,1]),(1,1,[4])]
    if 'nohost' in mut: spec[3]=(1,2,[1,3])
    for i,(lb,t,m) in enumerate(spec):
        if i<4 and mv('name',i,lb,t,m,5)[-1]: acc[i]=m
    if 'byacct' in mut or 'grind' in mut:   # force a collision in the toy oracle, so that a second roster has the same vr
        h2=(host[0],host[1],w()); A=hr.A[3]; lv=A.lv; pt=re.h('part',[p for p in A.pl if p['d']==1][0]['s1'],1,5,2,*lv); cp.fresh[('vr',1,5)+tuple(h2[2] if p['d'] is None else pt for p in A.pl)]=A.vr
        mv('name',9,1,2,[1,h2],5); acc[9]=[1,h2]
    if mv('name',5,*spec[5],0)[-1]: acc[5]=[4]; quiet.add(5)
    notes=[]; pks={}; plans=[]; rel=[]; last=None
    for t in range(moves):
        m=R.choice(['address','mint','mint','plan','plan','plan','replay','release','release','mine','request','hand','job','jobs','cache','view','corrupt','steal','open','list','credit','enrol'])
        if 'quietrun' in mut and m in('request','jobs','view','corrupt','steal','hand'): continue
        i=R.choice(list(acc)); k=R.randrange(2); ch=R.choice(chs); pid=R.choice(plans) if plans else None; nt=R.choice(notes) if notes else None
        if m=='enrol' and 4 not in acc and mv('name',4,*spec[4],6)[-1]: acc[4]=spec[4][2]
        if m in('address','mint'): pks[i,k]=mv('address',i,k)[0]
        if m=='mint':
            n=('w',pks[i,k],R.randint(3,9),Hq('mint',w()),w()); cm=Hq('cm',Hq('own',n[4],n[1]),n[3],n[2]); [c.lv.append(cm) for c in chs if c is ch or R.random()<.7]; notes.append((i,k,n))
        if m=='plan' or (m=='replay' and last):
            if m=='plan':
                ins=[(x[1],x[2]) for x in R.sample(notes,min(len(notes),3)) if x[0]==i or R.random()<.05][:2]; n=R.choice([2,4,6]); pay=[(R.choice([0,(R.choice(list(acc)),k)]+list(pks.values())[:2]),0 if u else 1) for u in range(n-len(ins))]
                last=[i,('c',R.randrange(2)+(1<<41)) if i in quiet and R.random()<.5 else ('f',R.randrange(t+1)),R.randint(1,5),ins,pay,3,0 if ins and R.random()<.7 else 77+t]
            elif 9 in acc and last[0] in(3,9) and not last[3]: last=[12-last[0]]+last[1:]
            i=last[0]; a=hr.A[i]; sg=R.sample(range(len(a.pl)),R.randint(a.thr,len(a.pl)))
            if 'byplace' not in mut and all(isinstance(x,int) for x in acc[i]): sg=[('m',acc[i][u]) for u in sg]
            if last[1][0]=='c': K.add(last[1][1])
            if mv('plan',t,*last,sg,R.random()<.5 if m=='plan' else 0,lag)==[1]:
                plans.append(t); notes+=[(p[0],p[1],('o',t,u)) for u,(p,v) in enumerate(last[4]) if isinstance(p,tuple)]+[(i,3,('c',t,R.randrange(2)))]
        if m=='release' and plans:
            x=mv('release',pid,ch,R.randrange(3),R.randrange(2)); x!=[0] and rel.append(x)
        if m=='mine' and rel:
            x=R.choice(rel); n,e=x[1],x[5]; pr=x[8+n//C:8+n//C+2*n]; y=R.randrange(2); ch.lv+=pr[0::2]+[x[7]]; ch.t0+=[(e,q) for q in pr[0::2]]; ch.F+=[(e+y,q) for q in pr[y::2]]; ch.an=Hq('an',ch.an,x[7])
        if plans and m in('job','jobs'): mv(m,pid,R.randrange(3))
        if plans and m=='request' : mv(m,pid,R.randrange(4))
        if plans and m=='hand':
            P=hr.P[pid]; e=w()
            if P.md=='eo' and P.s[0] in K and R.random()<.8: to=('tok',Hq('ot',e,host[1]),P.s[0]); si.rec.add(to); re.rec.add(to)
            if P.md!='eo' or P.req: mv(m,pid,e if P.md=='eo' else 7 if hv&1==0 else sign(ask,P.msg) if P.msg in K else 1)
        if plans and m=='steal': mv(m,pid)
        if m=='view' and i not in quiet: mv(m,i)
        if m=='corrupt' and R.random()<.4: mv(m,R.randrange(4))
        if nt and m=='open': x=mv(m,nt[2]); R.random()<.5 and notes.append((nt[0],nt[1],('w',)+tuple(x)))
        if nt and m=='list': mv(m,*nt,R.randrange(4))
        if nt and m=='credit': mv(m,*nt,ch)
        if nt and m=='cache': mv(m,*nt,ch,R.randrange(3))
    return tr
def run(mut,n):
    f=collections.Counter(); c=collections.Counter()
    for s in range(n):
        try: play(s,mut,cnt=c)
        except Fault as e: f[str(e)]+=1
    return sum(c.values()),dict(f),c
def shape(tr):   # Leak's messages with words renamed by first use
    nm={}; g=lambda x:tuple(map(g,x)) if isinstance(x,(tuple,list)) else nm.setdefault(x,len(nm)) if isinstance(x,int) and x>=1<<20 else x; return g(tr)
def aimed(kind,n):   # distinguishers that read one world only: share of runs in which the observer's test passes
    res={}
    for world in('real','ideal'):
        ok=0
        for s in range(n):
            cp=Coup(s*2+(world=='real'),s+999); re=Real(cp); si=Sim(cp,(kind,)); lk=Leak(cp,si,re,(kind,))
            if world=='real':
                class AT(dict):
                    def __missing__(d,k): d[k]=cp.word(); return d[k]
                re.at=AT(); h=Hon(re,(kind,)); Hq=lambda *p:re.H(p)
            else: h=Hon(lk,(kind,)); Hq=lambda *p:si.H(p)
            if kind=='ownorder': h.name(0,0,2,[0,1],5); x=h.view(0); ok+=pub(x[2])<pub(x[4])
            if kind=='anyreq':
                h.name(0,0,2,[0,(1<<50,Hq('tk',9),1<<51)],5); pk=h.address(0,0)[0]; nt=('w',pk,5,1<<52,1<<53); c=O(); c.lv,c.t0,c.F,c.an=[Hq('cm',Hq('own',nt[4],pk),nt[3],5)],[],[],1<<54
                h.plan(1,0,('f',1),1,[(0,nt)],[(0,1)],3,0,[0,1],0,set()); h.hand(1,7); ok+=h.release(1,c,0,0)!=[0]
        res[world]=ok/n
    return res
class Both:   # Real and Leak + Sim side by side, for scripted plays
    def __init__(s,seed,mut=()):
        s.cp=Coup(seed*3+1,seed*3+2); s.re=Real(s.cp); s.si=Sim(s.cp,mut); s.lk=Leak(s.cp,s.si,s.re,mut); s.hl,s.hr=Hon(s.lk,mut),Hon(s.re,mut); s.shown=[]
    def mv(s,f,*a):
        x=getattr(s.hl,f)(*a); y=getattr(s.hr,f)(*a)
        if x!=y or s.si.rec!=s.re.rec: raise Fault(f)
        s.shown+=y; return y
    def H(s,*p):
        a,b=s.si.H(p),s.re.H(p)
        if a!=b: raise Fault('answer')
        return b
def chain(lv): c=O(); c.lv,c.t0,c.F,c.an=lv,[],[],1<<54; return c
if __name__=='__main__':
    n=int(sys.argv[1])
    for mut in[(),('byplace',),('lag',),('grind',),('byacct',),('notok',)]:
        m,f,c=run(mut,n); print(mut,'plays',n,'moves',m,'faults',sum(f.values()),f,flush=True); mut or print(dict(c))
    for k in('ownorder','anyreq'): print('aimed',k,aimed(k,400),flush=True)
    for mut in[('byplace',),(),('byplace','lag')]:   # with no key move, do Leak's outputs depend on r?
        mu=mut+('quietrun','nohost'); d=sum(shape(play(s,mu,1))!=shape(play(s,mu,2)) for s in range(n)); print('no key move',mut,'plays',n,'outputs depend on r in',d,flush=True)
