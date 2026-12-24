# The paired game: stop rule and verdicts (loose.* weaker naming rules, d.* dropped clauses); back ends: real code of one side, or a side-free simulator.
from wallet import *
class RealB:
    def __init__(s,R,b): s.R=R; s.b=b; s.P=R
    def start(s,V): return [s.R.rg[w]['ik'] for w in V]
    def issue(s,lk,nm): s.R.issue(nm)
    def word(s,f,lk,nm): d=s.R.ad[nm] if nm[0] in 'CO' else s.R.issue(nm); return s.R.hr(d['ke'],d['pk'],d['at']) if f=='hr' else d[f]
    def string(s,pid,nm): return s.R.string(nm)
    def plan(s,n,lk,x): return s.R.plan(n,*x)
    def open(s,lk,ref): N=s.R.note(ref); return N
    def tell(s,lk,ref): y=s.R.pl[ref[1]]['ys'][ref[2]]; return s.R.note(ref),y[2],s.R.hr(y[0][3],y[0][1],y[0][2]),y[0][0],y[4]
    def release(s,lk,x): return s.R.release(*x)
    def list(s,lk,x): return s.R.nfr(*x)
    def read(s,pid,nm,ch):
        R=s.R; d=R.ad[nm]; L=set()
        for _,F in ch.forms():
            par=F['memo'][0]
            if par not in TL: continue
            G=R.rg[d['a'],par]
            for e in R.whole(F):
                if (par,e[0]) in R.closed: continue
                for g,dk in enumerate(G['dk']):
                    L.add(R.In(F,e,dk,lambda k:(d['pk'],lambda pk:R.hr(R.K.ke(dk),pk,R.H('at',G['ik'],par,k,pk))) if k==d['k'] and R.H('pick',G['ik'],par,k)%R.cfg.NG==g else None))
        return {x[1] for x in L if x}
class Sim:
    "sees leak records only"
    def __init__(s,P,rng): s.P=P; s.r=rng; s.b=None; s.rec={}; s.ring={}; s.pl={}; s.closed=set(); s.w=lambda:rng.getrandbits(256); s.lst=[]; s.cr=[]
    def start(s,V): s.ik={w:s.w() for w in V}; return [s.ik[w] for w in V]
    def issue(s,lk,nm): pass
    def word(s,f,lk,nm):
        P=s.P; r=s.rec.setdefault(lk['pid'],{}); par,V=lk['par'],lk['view']; g=lambda f:s.word(f,lk,None)
        if f not in r:
            r['par']=par; r['cls']=lk.get('cls') or r.get('cls'); r['view']=V
            if f=='pk': r[f]=s.w()
            if f=='k': r[f]=(P.H('idx',s.ik[V],par,0) if V and lk['dflt'] else s.w())%B120+B120*par+B127*lk['inner']
            if f=='at': r[f]=P.H('at',s.ik[V],par,g('k'),g('pk')) if V else s.w()
            if f=='dks': r[f]=[(s.w(),s.w())] if lk['inner'] else [P.gen(s.ik[V],par,i) for i in range(P.cfg.NG)] if V else s.ring.setdefault((lk['cls'],par),[(s.w(),s.w()) for i in range(P.cfg.NG)])
            if f=='g': r[f]=0 if lk['inner'] else P.H('pick',s.ik[V],par,g('k'))%P.cfg.NG if V else s.r.randrange(P.cfg.NG)
            if f=='ke': r[f]=P.K.ke(g('dks')[g('g')])
            if f=='hr': r[f]=P.hr(g('ke'),g('pk'),g('at'))
        return r[f]
    def string(s,pid,nm): r=s.rec[pid]; return (r['k'],r['pk'],r['at'],r['ke'])
    def plan(s,n,lk,x): s.pl[n]=dict(lk,A=[s.w() for _ in range(lk['c'])],nt={},tg=None,S=None,cmx={},chg=None,ent={},coin={}); return True
    def place(s,p,t):
        if p['tg'] is None: t['psi']=s.w()
        else:
            used={u['pl'] for u in p['nt'].values() if 'pl' in u}|set(p['S'] or ()); t['pl']=s.r.choice([i for i in range(p['n']) if i not in used]); t['psi']=p['tg'][t['pl']][1]
    def fix(s,p,t):
        if 'pl' in t: s.P.O.program(s.P.cmpt(t['N']),p['tg'][t['pl']][0])
    def open(s,lk,ref):
        p=s.pl[lk['n']]
        if lk['fee'] is not None:
            if p['chg'] is None:
                p['chg']=(lk['pk'],lk['v']+lk['fee'],s.w())
                for f,x in p['cmx'].items(): s.P.O.program(s.P.cmpt((lk['pk'],p['chg'][1]-f,p['A'][-1],p['chg'][2])),x)
            return (lk['pk'],lk['v'],p['A'][-1],p['chg'][2])
        if lk['nid'] not in p['nt']: t={}; s.place(p,t); p['nt'][lk['nid']]=t; t['N']=(lk['pk'],lk['v'],t['psi'],s.w()); s.fix(p,t)
        return p['nt'][lk['nid']]['N']
    def tell(s,lk,ref):
        P=s.P; p=s.pl[lk['n']]; t=p['nt'].get(lk['nid'])
        if t is None or 'xi' not in t:
            xi=s.w(); sd=P.sd(xi,P.fp(p['par'],lk['k'],lk['pk'],lk['hr']),lk['v'],lk['text'],lk['hr'])
            if t is None: t={}; s.place(p,t); p['nt'][lk['nid']]=t; t['N']=(lk['pk'],lk['v'],t['psi'],P.H('rcm',sd,t['psi'])); s.fix(p,t)
            else: P.O.program(('rcm',sd,t['psi']),t['N'][3])
            t.update(xi=xi,k=lk['k'],hr=lk['hr'],text=lk['text'],ke=lk.get('ke'))
            if p['tg'] is not None:
                e=s.r.choice([e for e in p['free'] if e not in p['ent'].values()]); p['ent'][lk['nid']]=e
                for i,w in enumerate(P.box(lk['v'],t['k'],t['pl'],t['text'])): P.O.program(P.p4pt(xi,P.H('hc',e[0]),i),e[4][i]^w)
        return t['N'],t['xi'],t['hr'],t['k'],t['text']
    def release(s,lk,x):
        P=s.P; p=s.pl[lk['n']]; e,fee=lk['e'],lk['fee']; par=p['par']
        if p['tg'] is None:
            p['tg']=[(s.w(),s.w()) for _ in range(p['n'])]; p['e0']=e; es=[]; p['free']=[]; p['fc']={}; pad={}
            for (nid,t),pl in zip(p['nt'].items(),s.r.sample(range(p['n']),len(p['nt']))): t['pl']=pl; p['tg'][pl]=(P.cm(t['N']),t['psi'])
            for nid,t in p['nt'].items():
                if t.get('ke'):
                    N=t['N']; cm=P.cm(N); r=p['coin'][nid]=s.w(); ct,ss=P.K.enc(t['ke'],r); hc=P.H('hc',ct); mu=P.mu(ss,t['ke'],hc); q5=pad.setdefault(hc,s.w()) if P.cfg.bind else s.w()
                    es.append((ct,(t['k']+B128*t['pl'])^P.p1(mu),N[0]^P.p2(mu,cm),t['xi']^P.p3(mu,cm),P.e4(t['xi'],hc,P.box(N[1],t['k'],t['pl'],t['text'])),mu^q5,s.w())); p['ent'][nid]=es[-1]
            told=[(nid,t) for nid,t in p['nt'].items() if 'xi' in t and not t.get('ke')]
            while len(es)<p['c']:
                w=[s.w() for _ in range(3)]; ct,_=P.K.enc(P.K.ke(w[:2]),w[2]); x4=tuple(s.w() for _ in range(1+TL[par])); nid=None
                if told: nid,t=told.pop(); x4=P.e4(t['xi'],P.H('hc',ct),P.box(t['N'][1],t['k'],t['pl'],t['text']))
                es.append((ct,s.w(),s.w(),s.w(),x4,s.w(),s.w())); p['free'].append(es[-1]); p['fc'][ct]=w; s.closed.add((par,ct))
                if nid is not None: p['ent'][nid]=es[-1]
            es.sort(key=lambda e:P.H('hc',e[0])); p['memo']=(par,(s.w(),s.w()),tuple(es))
        if e!=p['e0'] and p['S'] is None:
            used={u['pl'] for u in p['nt'].values()}; p['S']={i:{p['e0']:p['tg'][i][0],p['e0']+1:p['tg'][i][1]} for i in s.r.sample([i for i in range(p['n']) if i not in used],lk['i'])}
        nf=lambda i,f:p['S'][i].setdefault(f,s.w())
        if fee not in p['cmx']: p['cmx'][fee]=P.cm((p['chg'][0],p['chg'][1]-fee,p['A'][-1],p['chg'][2])) if p['chg'] else s.w()
        return dict(A=tuple(p['A']),e=e,fee=fee,br=p['br'],id=p['id'],vb=p['vb'],memo=p['memo'],cmx=p['cmx'][fee],an=lk['an'],pairs=tuple((nf(i,e),nf(i,e+1)) if p['S'] and i in p['S'] else p['tg'][i] for i in range(p['n'])))
    def list(s,lk,x): return s.w()
    def read(s,pid,nm,ch):
        P=s.P; r=s.rec[pid]; L=set()
        for _,F in ch.forms():
            par=F['memo'][0]
            if par not in TL or (par!=r['par'] and 'In.ver' not in P.cfg.off): continue
            if par==r['par']: dk,at=r['dks'][r['g']],r['at']
            elif r['view']: ik=s.ik[r['view'][0],par]; dk,at=P.gen(ik,par,P.H('pick',ik,par,r['k'])%P.cfg.NG),P.H('at',ik,par,r['k'],r['pk'])
            else: g,at=r.setdefault('x',{}).setdefault(par,(s.r.randrange(P.cfg.NG),s.w())); dk=s.ring.setdefault((r['cls'],par),[(s.w(),s.w()) for i in range(P.cfg.NG)])[g]
            for e in P.whole(F):
                if (par,e[0]) not in s.closed:
                    y=P.In(F,e,dk,lambda k:(s.cr.append(1) if par!=r['par'] else 0) or (r['pk'],lambda pk:P.hr(P.K.ke(dk),pk,at)) if k==r['k'] else None); L.add(y)
                    if y and par!=r['par']: s.cr.append(1000)
        return {x[1] for x in L if x}
STOP='stop'
class Game:
    def __init__(s,B,accts,V,cfg):
        s.B=B; s.P=B.P; s.b=B.b; s.ac=accts; s.V=set(V); s.off=cfg.off; s.cfg=cfg; s.val=[{},{}]; s.pid=[{},{}]; s.nid=[{},{}]; s.seen=[{},{}]; s.cls=[{},{}]; s.pl=[{},{}]; s.rel={}; s.relA={}; s.nfs=[[],[]]; s.names=[set(),set()]; s.shown=[set(),set()]
        s.cnt=0; s.err=[]; s.iks=dict(zip(sorted(V),B.start(sorted(V)))); s.view=[tuple(s.iks.items())]; s.stat={}
        for w,ik in s.iks.items():
            if 'd.default' not in s.off:
                for z in(0,1): s.val[z]['k',('A',)+w+('none',)]=s.P.H('idx',ik,w[1],0)%B120+B120*w[1]
    def on(s,x): return x not in s.off
    def me(s,x): return None if s.b is None else x[s.b]
    def acct(s,z,x): return x[1] if x[0] in 'AW' else s.pl[z][x[1]]['a']
    def ring(s,z,x): return (x[1],x[2]) if x[0]=='A' else (x[1],x[2]//B120%128) if x[0]=='W' else (s.pl[z][x[1]]['a'],ROW[s.pl[z][x[1]]['br']])
    def ck(s,z,x): r=s.ring(z,x); return r[0] if 'In.ver' in s.off and 'byver' not in s.off else r
    def vw(s,z,x): return s.ring(z,x) if x[0] in 'AW' and s.ring(z,x) in s.V else None
    def canon(s,z,x):
        if x[0]!='W': return x
        for (f,nm),w in s.val[z].items():
            if f=='k' and w==x[2] and nm[0]=='A' and nm[1]==x[1] and (z==s.b or 'loose.k' not in s.off or s.val[s.b].get(('k',nm))==w): return nm
        return x
    def barred(s,*xs): return any(x[0]=='W' for x in xs) and not s.off&{'loose.k','loose.told'}
    def tgt(s,z,ref):
        if ref[0] in 'RF': return ('C',ref[1])
        if ref[0]=='V': return 0
        t=s.pl[z][ref[1]]['to'][ref[2]]; return t[1][1] if t[0]=='str' else t[1]
    def pkt(s,z,x): return x if isinstance(x,int) else s.val[z].get(('pk',s.canon(z,x)),s.canon(z,x))
    def base(s,ref): return ref[:2] if ref[0]=='F' else ref
    def v(s,z,ref):
        if ref[0]=='w': return ref[1][1]
        q=s.pl[z][ref[1]]; return {'R':lambda:q['vret'],'V':lambda:0,'F':lambda:q['cap']-ref[2],'P':lambda:q['pay'][ref[2]][1]}[ref[0]]()
    def nt(s,z,ref):
        if ref[0]=='w': return ref[1]
        b=s.base(ref); r=s.val[z].get(('rcm',b)); return (s.pkt(z,s.tgt(z,ref)),s.v(z,ref),b if r is None else s.val[z]['psi',b],b if r is None else r)
    def isopen(s,t): return isinstance(t[3],int)
    def copies(s,ch,l=None): return [(h,s.relA[F['A'][0]],F) for h,F in ch.forms(l) if F['A'][0] in s.relA]
    def leaf(s,z,ref,ch,l=None):
        t=s.nt(z,ref)
        if s.isopen(t): return ch.leaves(l).get(s.P.cm(t))
        return next((h for h,n,F in s.copies(ch,l) if n==ref[1] and (ref[0]!='F' or F['fee']==ref[2])),None)
    def mk(s,z,x,ref): t=s.nt(z,ref); return (s.canon(z,x),t[2],t[3])
    def spent(s,z,x,ref,ch,l=None): return [h//E for h,n,F in s.copies(ch,l) if any(s.mk(z,*i)==s.mk(z,x,ref) for i in s.pl[z][n]['ins'])]
    def accept(s,z,x,ref,ch): return s.pkt(z,x)==s.nt(z,ref)[0] and s.leaf(z,ref,ch) is not None and not s.spent(z,x,ref,ch)
    def lists(s,z,x,ref,ch):
        x=s.canon(z,x); t=s.nt(z,ref)
        for h,n,F in s.copies(ch):
            q=s.pl[z][n]
            if any(s.tgt(z,y)==x and s.nt(z,y)==t for y in [('R',n),('F',n,F['fee'])]+[('P',n,j) for j in range(len(q['pay'])) if q['closed'][j]]): return True
        if x in s.seen[z] and x[0]!='O' and s.isopen(t):
            o=s.seen[z][x]; return t in s.B.read(s.pid[z][x],None if s.b is None else (x if z==s.b else o),ch)
        return False
    def same(s,f,t):
        "new on both sides or one word"
        w=[x if isinstance(x,int) else s.val[z].get((f,x)) for z,x in enumerate(t)]; return w[0]==w[1] or not s.on('d.'+f)
    def lk(s,t):
        p=[s.pid[z].get(t[z]) for z in(0,1)]
        if p[0]!=p[1]: s.err.append(('unmatched',))
        if p[0] is None: s.cnt+=1; p[0]=s.cnt
        for z in(0,1): s.pid[z].setdefault(t[z],p[0])
        return dict(pid=p[0],par=s.ring(0,t[0])[1],view=s.vw(0,t[0]),dflt=t[0][-1]=='none',inner=t[0][0] in 'CO',cls=s.cls[0].get(s.ck(0,t[0])))
    def show(s,f,t):
        w=s.B.word(f,s.lk(t),s.me(t))
        for z in(0,1): s.val[z].setdefault((f,t[z]),w)
        return w
    def kok(s,t,seen):
        r=[s.ring(z,t[z]) for z in(0,1)]; inner=[x[0]=='O' for x in t]
        if not s.same('k',t) or (r[0][1]!=r[1][1] and s.on('d.ver')) or (inner[0]!=inner[1] and s.on('d.inner')) or (s.vw(0,t[0])!=s.vw(1,t[1]) and s.on('d.viewed')): return False
        return not(seen and not inner[0] and not s.vw(0,t[0]) and s.cls[0].get(s.ck(0,t[0]))!=s.cls[1].get(s.ck(1,t[1])) and s.on('d.share'))
    def see(s,t):
        if t[0][0]!='O' and not s.vw(0,t[0]):
            if s.ck(0,t[0]) not in s.cls[0]: s.cnt+=1; s.cls[0][s.ck(0,t[0])]=s.cnt
            if t[1][0]!='O': s.cls[1].setdefault(s.ck(1,t[1]),s.cls[0][s.ck(0,t[0])])
        for z in(0,1): s.seen[z].setdefault(t[z],t[1-z])
        return {f:s.show(f,t) for f in('k','pk','hr')}
    def chk(s,what,true,rule):
        s.stat[what,bool(rule)]=s.stat.get((what,bool(rule)),0)+1
        if s.b is not None and bool(true())!=bool(rule): s.err.append(('verdict',what))
    def move(s,kind,m0,m1):
        a=getattr(s,kind)((m0,m1)); s.view.append((kind,a)); s.stat[kind,'stop' if a==STOP or (isinstance(a,tuple) and a[:1]==(STOP,)) else 'go']=s.stat.get((kind,'stop' if a==STOP or (isinstance(a,tuple) and a[:1]==(STOP,)) else 'go'),0)+1; return a
    def Addr(s,m):
        s.cnt+=1; t=tuple(x[0] if x[0][0]=='A' and len(x[0])==4 else ('A',)+x[0]+(s.cnt,) for x in m); sh=[x[1] for x in m]; vw=[s.vw(z,t[z]) for z in(0,1)]
        if sh[0]!=sh[1] or (bool(vw[0])!=bool(vw[1]) and not sh[0]) or ((sh[0] or vw[0]) and not s.kok(t,sh[0])) or (sh[0] and not s.same('pk',t)): return STOP
        for z in(0,1): s.names[z].add(t[z])
        s.B.issue(None,s.me(t))
        if sh[0]: s.see(t); [s.shown[z].add(t[z]) for z in(0,1)]; return (t,tuple(s.show(f,t) for f in('k','pk','at','ke')))
        return (t,s.show('k',t) if vw[0] else None)
    def resolve(s,z,n,q):
        to=[]; cl=[]
        for j,(t,v,text) in enumerate(q['pay']):
            if t=='own': t=('name',('O',n,j))
            elif t[0]=='str':
                for x,o in s.seen[z].items():
                    if x in s.shown[z] and s.B.string(s.pid[z][x],None if s.b is None else (x if z==s.b else o))==t[1] and ('loose.str' not in s.off or z==s.b or x==o): t=('name',x); break
            else: t=('name',s.canon(z,t[1]))
            to.append(t); cl.append(t[0]=='name' and not(t[1][0]!='O' and s.vw(z,t[1]) and s.on('d.exview')))
        return to,cl
    def pverdict(s,z,q,to):
        par=ROW[q['br']]; ins=[s.nt(z,r) for _,r in q['ins']]; vs=[t[1] for t in ins]+[y[1] for y in q['pay']]+[q['vret'],q['cap']]
        if any(not 0<=v<=VMAX for v in vs) or sum(t[1] for t in ins)-sum(y[1] for y in q['pay'])-q['vret']-q['cap']!=q['vb'] or not(ins or q['id']) or len(set(ins))<len(ins): return False
        if any(s.acct(z,x)!=q['a'] or s.pkt(z,x)!=t[0] for (x,_),t in zip(q['ins'],ins)): return False
        for t,y in zip(to,q['pay']):
            if len(y[2])!=TL[par] and s.on('freelen'): return False
            if y[0]=='own': continue
            if t[0]=='name':
                if t[1][0] not in 'AW' or s.ring(z,t[1])[1]!=par or (t[1][0]=='W' and t[1][2]>=B127): return False
                if 'wfbit' in s.off and not s.P.K.wf(s.B.R.issue(t[1])['ke']): return False      # the only way to get this verdict right is by value
            elif not s.P.K.wf(t[1][3]) or (t[1][0]//B120!=par and not t[1][1]==0==y[1]): return False
        return (q['vret']>0)+sum(y[0]=='own' and y[1]>0 for y in q['pay'])<=2
    def cells(s,q): return max(len(q['pay']),-(-(len(q['ins'])+len(q['pay'])+1)//s.cfg.C),-(-s.ac[q['a']][3]//s.cfg.lam))
    def Plan(s,m):
        if any(s.barred(*[x for x,_ in q['ins']],*[t[1] for t,_,_ in q['pay'] if t!='own' and t[0]=='name']) for q in m): return STOP
        n=len(s.pl[0]); rs=[s.resolve(z,n,m[z]) for z in(0,1)]; vd=tuple(s.pverdict(z,m[z],rs[z][0]) for z in(0,1)); ex=[[j for j,c in enumerate(r[1]) if not c] for r in rs]; ok=vd[0]==vd[1]
        if ok and vd[0]:
            ok=all(m[0][f]==m[1][f] for f in('br','vb','id')) and (s.cells(m[0])==s.cells(m[1]) or not s.on('d.n')) and len(ex[0])==len(ex[1])
            for j0,j1 in zip(*ex) if ok else ():
                t=(rs[0][0][j0],rs[1][0][j1]); y=(m[0]['pay'][j0],m[1]['pay'][j1])
                ok=ok and t[0][0]==t[1][0] and (y[0][1]==y[1][1] or not s.on('d.v')) and (y[0][2]==y[1][2] or not s.on('d.text'))
                if ok: ok=(t[0][1]==t[1][1] or not s.on('d.exposed')) if t[0][0]=='str' else s.kok((t[0][1],t[1][1]),True) and s.same('pk',(t[0][1],t[1][1]))
        if not(ok and vd[0]):
            s.chk('plan',lambda:s.B.R.plan(None,m[s.b],rs[s.b][1]),vd[s.b or 0]); return (STOP,vd) if not ok else False
        for z in(0,1): s.pl[z][n]=dict(m[z],to=rs[z][0],closed=rs[z][1],nv=s.cfg.C*s.cells(m[z])-len(m[z]['ins'])-len(m[z]['pay'])-1)
        c=s.cells(m[0]); r=s.B.plan(n,dict(c=c,n=c*s.cfg.C,par=ROW[m[0]['br']],br=m[0]['br'],vb=m[0]['vb'],id=m[0]['id']),None if s.b is None else (m[s.b],rs[s.b][1])); s.chk('plan',lambda:r,True)
        if not r: raise Parted()
        s.rel[n]=[]; return (n,tuple(s.dotell((('P',n,j0),('P',n,j1)),True) for j0,j1 in zip(*ex)))
    def openok(s,m):
        if m[0][1]!=m[1][1] or (m[0][0]=='F')!=(m[1][0]=='F') or (m[0][0]=='F' and m[0]!=m[1]) or any(s.v(z,m[z])<0 for z in(0,1)): return False
        t=[s.tgt(z,m[z]) for z in(0,1)]
        if 'd.zero' in s.off: t=[('Z',m[z]) if x==0 else x for z,x in enumerate(t)]
        return (s.v(0,m[0])==s.v(1,m[1]) or not s.on('d.v')) and s.same('pk',t) and s.same('rcm',[s.base(x) for x in m])
    def olk(s,m):
        t=tuple(s.tgt(z,m[z]) for z in(0,1)); b=[s.base(x) for x in m]
        pk=s.pkt(0,t[0]) if isinstance(s.pkt(0,t[0]),int) else s.show('pk',t) if not isinstance(t[1],int) else s.B.word('pk',dict(pid=-s.cnt,par=0,view=None),s.me(t)) if s.b!=1 else 0
        if b[0] not in s.nid[0]: s.cnt+=1; s.nid[0][b[0]]=s.cnt
        s.nid[1].setdefault(b[1],s.nid[0][b[0]]); return dict(n=m[0][1],nid=s.nid[0][b[0]],fee=m[0][2] if m[0][0]=='F' else None,v=s.v(0,m[0]),pk=pk)
    def reg(s,m,N):
        for z in(0,1): s.val[z].setdefault(('rcm',s.base(m[z])),N[3]); s.val[z].setdefault(('psi',s.base(m[z])),N[2])
    def Open(s,m):
        if not s.openok(m): return STOP
        N=s.B.open(s.olk(m),s.me(m)); s.reg(m,N); return N
    def dotell(s,m,exposed=False):
        t=[s.pl[z][m[z][1]]['to'][m[z][2]] for z in(0,1)]; x={}
        if t[0][0]=='str': S=t[0][1]; x=dict(k=S[0],hr=s.P.hr(S[3],S[1],S[2]),ke=S[3])
        else:
            x=s.see((t[0][1],t[1][1]))
            if exposed: x['ke']=s.show('ke',(t[0][1],t[1][1])); s.show('at',(t[0][1],t[1][1]))
        r=s.B.tell(dict(s.olk(m),text=tuple(s.pl[0][m[0][1]]['pay'][m[0][2]][2]),**{f:w for f,w in x.items() if f!='pk'}),s.me(m)); s.reg(m,r[0])
        for z in(0,1): s.val[z].setdefault(('xi',m[z]),r[1])
        return r
    def Tell(s,m):
        if m[0][0]!='P' or m[1][0]!='P' or not s.openok(m): return STOP
        t=[s.pl[z][m[z][1]]['to'][m[z][2]] for z in(0,1)]; y=[s.pl[z][m[z][1]]['pay'][m[z][2]] for z in(0,1)]
        if (y[0][2]!=y[1][2] and s.on('d.text')) or t[0][0]!=t[1][0] or (t[0][0]=='name' and not s.kok((t[0][1],t[1][1]),True)): return STOP
        return s.dotell(m)
    def nfnew(s,z,items):
        old={(s.mk(z,x,r),f):act for x,r,f,act,_ in s.nfs[z]}
        for x,r,f,act in items:
            if old.setdefault((s.mk(z,x,r),f),act)!=act and s.on('d.nf'): return False
        return True
    def List(s,m):
        s.cnt+=1
        if s.barred(m[0][0],m[1][0]) or m[0][2]!=m[1][2] or not all(s.nfnew(z,[m[z]+(s.cnt,)]) for z in(0,1)): return STOP
        w=s.B.list(None,None if s.b is None else (s.canon(s.b,m[s.b][0]),)+m[s.b][1:])
        for z in(0,1): s.nfs[z].append(m[z]+(s.cnt,w))
        return w
    def Credit(s,m):
        if s.barred(m[0][0],m[1][0]): return STOP
        vd=tuple(bool(s.accept(z,*m[z]) and s.lists(z,*m[z])) for z in(0,1)); true=vd[0]
        if s.b is not None:
            R=s.B.R; x,ref,ch=m[s.b]; x=s.canon(s.b,x); d=R.ad[x] if x[0] in 'CO' else R.issue(x); L=R.scan(d['a'],ch); true=R.accept(x,ref,ch) and (d['k'],R.note(ref)) in L
            if not s.off&{'loose.k'}:     # all that Scan lists must be listed by the rule
                for k,N in L:
                    nm=[y for y,u in R.ad.items() if u['a']==d['a'] and u['k']==k]; refs=[('w',N)]+[y for n,p in R.pl.items() for y in list(p['out'])+[('F',n,f) for f in range(p['q']['cap']+1)] if R.note(y)==N]
                    if not any(s.lists(s.b,y,r,ch) for y in nm for r in refs): s.err.append(('verdict','scan'))
        s.chk('credit',lambda:true,vd[s.b or 0]); return (STOP,vd) if vd[0]!=vd[1] else bool(true)
    def Rel(s,m):
        if m[0]!=m[1]: return STOP
        n,ch,l,fee=m[0]; e=ep(l); vd=[]
        for z in(0,1):
            q=s.pl[z][n]; ok=e<=q['ebar'] and 0<=fee<=q['cap']
            for x,r in q['ins']:
                h=s.leaf(z,r,ch,l); ok=ok and s.accept(z,x,r,ch) and h is not None
            vd.append(ok)
        s.chk('prove',lambda:s.B.R.release(n,ch,l,fee,False),vd[s.b or 0]); i=[len(s.pl[z][n]['ins']) for z in(0,1)]; two=any(e!=x for x,_ in s.rel[n])
        it=[[(x,r,f,('I',n,j)) for j,(x,r) in enumerate(s.pl[z][n]['ins']) for f in(e,e+1)] for z in(0,1)]
        if vd[0]!=vd[1]: return (STOP,tuple(vd))
        if not vd[0]: return False
        if (two and i[0]!=i[1] and s.on('d.spends')) or not all(s.nfnew(z,it[z]) for z in(0,1)): return STOP
        F=s.B.release(dict(n=n,e=e,fee=fee,an=ch.anchor(l),i=i[0] if two else None),None if s.b is None else m[0])
        if not F: raise Parted()
        for z in(0,1): s.nfs[z]+=[x+(None,) for x in it[z]]
        s.rel[n].append((e,fee)); s.relA[F['A'][0]]=n; return F
class Parted(Exception): pass
def foreign(P,r,outs,memo,br,e,chg=None,fee=0):
    "a form that the adversary proves itself: outputs only, on a fresh input; outs = (pk, v, function psi -> rcm); memo(F) writes the memo"
    w=lambda:r.getrandbits(256); ns=[]
    for pk,v,g in outs: psi=P.H('pad',w(),w()); ns.append((pk,v,psi,g(psi)))
    A=(P.H('cell',w(),w()),); c=chg or (w(),0,w()); X=(c[0],c[1]-fee,A[-1],c[2])
    F=dict(A=A,e=e,fee=fee,br=br,id=w(),vb=-1,pairs=tuple((P.cm(N),N[2]) for N in ns),cmx=P.cm(X)); F['memo']=memo(F,ns); return F,ns,X
def made(P,r,par,k,pk,ke,xi,N,text,pl):
    "an entry as an honest stranger would write it, from k, pk and a key"
    ct,ss=P.K.enc(ke,r.getrandbits(256)); hc=P.H('hc',ct); mu=P.mu(ss,ke,hc); cm=P.cm(N)
    return (ct,(k+B128*pl)^P.p1(mu),pk^P.p2(mu,cm),xi^P.p3(mu,cm),P.e4(xi,hc,P.box(N[1],k,pl,text)),r.getrandbits(256),r.getrandbits(256))
