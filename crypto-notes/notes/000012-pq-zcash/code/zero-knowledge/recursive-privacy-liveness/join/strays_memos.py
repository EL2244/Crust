# Tame chains with memos: lazy random words (128 bit), xor masks field by field, ideal KEM table; proofs free; no rule on repeated pairs.
# True leaves, nullifiers and scans are compared with the rule's; each control drops one clause of tameness or changes the rule.
import random,collections
class G:
  def __init__(s,seed,mut,bind):
    s.r=random.Random(seed);s.T={};s.kem={};s.craft={};s.mut=mut;s.bind=bind
    s.addr={};s.seen=set();s.plans=[];s.hand=set();s.opencm=set();s.kn=[];s.ents=[];s.closed={};s.rel={};s.notes=[];s.pad={};s.viewed={2};s.strs=[];s.toldaddr=[]
  def H(s,*a):
    if a not in s.T: s.T[a]=s.r.getrandbits(128)|1<<127
    return s.T[a]
  def P(s,i,txt,*a): return tuple(t^s.H('P',i,j,*a) for j,t in enumerate(txt))
  def pk(s,a,k): return s.H('pk',a,k)
  def ke(s,a,i): return s.H('ke',a,i)
  def pick(s,a,k): return s.H('pick',a,k)&1
  def string(s,a,k): return (k,s.pk(a,k),s.H('at',a,k,s.pk(a,k)),s.ke(a,s.pick(a,k)))
  def enc(s,ke,co):
    if ke in s.craft: return s.craft[ke],s.H('ss',ke)
    ct=s.H('ct',ke,co);s.kem[ke,ct]=s.H('ss',ke,co);return ct,s.kem[ke,ct]
  def cm(s,N): return s.H('cm',s.H('own',N[3],N[0]),N[2],N[1])
  def nf(s,a,k,N,f): return s.H('nf',a,k,N[3],N[2],f)
  def hr(s,S): return s.H('hr',S[3],S[1],S[2])
  def rc(s,xi,k,pk,hr,v,tx,psi): return s.H('rcm',s.H('sd',xi,s.H('fp',k,pk,hr),v,tx,hr),psi)
  def p5(s,a,hc,A): return (a,hc,A) if s.bind else (a,hc)
  def entry(s,a,S,xi,v,t,cm,pl,A,co,hr=None):
    k,pk,at,ke=S;hr=hr or s.hr(S);ct,ss=s.enc(ke,co);hc=s.H('hc',ct);mu=s.H('mu',ss,ke,hc)
    return (ct,s.P(1,(k,pl),mu),s.P(2,(pk,),mu,cm),s.P(3,(xi,),mu,cm),s.P(4,(v,k,pl,t),xi,hc),s.P(5,(mu,),*s.p5(a,hc,A)),s.P(6,(hr,),a,hc,cm)),mu
  def address(s,a,show):
    k=s.H('idx',a,len(s.addr))&~1;s.addr[a,k]=1
    if show: s.seen.add((a,k));S=s.string(a,k);s.strs.append(S);s.kn+=list(S)
    elif a in s.viewed: s.kn.append(k)
    return a,k
  def plan(s,a,ins,pay):
    r=s.r;P=len(s.plans);co=lambda *x:s.H('co',P,*x);m=len(pay);c=max(m,-(-(len(ins)+m+1)//4));n=4*c
    acts=[('s',x) for x in ins]+[('p',j) for j in range(m)]+[('r',0)];acts+=[('v',j) for j in range(n-len(acts))];r.shuffle(acts)
    A=[co('A',j) for j in range(c)];k1=co('k')|1;w=r.randint(0,2);v1=r.randint(0,1);q=dict(a=a,acts=acts,A=A,w=w,k=k1,rcf=co('rcf'),out={},own={},co=r.random()<.35);E=[]
    for pl,x in enumerate(acts):
      if x[0]=='s': continue
      psi=co('psi',pl);told=False;op=r.random()<.35
      if x[0]=='v': N=(0,0,psi,co('rv',pl));ow=None
      elif x[0]=='r': N=(s.pk(a,k1),v1,psi,s.H('rcm',s.H('sdr',a,k1,v1),psi));ow=(a,k1,'fld')
      else:
        kind,y=pay[x[1]];v=r.randint(0,1);t=r.randint(0,1);xi=co('xi',pl)
        if kind=='own': k=co('ko',pl)|1;S=(k,s.pk(a,k),co('at',pl),s.H('ke','c',P,pl));ow=(a,k,'out')
        elif kind=='adr': S=s.string(*y);ow=y+(('code',) if y[0] in s.viewed else ('in',))
        else:
          S=y;ow=next(((b,k,'code') for b,k in s.addr if s.pk(b,k)==S[1]),None)
        N=(S[1],v,psi,s.rc(xi,S[0],S[1],s.hr(S),v,t,psi));e,mu=s.entry(a,S,xi,v,t,s.cm(N),pl,A[-1],s.H('kc',a,s.cm(N),pl));E.append(e)
        ex=kind=='str' or (kind=='adr' and y[0] in s.viewed);told=ex or r.random()<.3
        if not ex: s.closed[e[0]]=P
        if told:
          op=True;s.kn+=[xi,s.hr(S),S[0]];s.pad[e]=dict(k=S[0],pl=pl,pk=S[1],xi=xi,hr=s.hr(S),mu=mu if ex else None)
          if kind!='str': s.seen.add(ow[:2]);s.toldaddr.append((S[0],S[1],s.hr(S)))
      q['out'][pl]=N
      if ow: q['own'][pl]=ow;s.notes.append((ow[0],ow[1],N,('o',P,pl),op))
      if op: s.opencm.add(s.cm(N));s.hand.add(psi);s.kn+=[N[0],psi,N[3],s.cm(N)]
    for j in range(c-m):
      ct,_=s.enc(s.H('ke','f',P,j),0);s.closed[ct]=P;E.append((ct,)+tuple(tuple(co('f',j,i,u) for u in range(l)) for i,l in enumerate([2,1,1,4,1,1])))
    E.sort(key=lambda e:s.H('hc',e[0]));q['memo']=(s.P(7,(q['rcf'],w,k1,v1),a,A[-1]),tuple(E));q['tx']=s.H('tx',tuple(A),q['memo'],n)
    s.plans.append(q)
    for f in range(w+1):
      N=s.chg(q,f);s.notes.append((a,k1,N,('c',P,f),q['co']))
      if q['co']: s.kn.append(s.cm(N))
    if q['co']: s.hand.add(A[-1]);s.kn+=[A[-1],q['rcf'],s.pk(a,k1)]
  def chg(s,q,f): return (s.pk(q['a'],q['k']),q['w']-f,q['A'][-1],q['rcf'])
  def terms(s,q,e,f):
    ps=[(s.nf(*x[1],e),s.nf(*x[1],e+1)) if x[0]=='s' else (s.cm(q['out'][pl]),q['out'][pl][2]) for pl,x in enumerate(q['acts'])]
    return ps,(s.cm(s.chg(q,f)) if f<=q['w'] else None)
  def release(s,P,e,f):
    q=s.plans[P];ps,c=s.terms(q,e,f);s.rel.setdefault(q['tx'],(P,[]))[1].append((e,f));ws=[t for p in ps for t in p]+q['A']+[c];s.kn+=ws
    s.hand|={t for t in ws if t not in s.opencm and not(t==c and q['co'])};s.ents+=q['memo'][1]
  def fin(s,F,k,pk,hr,mu,cm,e,hc):
    xi,=s.P(3,e[3],mu,cm);v,k2,p2,t=s.P(4,e[4],xi,hc)
    if k2!=k or p2>=len(F['ps']) or F['ps'][p2][0]!=cm: return None
    psi=F['ps'][p2][1];N=(pk,v,psi,s.rc(xi,k,pk,hr,v,t,psi));return N if s.cm(N)==cm else None
  def In(s,a,F,e):
    o=[]
    for i in(0,1):
      ke=s.ke(a,i)
      if (ke,e[0]) not in s.kem: continue
      hc=s.H('hc',e[0]);mu=s.H('mu',s.kem[ke,e[0]],ke,hc);k,pl=s.P(1,e[1],mu)
      if k&1 or s.pick(a,k)!=i or pl>=len(F['ps']): continue
      cm=F['ps'][pl][0];pk,=s.P(2,e[2],mu,cm)
      if pk!=s.pk(a,k): continue
      if ((a,k) not in s.seen or e[0] in s.closed) and F['tx'] not in s.rel: s.flag=1
      N=s.fin(F,k,pk,s.hr(s.string(a,k)),mu,cm,e,hc)
      if N: o.append((k,N))
    return o
  def scan(s,a,ch):
    L=set()
    for F in ch:
      fl,E=F['memo'];A=F['A'][-1]
      for e in E:
        L|=set(s.In(a,F,e));hc=s.H('hc',e[0]);mu,=s.P(5,e[5],*s.p5(a,hc,A));k,pl=s.P(1,e[1],mu)
        if pl<len(F['ps']):
          cm=F['ps'][pl][0];hr,=s.P(6,e[6],a,hc,cm);pk,=s.P(2,e[2],mu,cm);N=s.fin(F,k,pk,hr,mu,cm,e,hc)
          if N and k&1 and pk==s.pk(a,k): L.add((k,N))
      rcf,w,k,v=s.P(7,fl,a,A);N=(s.pk(a,k),w-F['f'],A,rcf)
      if s.cm(N)==F['c']: L.add((k,N))
      for p in F['ps']:
        N=(s.pk(a,k),v,p[1],s.H('rcm',s.H('sdr',a,k,v),p[1]))
        if s.cm(N)==p[0]: L.add((k,N))
    return L
  def rscan(s,a,ch):
    L=set()
    for F in ch:
      if F['tx'] in s.rel:
        P,rl=s.rel[F['tx']];q=s.plans[P]
        if s.mut!='copies only' or (F['e'],F['f']) in rl:
          for pl,ow in q['own'].items():
            if ow[0]==a and (ow[2]!='code' or (s.mut=='Out gives all' and q['a']==a)): L.add((ow[1],q['out'][pl]))
          if q['a']==a and F['f']<=q['w']: L.add((q['k'],s.chg(q,F['f'])))
      for e in F['memo'][1]:
        if e[0] not in s.closed: L|={x for x in s.In(a,F,e) if (a,x[0]) in s.seen}
    return L
  def hent(s,ps,A):
    r=s.r;z=lambda:r.getrandbits(128);m=r.random();pl=r.randrange(len(ps))
    tg=[(S[0],S[1],s.hr(S),S[3]) for S in s.strs]+[t+(r.choice(s.strs)[3],) for t in s.toldaddr if s.strs]+[(k,r.choice(s.kn),z(),s.ke(a,s.pick(a,k))) for a,k in s.addr if a in s.viewed]
    if m<.35 and tg:
      k,pk,hr,ke=r.choice(tg);xi=r.choice([z()]+s.kn);psi=ps[pl][1];N=(pk,1,psi,s.rc(xi,k,pk,hr,1,0,psi));ps[pl]=(s.cm(N),psi)
      for a,k2 in s.addr:
        if s.pk(a,k2)==pk: s.notes.append((a,k2,N,('w',),True))
      return s.entry('x',(k,pk,0,ke),xi,1,0,s.cm(N),pl,A,z(),hr)[0]
    if not s.ents: return None
    e=r.choice(s.ents);d=s.pad.get(e)
    if m<.55 or not d: return e
    hc=s.H('hc',e[0]);k,pk,hr=r.choice(s.toldaddr+[(d['k'],d['pk'],d['hr'])]);xi=r.choice([d['xi'],z()]);psi=ps[pl][1]
    N=(pk,1,psi,s.rc(xi,k,pk,hr,1,0,psi))
    if r.random()<.7: ps[pl]=(s.cm(N),psi)
    for a,k2,_,_,_ in list(s.notes):
      if k2==k and s.pk(a,k)==pk: s.notes.append((a,k,N,('w',),True));break
    cm=ps[pl][0];m4=s.P(4,(1,k,pl,0),xi,hc)
    if d['mu'] and r.random()<.7:
      mu=r.choice([d['mu'],z()]);return (e[0],s.P(1,(k,pl),mu),s.P(2,(pk,),mu,cm),s.P(3,(xi,),mu,cm),m4,(e[5][0]^d['mu']^mu,),(e[6][0]^d['hr']^hr,))
    return (e[0],(e[1][0]^d['k']^k,e[1][1]^d['pl']^pl),(e[2][0]^d['pk']^pk,),(e[3][0]^d['xi']^xi,),m4,e[5],(e[6][0]^d['hr']^hr,))
  def play(s):
    r=s.r;z=lambda:r.getrandbits(128);s.flag=0;s.kn=[z(),z()]
    ad=[s.address(r.randrange(3),r.random()<.6) for _ in range(5)]
    for a,k in ad:
      if (a,k) in s.seen: N=(s.pk(a,k),1,z(),z());s.notes.append((a,k,N,('w',),True));s.kn.append(s.cm(N))
    for P in range(3):
      a=r.randrange(3);c=[x[:3] for x in s.notes if x[0]==a];ins=r.sample(c,min(len(c),r.randint(0,2)));pay=[]
      if len({(x[2][2],x[2][3]) for x in ins})<len(ins): ins=ins[:1]
      for _ in range(r.randint(0,2)):
        u=r.random()
        if u<.2: pay.append(('own',0))
        elif u<.7 or not s.strs: pay.append(('adr',r.choice(ad)))
        else:
          S=list(r.choice(s.strs));i=r.randrange(1,4);S[i]=z()
          if i==3 and s.bind: s.craft[S[3]]=r.choice(s.ents)[0] if s.ents and r.random()<.6 else 7
          pay.append(('str',tuple(S)))
      s.plan(a,ins,pay)
      for _ in range(r.choice([0,1,1,2])): s.release(P,r.randint(0,2),r.randint(0,s.plans[P]['w']))
      for x in ins:
        for f in range(4):
          if r.random()<.3: t=s.nf(*x,f);s.hand.add(t);s.kn.append(t)
    for x in list(s.notes): # same keys, other value
      if x[4] and r.random()<.2: N=(x[2][0],9,x[2][2],x[2][3]);s.notes.append((x[0],x[1],N,('w',),True));s.kn.append(s.cm(N))
    K=set(s.kn);ch=[];y=0;tags=set();free=[t for t in s.kn if t not in s.hand and t not in s.opencm]
    for h in range(r.randint(1,4)):
      y+=r.randint(0,1);e=max(0,y-r.randint(0,1))
      if s.rel and r.random()<.55:
        tx=r.choice(list(s.rel));P,rl=s.rel[tx];q=s.plans[P];e0,f=r.choice(rl)
        if r.random()<.6: e=e0;y=max(y,e)
        if y>e+1: e=y
        if r.random()<.4: f=r.randint(0,3)
        tp,tc=s.terms(q,e,f);ps=[tuple(t if t in K else r.choice(s.kn) for t in p) for p in tp]
        if r.random()<.1: ps[r.randrange(len(ps))]=(r.choice(s.kn),r.choice(s.kn))
        memo=q['memo']
        if s.mut=='plan: no memo' and r.random()<.5: memo=(memo[0],())
        ch.append(dict(tx=tx,A=q['A'],memo=memo,e=e,f=f,ps=ps,c=tc if tc in K else r.choice(s.kn),y=y))
        if (e,f) not in rl: tags.add('remix')
        if sum(F['tx']==tx for F in ch)>1: tags.add('twin')
      else:
        w=lambda p=.12:r.choice(s.kn) if r.random()<p else r.choice(free);ps=[(w(),w()) for _ in range(r.randint(1,4))];A=[w()];fl=(z(),)*4;c=w();f=r.randint(0,2)
        if s.rel and r.random()<.5:
          q=s.plans[s.rel[r.choice(list(s.rel))][0]];fl=q['memo'][0]
          if r.random()<.3: A=[q['A'][-1]]
          if q['co'] and f<=q['w']:
            t=s.cm(s.chg(q,f));tags.add('openchg')
            if r.random()<.5: c=t
            else: ps[0]=(t,ps[0][1])
          if r.random()<.25:
            pl=r.choice(list(q['out']));ps=(ps*8)[:len(q['acts'])];N=q['out'][pl];ps[pl]=(s.cm(N),r.choice([N[2],w()]))
        E=tuple(x for x in (s.hent(ps,A[-1]) for _ in range(r.randint(0,3))) if x)
        if E: tags.add('entry')
        ch.append(dict(tx=z(),A=A,memo=(fl,E),e=e,f=f,ps=ps,c=c,y=y))
    m=s.mut
    for F in ch:
      if F['tx'] not in s.rel:
        ws=([] if m=='foreign: no descriptor' else F['A'])+([] if m=='foreign: no change' else [F['c']])+([] if m=='foreign: no tg0' else [p[0] for p in F['ps']])+([] if m=='foreign: no tg1' else [p[1] for p in F['ps']])
        if any(t in s.hand or (t in s.opencm and m!='foreign: no open cm') for t in ws): return 'halt',tags
      else:
        tp,tc=s.terms(s.plans[s.rel[F['tx']][0]],F['e'],F['f'])
        if (tp!=F['ps'] and m!='plan: no pairs') or (tc is None and m!='plan: no fee') or (tc is not None and tc!=F['c'] and m!='plan: no change'): return 'halt',tags
    def facts(c2):
      L={};S=set();Fl=set()
      for h,(e,ps,c,y) in enumerate(c2):
        for p in ps: L.setdefault(p[0],h);S.add((e,p[0]));Fl.add((y,p[y-e]))
        L.setdefault(c,h)
      return L,S,Fl
    T=facts([(F['e'],F['ps'],F['c'],F['y']) for F in ch])
    isp=lambda F:F['tx'] in s.rel and (m!='copies only' or (F['e'],F['f']) in s.rel[F['tx']][1])
    R=facts([(F['e'],)+(s.terms(s.plans[s.rel[F['tx']][0]],F['e'],F['f']) if isp(F) else ([],None))+(F['y'],) for F in ch])
    sc={a:(s.scan(a,ch),s.rscan(a,ch)) for a in range(3)}
    if any(x!=y for x,y in sc.values()): return 'WRONG scan',tags
    if any(x for x,y in sc.values()): tags.add('listed')
    for a,k,N,_,op in s.notes:
      cm=s.cm(N)
      if T[0].get(cm)!=(T if op else R)[0].get(cm): return 'WRONG leaf',tags
      for f in range(6):
        t=(f,s.nf(a,k,N,f))
        if (t in T[1],t in T[2])!=(t in R[1],t in R[2]): return 'WRONG nf',tags
    return ('flag in In' if s.flag else 'agree'),tags
for mut,n in [('none',30000)]+[(x,5000) for x in ['foreign: no descriptor','foreign: no change','foreign: no tg0','foreign: no tg1','foreign: no open cm','plan: no pairs','plan: no fee','plan: no change','plan: no memo','copies only','Out gives all']]:
  c=collections.Counter();t=collections.Counter()
  for i in range(n):
    o,tg=G(i,mut,i&1).play();c[o]+=1
    if o=='agree': t.update(tg)
  print(mut,dict(c),dict(sorted(t.items())) if mut=='none' else '',flush=True)
