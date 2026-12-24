"""Wallet model of the retry rules: grid 8, life 64, period 128; hashes and signatures are ideal.

usage: wallet_model.py [RUNS RULE:KIND:FLAGS ...]   (no arguments: the job list below)
RULE  block (approvals name a block hash) or deadline (approvals sign a hidden deadline)
KIND  single, shared, joint, slow
FLAGS joined by +.
  Rule, on in all jobs: onchain (approve only on a view that holds the build's block).
  Setting: onedebt, shuffle (random inputs),
  leak (one member), restore (hosts lose their log, then wait), keep (entries stay), drain (time to pay all debts),
  reached (a missing block counts only at or below the tip), unnamed (some retries name no entry).
  Deleted or weakened rules: nopaid, notie, nowait, noheir, noaddress, noheightwait, nospendwait, notest, nohash,
  noquick, anydelegate, third (anchor), entryshort, versionshort, gone, deadtip, viewheight, proveoff, reblock, lower;
  oneinput, skip, expired (active with armed; used by scenarios.py).
Output a+b/n: of n pairs for one debt on disjoint inputs, both run on a chain that holds the block 128 below
the retry's block (a) or only on a deeper fork (b). Classes: named at Build, named at Approve (rerun),
siblings of one request, blind. Then drain quantiles and the first seed of each class with a double."""
import random,sys,collections as K
G=64;W0=G+8;P=128;W1=2*P-8+G;FIN=128;FAR=1216
g=lambda x:x//8*8
class B:
  n=0
  def __init__(s,p,txs=()):
    B.n+=1;s.id=B.n;s.h=p.h+1 if p else 0
    if p is None: s.L=[s];s.sp={};s.bo={};s.ex={};s.root=0;return
    s.L=p.L if len(p.L)==s.h else p.L[:s.h]; s.L.append(s)
    s.sp,s.bo,s.ex,s.root=p.sp,p.bo,p.ex,p.root
    if txs:
      s.sp=dict(s.sp);s.bo=dict(s.bo);s.ex=dict(s.ex);s.root=hash((p.root,tuple(t.id for t in txs)))
      for t in txs:
        s.ex[t]=s.h
        for i in t.ins:s.sp[i]=(t,s.h)
        if t.out:s.bo[t.out]=s.h
  def at(s,h):return s.L[h] if 0<=h<=s.h else None
  def has(s,b):return b.h<=s.h and s.L[b.h] is b
class N:
  def __init__(s,v,inc):s.v=v;s.inc=inc
class T:
  n=0
  def __init__(s,ins,out,debt=None,adr=None):
    T.n+=1;s.id=T.n;s.ins=ins;s.out=out;s.debt=debt;s.adr=adr;s.pr=[];s.vers=[];s.dlg=False;s.named=set();s.nodlg=False;s.rr=set()
class E:
  def __init__(s,tx,rq,h,D,blk,hv=None):s.tx=tx;s.rq=rq;s.h=h;s.D=D;s.blk=blk;s.hv=hv
class W:
  def __init__(s,seed,A,kind,M,leak=False):
    s.r=r=random.Random(seed);s.A=A;s.kind=kind;s.M=M;s.leak=leak;s.t=2 if kind in('shared','slow') else 1
    b=B(None);b=B(b,[T([],N(r.choice([10,10,30,50]),1)) for _ in range(r.randint(2,5))])
    for _ in range(2*P+r.randint(20,150)):b=B(b)
    s.tip=b;s.side=[];s.logs=[[],[],[]];s.rs=[0,0,0];s.ses=[];s.txs=[];s.pool=[];s.rec=[];s.debts=[];s.seen=[];s.dbl={};s.na=0
  def okh(s,t,h,C,free=False): # do the signatures allow anchor h on chain C (blocks above C.h are fresh)
    if len(t.pr)<s.t:return False
    if not s.A:return h+64<=t.D<=h+FAR
    q=False;e=h//P*P
    for k,(c,b) in enumerate(t.pr):
      if free and s.leak and k==1:q=True;continue
      hs=((h,h-8,h-16) if 'third' in s.M else (h,h-8)) if c==0 else (e,e-P)
      if b.h not in hs or not('nohash' in s.M or C.has(b)):return False
      q|=c==0
    return q or 'noquick' in s.M
  def vok(s,v,C):
    h,b=v;x=C.at(h)
    if x is None:return None if(s.A and 'nohash' not in s.M) or C.root!=b.root else h
    return 0 if(x is b or((not s.A or 'nohash' in s.M) and x.root==b.root)) else None
  def opts(s,t,C): # (lo,hi,empty-through,first-extra)
    if t in C.ex:return [(0,0,0,0)]
    if any(i in C.sp for i in t.ins):return []
    o=[];y=C.h+1
    for v in t.vers:
      if v[0]+G>=y:
        z=s.vok(v,C)
        if z is not None and all(C.bo.get(i,1e9)<=v[0] for i in t.ins):o.append((max(y,v[0]+11),v[0]+G,z,0))
    if t.dlg and t.vers:
      mis=[i for i in t.ins if i not in C.bo]
      if all(i.inc for i in mis):
        m=max([C.bo.get(i,y) for i in t.ins]+[y-G])
        for h in range(g(m+7),t.Dm-G+33,8):
          if s.okh(t,h,C,True):o.append((max(y,h+11),h+G,0,len(mis)))
    return o
  def oracle(s,new=None):
    L=[t for t in s.txs if t.vers and t.debt is not None]
    ps=[(a,b) for i,a in enumerate(L) for b in L[i+1:] if a.debt==b.debt and not set(a.ins)&set(b.ins) and s.dbl.get((a,b),0)<2 and('onedebt' not in s.M or a.rq==b.rq or a in b.named or b in a.named) and(new is None or new in(a,b))]
    for a,b in ps:
      s.dbl.setdefault((a,b),0);done=set();lo=min(a.B.h,b.B.h)-140;hi=max(a.Dm,b.Dm)+40
      l=b if a in b.named or b not in a.named else a;fb=l.B.at(l.B.h-FIN)
      for tp in[s.tip]+s.side:
        for C in tp.L[max(lo,2):min(hi,tp.h)+1]:
          if C.id in done:continue
          done.add(C.id);x=s.opts(a,C)
          if not x:continue
          y=s.opts(b,C)
          if any((u[1]==0 or u[1]>v[2])and(v[1]==0 or v[1]>u[2])and not(u[3] and v[2])and not(v[3] and u[2]) for u in x for v in y):
            s.dbl[a,b]=max(s.dbl[a,b],2 if C.has(fb) else 1)
  def ents(s,k,C,see):
    lg=s.logs[k];mx={}
    for e in lg:mx[e.rq]=max(mx.get(e.rq,0),e.D)
    lg[:]=[e for e in lg if mx[e.rq]+FIN>C.h or 'keep' in s.M];o=list(lg);kn={e.tx for e in lg}
    if see:
      for t in s.seen:
        if t in kn:continue
        h=min(v[0] for v in t.sv);e=h//P*P
        x=(h-FAR+G,h+FAR) if not s.A else (e-P,e+W1) if s.kind=='slow' else (h-8,h+(G if 'versionshort' in s.M else W0))
        if x[1]+FIN>C.h:o.append(E(t,None,x[0],x[1],None,h))
    return o
  def stat(s,e,C,h):
    if e.tx in C.ex:return 'x'
    if e.D<=h or any(C.sp.get(i,(0,1e9))[1]<=(1e9-1 if 'deadtip' in s.M else h) for i in e.tx.ins):return 'd'
    if s.A and e.blk and(e.blk.h<=h or 'gone' in s.M) and not C.has(e.blk) and('reached' not in s.M or C.h>=e.blk.h):return 'd'
    return 'p'
  def heirs(s,e,C):
    o=[];q=list(e.tx.ins)
    while q:
      n=q.pop()
      if n in C.sp:
        x=C.sp[n][0].out
        if x and x not in o:o.append(x);q.append(x)
    return o
  def rules(s,es,nm,C,h,debt,adr,plan,amt,quick=False):
    M=s.M
    if debt is not None and 'nopaid' not in M and any(e.tx in C.ex for e in nm):return 'paid'
    f=[]
    if not quick:
     for e in nm:
      if s.A and debt is not None:
        if h<e.h and 'noheightwait' not in M:return 'waitheight'
        if any(C.sp.get(i,(0,0))[1]>h for i in e.tx.ins) and 'nospendwait' not in M:return 'waitspend'
      u=[i for i in e.tx.ins if C.bo.get(i,1e9)<=h and i not in C.sp]
      if 'armed' in M and 'oneinput' in M:u=u[-1:]
      if 'armed' in M and 'skip' in M and s.stat(e,C,h)=='d' and('expired' not in M or e.D<=h):continue
      if 'notie' in M:u=[]
      if not u and 'noheir' not in M:
        hs=sorted([x for x in s.heirs(e,C) if x not in C.sp],key=lambda x:C.bo[x])
        if hs and not(s.stat(e,C,h)=='d' and (plan is not None or s.r.random()<.5)):
          if C.bo[hs[0]]>h:
            if debt is not None:return 'waitheir'
          else:u=hs[:1]
      f+=[i for i in u if i not in f]
    if plan is None:
      sk=set()
      for e in es:
        if e not in nm and s.stat(e,C,h)=='p':
          if e.hv is not None and h>=e.hv+64:f+=[i for i in e.tx.ins if i not in f and C.bo.get(i,1e9)<=h and i not in C.sp]
          else:sk|=set(e.tx.ins)
      ins=list(f);av=[n for n,b in C.bo.items() if b<=h and n not in C.sp and n not in sk and n not in f]
      if 'shuffle' in M:s.r.shuffle(av)
      while sum(i.v for i in ins)<amt+1:
        if not av:return 'funds'
        nd=amt+1-sum(i.v for i in ins);c=[n for n in av if n.v>=nd];n=c[0] if c else max(av,key=lambda n:n.v);av.remove(n);ins.append(n)
    else:
      ins=plan
      if any(i not in ins for i in f):return 'again'
    if debt is None:return(ins,False) if f else 'none'
    tied=lambda e:bool(set(ins)&(set(e.tx.ins)|set(s.heirs(e,C))));nodlg=False
    if not quick:
     for e in nm:
      if not tied(e):
        if s.stat(e,C,h)=='p' and 'nowait' not in M:return 'waitlive'
        if s.stat(e,C,h-FIN)!='d':nodlg=True
    if 'noaddress' not in M:
      ad={adr}|{e.tx.adr for e in nm};kn={e.tx for e in es if e.rq}
      if any(e.tx.adr in ad and s.stat(e,C,h)=='p' and not tied(e) for e in es):return 'waitaddress'
      if any(t.adr in ad for t in C.ex):return 'paid'
      if any(i in C.sp and C.sp[i][0] not in kn and C.sp[i][0].debt==debt for e in nm for i in e.tx.ins):return 'paid'
    return ins,(nodlg and(not s.A or s.kind=='slow') and 'anydelegate' not in M)
  def build(s,k,C,debt,fresh,see,cancel=False,rq=None):
    h=g(C.h-10)-(8 if s.kind=='joint' and s.r.random()<.5 else 0);es=s.ents(k,C,see)
    nm=[e for e in es if e.tx.debt==debt]
    if cancel:
      nm=[e for e in nm if s.stat(e,C,h)=='p']
      if not nm:return 'none'
    elif nm:
      x=s.r.choice(nm);nm=[e for e in nm if e is x or(x.rq and e.rq==x.rq)];rq=rq or x.rq
      if 'unnamed' in s.M and s.r.random()<.5:nm=[];rq=None
    if not nm:
      if any(t.debt==debt for t in C.ex):return 'paid'
      if 'restore' in s.M and h<s.rs[k]+(W1 if s.kind=='slow' else W0):return 'waitrestore'
    d=s.debts[debt]
    if fresh:s.na+=1;d[1]=s.na
    y=s.rules(es,nm,C,h,None if cancel else debt,d[1],None,0 if cancel else d[0])
    if type(y)is str:return y
    t=T(y[0],N(sum(i.v for i in y[0])-(0 if cancel else d[0]),0),None if cancel else debt,None if cancel else d[1])
    t.nodlg=y[1];t.B=C.at(h);t.rq=rq or t.id;t.named={e.tx for e in nm};t.nm=nm;t.k=k;t.sv=[];t.see=see
    t.D=h+(112 if s.kind!='slow' else 2*P+48);t.Dm=t.D if not s.A else h//P*P+W1 if s.kind=='slow' else h+W0
    s.ses.append(t);return t
  def press(s,t,C):
    j=len(t.pr);k=t.k if j==0 else 2;h=t.B.h;slow=s.A and s.kind=='slow';c=0;b=t.B
    if slow:c=1 if j==0 or 'noquick' in s.M else 0
    if 'lower' in s.M:b=t.B.at(h-8)
    if 'onchain' in s.M and not C.has(t.B):return 'again'
    if 'viewheight' in s.M:h=max(h,g(C.h-10))
    if slow and c:b=t.B.at(t.B.h//P*P)
    elif slow or 'reblock' in s.M:
      b=C.at(g(C.h-10))
      if 'reblock' not in s.M and not(C.has(t.B) and t.B.h<=b.h<=t.B.h//P*P+2*P-16):return 'again'
    if t.debt is not None and 'notest' not in s.M:
      es=[e for e in s.ents(k,C,t.see) if e.tx is not t];nm=[e for e in es if(e.rq==t.rq and e.tx.debt is not None) or e.tx in t.named]
      y=s.rules(es,nm,C,h,t.debt,t.adr,t.ins,0,slow and c==0)
      if type(y)is str:return y
      t.nodlg|=y[1]
      if not(slow and c==0):t.rr|={e.tx for e in nm}-t.named
    elif t.debt is not None:t.rr|={e.tx for e in s.logs[k] if e.rq==t.rq and e.tx is not t}-t.named
    t.pr.append((c,b));s.logs[k].append(E(t,t.rq,t.B.h,t.Dm-(8 if 'entryshort' in s.M else 0),t.B))
    if j==0:s.txs.append(t)
    return 'ok'
  def prove(s,t,C,dlg,drop):
    if len(t.pr)<s.t or not(C.has(t.B) or 'proveoff' in s.M):return
    h=g(C.h-10)-(8 if s.kind=='joint' and s.r.random()<.5 else 0)
    if s.A and s.kind!='joint':
      while h>=C.h+1-G and not s.okh(t,h,C):h-=8
    if h<t.B.h or h<C.h+1-G or not s.okh(t,h,C) or any(C.bo.get(i,1e9)>h for i in t.ins):return
    v=(h,C.at(h));t.vers.append(v);t.dlg|=dlg and not t.nodlg
    if not drop:s.relay(t,v)
    return 1
  def relay(s,t,v):
    C=s.tip;s.rec=[x for x in s.rec if x[1][0]+G>C.h and s.vok(x[1],C)==0]
    if v[0]<g(C.h-10)-8 or v[0]>g(C.h-10) or s.vok(v,C)!=0 or any(i in C.sp for i in t.ins):return
    for u,w in s.rec:
      if u is t:
        if s.A or w[0]+G-C.h>=16:return
      elif set(u.ins)&set(t.ins):return
    s.rec=[x for x in s.rec if x[0] is not t]+[(t,v)];s.pool=[x for x in s.pool if x[0] is not t]+[(t,v)];t.sv.append(v)
    if t not in s.seen:s.seen.append(t)
    return 1
  def mine(s,C,adv,p):
    o=[];u=set();y=C.h+1
    c=[t for t in s.txs if t.vers and any(a[0]<=y<=a[1] and not a[3] for a in s.opts(t,C))] if adv else [t for t,v in s.pool if v[0]+11<=y<=v[0]+G and s.vok(v,C)==0 and t not in C.ex and not any(i in C.sp for i in t.ins)]
    for t in c:
      if s.r.random()<p and not u&set(t.ins):o.append(t);u|=set(t.ins)
    return B(C,o)
  def view(s):
    x=s.r.random()
    if x<(.75 if 'shuffle' not in s.M else .6):return s.tip
    C=s.r.choice(s.side[-3:]) if s.side and x<.87 else s.tip
    return C.at(C.h-s.r.choice([0,3,9,20,40]))
  def walk(s,n):
    r=s.r
    for _ in range(n):
      x=r.random();k=r.choice([0,0,1])*('restore' not in s.M);C=s.view()
      if x<.3:
        if not s.debts or(len(s.debts)<4 and r.random()<.3):s.na+=1;s.debts.append([r.choice([5,9,25]),s.na]);d=len(s.debts)-1;fr=0
        else:d=r.randrange(len(s.debts));fr=r.random()<.5
        op=[t for t in s.ses if t.debt==d and t.k==k and not t.pr]
        t=s.build(k,C,d,fr,r.random()<.6,r.random()<.1,op[0].rq if op else None)
        if type(t)is not str and r.random()<(.6 if 'shuffle' not in s.M else .4):
          while len(t.pr)<s.t and s.press(t,C)=='ok':pass
          if s.prove(t,C,r.random()<.5,r.random()<.5):s.oracle(t)
      elif x<.5:
        if s.ses:
          t=r.choice(s.ses[-5:])
          if len(t.pr)<s.t:s.press(t,C)
          elif 'reblock' in s.M and r.random()<.5:t.pr.pop();s.press(t,C)
          if r.random()<.6 and s.prove(t,C,r.random()<.5,r.random()<.5):s.oracle(t)
      elif x<.72:
        a=r.random()<.3;p=r.choice([0,0,.1,1])
        for _ in range(r.choice([1,3,8,8,12,20,30,50,70,120] if 'shuffle' not in s.M else [1,3,8,8,8,12,16,20,30,60])):s.tip=s.mine(s.tip,a,p) if p else B(s.tip)
      elif x<.78:s.tip=B(s.tip,[T([],N(r.choice([10,30]),1))])
      elif x<.88:
        o=s.tip
        C=r.choice(s.side[-2:]) if s.side and r.random()<.5 else o.at(o.h-r.choice([1,5,12,20,30,60,100]))
        if C in s.side:s.side.remove(C)
        p=r.choice([0,.2,1]);s.side.append(o)
        while C.h<=o.h:C=s.mine(C,True,p) if p else B(C)
        s.tip=C
      elif x<.91:s.logs[k]=[];s.rs[k]=max([s.tip.h]+[b.h for b in s.side]);s.ses=[t for t in s.ses if t.k!=k]
      elif x<.94:
        if 'restore' not in s.M:s.logs[1-k]=list(s.logs[k])
      elif x<.97:
        if s.logs[k] and 'restore' not in s.M:s.logs[k].pop(r.choice([-1,0]))
      else:s.pool=[]
    s.oracle()
  def ev(s):
    r=s.r;x=r.random()
    if x<.4:
      a=r.random()<.5;p=r.choice([0,0,.05,1])
      for _ in range(r.choice([1,3,5,8,8,12,16,24,40,60,100])):s.tip=s.mine(s.tip,a,p) if p else B(s.tip)
    elif x<.55:s.tip=B(s.tip,[T([],N(30,1))])
    elif x<.75:
      o=s.tip;C=r.choice(s.side[-2:]) if s.side and r.random()<.5 else o.at(o.h-r.choice([1,5,12,20,30,60]))
      if C in s.side:s.side.remove(C)
      p=r.choice([0,0,.2]);s.side.append(o)
      while C.h<=o.h:C=s.mine(C,True,p) if p else B(C)
      s.tip=C
    else: # rival from a clone with no log: other debt or self-send, mined at once
      s.logs[1]=[];s.na+=1;s.debts.append([r.choice([5,9]),s.na]);t=s.build(1,s.tip,len(s.debts)-1,0,0)
      if type(t)is not str:
        s.ses.pop();t.vers=[(t.B.h,t.B)];t.pr=[(0,t.B)]*s.t;s.txs.append(t);s.tip=B(s.tip,[t])
  def dwalk(s,n):
    r=s.r;s.debts=[[9,0]]
    for _ in range(n):
      x=r.random();C=s.view()
      if x<.3:
        op=[t for t in s.ses if not t.pr];t=s.build(0,C,0,1,1,r.random()<.08,op[0].rq if op else None)
        if type(t)is not str and r.random()<.5:
          while len(t.pr)<s.t and s.press(t,C)=='ok':pass
          if s.prove(t,C,r.random()<.6,r.random()<.5):s.oracle(t);s.pool=[]
      elif x<.6:
        if s.ses:
          t=r.choice(s.ses[-3:])
          if len(t.pr)<s.t:s.press(t,C)
          elif 'reblock' in s.M and r.random()<.5:t.pr.pop();s.press(t,C)
          if s.prove(t,s.view(),r.random()<.6,r.random()<.5):s.oracle(t);s.pool=[]
      elif x<.62:s.logs[0]=[];s.ses=[]
      else:s.ev()
    s.oracle()
  def drain(s): # honest chain from here; held versions stay held, the prover pins via relay then eviction; host 0 retries
    t0=s.tip.h;s.pool=[];held=list(s.txs);s.tip=B(s.tip,[T([],N(100,1)) for _ in s.debts])
    while s.tip.h<t0+1500:
      un=[d for d in range(len(s.debts)) if not any(t.debt==d for t in s.tip.ex)]
      if not un:return s.tip.h-t0
      C=s.tip;h=g(C.h-10)
      for t in held:
        if t.dlg and t.vers and s.okh(t,h,C,True) and all(C.bo.get(i,1e9)<=h for i in t.ins) and s.relay(t,(h,C.at(h))):s.pool.pop()
      if C.h%4==0:
       for d in un:
        t=s.build(0,C,d,0,True)
        if type(t)is str:s.why=t;continue
        rc=[u for u,w in s.rec if w[0]+G>C.h and s.vok(w,C)==0 and set(u.ins)&set(t.ins)]
        if rc:s.why='rec';continue
        while len(t.pr)<s.t:
          z=s.press(t,C)
          if z!='ok':s.why='p'+z;break
        s.prove(t,C,False,False)
      s.tip=s.mine(C,False,1)
    return None
def run(a):
  A,kind,M,leak,n,dr=a;c=K.Counter();tm=[];ex={}
  for sd in range(n):
    w=W(sd,A,kind,set(M),leak)
    w.dwalk(40) if 'onedebt' in M else w.walk(45)
    for(a,b),v in w.dbl.items():
      cl='named' if a in b.named or b in a.named else 'rerun' if a in b.rr or b in a.rr else 'sib' if a.rq==b.rq or a.named&b.named else 'blind'
      c[cl+'_n']+=1
      if v:c[cl+('_fin' if v==2 else '_deep')]+=1;ex.setdefault(cl,sd)
    c['rel']+=sum(1 for t in w.txs if t.vers);c['tied']+=sum(1 for t in w.txs if t.vers and t.named)
    if dr and sd<dr:
      x=w.drain()
      if x is None:c['stuck_'+w.why]+=1
      else:tm.append(x)
  tm.sort();q=[tm[int(len(tm)*f)] for f in(.5,.9,.99)]+[tm[-1]] if tm else ''
  return ('block' if A else 'deadline'),kind,'+'.join(M),'leak' if leak else '',' '.join(f"{k}:{c[k+'_fin']}+{c[k+'_deep']}/{c[k+'_n']}" for k in('named','rerun','sib','blind')),'released',c['rel'],'retries',c['tied'],{k:v for k,v in c.items() if k[:5]=='stuck'},q,ex
B0='onchain+onedebt+shuffle+noaddress';B1='notie+noheir+'+B0
JOBS=[(1500,['block:single:'+B0,'block:shared:leak+'+B0,'block:slow:'+B0,'block:joint:'+B0,'deadline:single:'+B0]),
 (900,['block:single:'+m+'+'+B0 for m in 'nopaid nowait notie notie+nowait noheightwait nospendwait gone gone+noheightwait deadtip deadtip+nospendwait reblock nohash third entryshort versionshort notest viewheight noheir proveoff nospendwait+nowait+noheir noheightwait+nowait keep'.split()]
  +['block:shared:leak+lower+'+B0,'block:joint:notest+'+B0]+['block:slow:'+m+'+'+B0 for m in 'noquick reblock entryshort anydelegate leak'.split()]),
 (800,['block:single:'+m+B1 for m in ['','reblock+','third+','entryshort+','versionshort+','noheightwait+','nospendwait+','proveoff+']]+['block:slow:'+m+B1 for m in ['','reblock+','noquick+']]),
 (900,[r+':'+k+':restore+onchain+shuffle'+m for r,k,m in [('block','single',''),('block','joint',''),('block','slow',''),('block','single','+keep'),('block','joint','+keep'),('block','single','+unnamed'),('block','joint','+unnamed'),('deadline','single',''),('deadline','joint','')]]),
 (900,['block:slow:'+m+'+'+B1 for m in 'entryshort anydelegate leak'.split()])]
if __name__=='__main__':
  import multiprocessing as mp
  J=[]
  for n,L in([(int(sys.argv[1]),sys.argv[2:])] if len(sys.argv)>1 else JOBS):
    for x in L:
      a,k,m=x.split(':');m=[z for z in m.split('+') if z];J.append((a=='block',k,[z for z in m if z not in('leak','drain')],'leak' in m,n,n//5 if 'drain' in m else 0))
  with mp.Pool() as p:
    for j,o in zip(J,p.imap(run,J)):print(j[4],*o,flush=True)
