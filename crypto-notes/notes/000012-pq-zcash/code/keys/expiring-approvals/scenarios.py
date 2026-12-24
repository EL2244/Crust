# Fixed scenarios on the wallet model, for both rules. In revive and stale, onchain is the one-block rule; rows without it are controls.
from wallet_model import *
def sk(C,n):
  for _ in range(n):C=B(C)
  return C
def full(w,t,C):
  while len(t.pr)<w.t:
    z=w.press(t,C)
    if z!='ok':return z
  return 'ok'
# a second session of one request is approved on another view
def revive(A,kind,M,rival,dlg,n=200):
  c=K.Counter()
  for sd in range(n):
    w=W(sd,A,kind,set(M)|{'shuffle'});f=w.tip;nn=N(30,1);w.tip=sk(B(f,[T([],nn)]),w.r.randint(27,34));w.debts=[[9,0]]
    if rival:f=w.tip.at(f.h+1)
    for _ in range(60):
      w.ses=[];a=w.build(0,w.tip,0,0,1);b=w.build(0,w.tip,0,0,1,rq=a.rq)
      if a.ins==[nn] and nn not in b.ins and a.B.h<=b.B.h:break
    else:continue
    full(w,a,w.tip);w.prove(a,w.tip,dlg,1)
    S=B(f,[T([nn],None)]) if rival else f
    S=sk(S,w.tip.h-S.h+1);w.side=[S];z=full(w,b,S);c[z]+=1
    if z=='ok' and w.prove(b,w.tip,dlg,1):w.oracle();c['double']+=any(w.dbl.values())
  return dict(c)
for rival in(0,1):
  for A in(0,1):
    for k in('single','shared','joint','slow'):
      for M in([],['reached'],['onchain']):print('revive rival',rival,'block' if A else 'deadline',k,M,revive(A,k,M,rival,0))
# least and greatest number of blocks after an honest build: last execution (hor), entry dead, all debts paid; dlg = a delegate holds the witness, rest = restored host
def blocks(A,kind,sc,leak=False):
  o=[]
  for sd in range(120):
    w=W(sd,A,kind,set(),leak);w.debts=[[9,0]];T0=w.tip.h;t=w.build(0,w.tip,0,0,1);full(w,t,w.tip)
    if not w.prove(t,w.tip,'dlg' in sc,'drop' in sc):continue
    if 'rest' in sc:w.logs=[[],[],[]]
    if 'hor' in sc:
      C=w.tip
      while w.opts(t,C):C=B(C)
      o.append(C.h-T0)
    elif 'dead' in sc:
      C=w.tip;e=w.ents(0,C,1)[0]
      while w.stat(e,C,g(C.h-10))=='p':C=B(C)
      o.append(C.h-T0)
    else:o.append(w.drain())
  return min(o),max(o)
for k in('single','joint','slow'):
  for sc in('hor','hor dlg','dead','dead rest','drop','evict','evict dlg','evict rest','evict dlg rest'):print('blocks',k,sc,'deadline',blocks(0,k,sc),'block',blocks(1,k,sc))
print('blocks slow leak hor dlg',blocks(0,'slow','hor dlg',1),blocks(1,'slow','hor dlg',1),'evict dlg',blocks(0,'slow','evict dlg',1),blocks(1,'slow','evict dlg',1))
for A in(0,1):
 for k in('shared','slow'):
  o=[]
  for sd in range(60):
    d=0
    while d<400:
      w=W(sd,A,k,set());w.debts=[[9,0]];t=w.build(0,w.tip,0,0,1);w.press(t,w.tip);w.tip=sk(w.tip,d);w.press(t,w.tip);w.prove(t,w.tip,0,0)
      if not w.pool:break
      d+=1 if k=='shared' else 8
    o.append(d)
  print('first quorum delay not relayed','block' if A else 'deadline',k,min(o),max(o))
# the second session is approved on a stale prefix
def stale(A,kind,M,n=200):
  c=K.Counter()
  for sd in range(n):
    w=W(sd,A,kind,set(M));f=w.tip;w.tip=sk(B(f,[T([],N(600,1)),T([],N(600,1))]),w.r.randint(27,34));w.debts=[[1000,0]]
    w.tip=sk(B(w.tip,[T([],N(2000,1))]),9);a=w.build(0,w.tip,0,0,1)
    w.tip=sk(w.tip,8);b=w.build(0,w.tip,0,0,1,rq=a.rq)
    if set(a.ins)&set(b.ins):c['share']+=1;continue
    while len(a.pr)<w.t:w.press(a,w.tip)
    w.prove(a,w.tip,0,0)
    z=w.press(b,f) # stale prefix of the same chain, no fork
    if z=='ok' and w.t==2:z=w.press(b,w.tip if kind=='slow' else f)
    c[z]+=1
    if z=='ok' and w.prove(b,w.tip,0,0):
      w.oracle();c['double']+=any(w.dbl.values());C=w.mine(w.tip,False,1);c['honest_miner']+=a in C.ex and b in C.ex
  return dict(c)
for A in(0,1):
  for k in('single','shared','joint','slow'):
    for M in([],['noaddress'],['reached'],['onchain','noaddress']):print('stale','block' if A else 'deadline',k,M,stale(A,k,M))
# three builds in a line, the entry of the first is lost
def lost(A,M,rival,gap,dlg,n=150):
  c=K.Counter()
  for sd in range(n):
    w=W(sd,A,'single',set(M)|{'onchain'});a,b=N(600,1),N(700,1);w.tip=sk(B(w.tip,[T([],a),T([],b),T([],N(5000,1))]),20);w.debts=[[590,0]]
    t1=w.build(0,w.tip,0,0,1);w.press(t1,w.tip);w.prove(t1,w.tip,dlg,1)
    w.debts[0][0]=1200;t2=w.build(0,w.tip,0,0,1);assert t2.ins==[a,b];w.press(t2,w.tip);w.prove(t2,w.tip,0,1);w.logs[0].pop(0)
    if rival:w.tip=B(w.tip,[T([b],None)])
    w.tip=sk(w.tip,gap);w.M.add('armed');w.debts[0][0]=600;t3=w.build(0,w.tip,0,0,1)
    if type(t3)is str:c[t3]+=1;continue
    w.press(t3,w.tip);w.prove(t3,w.tip,0,1);C=w.mine(w.tip,True,1);c['both_nofork']+=t1 in C.ex and t3 in C.ex;w.oracle();c['both']+=w.dbl.get((t1,t3),0)>0
  return dict(c)
for M,rv in((['oneinput'],0),(['skip'],1),(['skip','expired'],1),([],0),([],1)):
  for gap in(18,40,58,75,90,110):print('lost',M,rv,gap,'deadline',lost(0,M,rv,gap,1),'block',lost(1,M,rv,gap,1))
