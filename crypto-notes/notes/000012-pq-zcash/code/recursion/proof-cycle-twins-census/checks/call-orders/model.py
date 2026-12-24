# Worst-case (programmed) oracle for the game on the log and both bindings. Claim tested, under one key: a failure implies that an event has fired.
# Proof and fold are abstract: a coin is bad iff the transcript read at the call is accepted with true claims and the extractor's table fails.
# Events: B1 digest meets an older digest or name, B2 bad challenge, B3 guessed pair, B4 below.
# The simulation trapdoor lets a prover who knows a preimage of a public constant claim any root. Hitting that constant is event B4.
# B3a: guess armed at a last step; B3b: a tested call is new and matches.
import random, sys, itertools
P=7; TAU=('tau',)
IDS={0:dict(rank=0,sh=0,slots=[],hist=0),1:dict(rank=1,sh=0,slots=[{0,1,2,3}],hist=0),
     2:dict(rank=1,sh=0,slots=[{0,1,2,3},{0,1,2,3}],hist=0),3:dict(rank=0,sh=0,slots=[],hist=1)}
M=lambda i,c:(3*i+5*c+1)%P
Mt=lambda c:(2*c+4)%P
ACC0=(0,Mt(0))
class G:
  def __init__(s,O,mode,mut=(),ext='msg',keys=('K',),bits=60,rng=None):
    s.O=O;s.mode=mode;s.mut=set(mut);s.ext=ext;s.keys=keys;s.bits=bits;s.rng=rng or random
    s.log=[];s.pos={};s.byd={};s.armed=set();s.lat=set();s.ev=None;s.marks=set();s.fin=set()
  def copy(s):
    g=G(s.O,s.mode,s.mut,s.ext,s.keys,s.bits,s.rng);g.log=s.log[:];g.pos=dict(s.pos);g.byd=dict(s.byd)
    g.armed=set(s.armed);g.lat=set(s.lat);g.ev=s.ev;g.marks=set(s.marks);g.fin=set(s.fin);return g
  def val(s,z):
    if z not in s.O:s.O[z]=s.rng.getrandbits(s.bits)
    return s.O[z]
  def cls(s,z):
    t=z[0]
    if t in('hd','rec','h1','h2','hl'):return (t,)
    if t in('app','F'):return('app',)
    if z[1] not in s.keys:return None
    return z[:5] if t=='st' else z[:4]
  def names(s,z):
    t=z[0];r=[]
    if t=='st':
      n=z[4]
      if n>1 and 'state' not in s.mut:r.append((z[:4]+(n-1,),z[5]))
      if n==1:
        if 'hdname' not in s.mut:r.append((('hd',),z[6][0]))
        if z[6][3] is not None:r.append((('rec',),z[6][3]))
      if n==2 and 'capname' not in s.mut:r.append((('cap',)+z[1:4],z[6]))
    if t=='fo' and 'foldname' not in s.mut:
      for c in z[4]:
        for rk in (0,1):r.append((('st',z[1],0,rk,3),c[0]))
    if t=='h2' and 'histname' not in s.mut:r+=[(('h1',),z[1]),(('hl',),z[2])]
    return r
  def look(s,c,d):return s.byd.get((c,d))
  def chain(s,z):
    a=s.look(z[:4]+(2,),z[5]);b=a and s.look(z[:4]+(1,),a[5])
    if not b or b[5]!=z[1]:return None
    h,i,rk,lam=b[6]
    if i not in IDS or rk!=z[3] or IDS[i]['sh']!=z[2]:return None
    return b,a
  def rd(s,z):
    if z[0]=='h2':
      a=s.look(('h1',),z[1]);l=s.look(('hl',),z[2]);return a and ('H',a[1],l[1] if l else 0)
    ch=s.chain(z)
    if not ch:return None
    b,a=ch;R=None
    if s.mode=='hashed':
      r=s.look(('rec',),b[6][3])
      if not r or r[1]!=z[1] or r[2]!=b[6][1]:return None
      R=r[3]
    cap=s.look(('cap',)+z[1:4],a[6]);cols=[]
    for i in range(3):
      l=cap and s.look(('lf',)+z[1:4],cap[4][i]);cols.append(l[5] if l and l[4]==i else 0)
    return('N',b[6],R,s.O[a]%P,tuple(cols),z[6])
  def table(s,z,r):
    if not r:return None
    if r[0]=='H':return r[2] or None
    k=r[5][1] if s.ext=='msg' else s.O[z]&1
    return r[4][1+k] or None
  def tsat(s,r,W):
    if r[0]=='H':return W==('ok',r[1])
    return W is not None and sat(W,r[1],s.mode) and (s.mode!='hashed' or W==r[2])
  def bad(s,z):
    if z[0]=='h2':
      r=s.rd(z);return bool(r) and not s.tsat(r,s.table(z,r))
    if z[0]=='st' and z[4]==3:
      r=s.rd(z);return bool(r) and r[4][0]=='ok' and r[5][0]==M(r[1][1],r[3]) and not s.tsat(r,s.table(z,r))
    if z[0]=='fo':
      d=[]
      for (st,i,rk,hint) in z[4]:
        l=s.look(('st',z[1],0,rk,3),st);ch=l and s.chain(l)
        if not ch or ch[0][6][1]!=i:return False
        h=s.look(('hd',),ch[0][6][0])
        if not h or h[3]!=z[1]:return False
        d+=[h[5][1]-Mt(h[5][0]),hint-M(i,s.O[ch[1]]%P)]
      return any(x%P for x in d) and fsum(d,s.O[z]%P)==0
    return False
  def call(s,z,test=None):
    v=s.val(z)
    if z in s.pos:return v
    c=s.cls(z);e=None
    if c is not None:
      if ((c,v) in s.byd and 'dup' not in s.mut) or (c,v) in s.armed:e='B1'
      elif s.bad(z):e='B2'
      if c==('app',) and (v==0 or v==TAU):e='B4'
      if z[0]=='st' and z[4]==3 and 'B3a' not in s.mut:
        W=s.table(z,s.rd(z))
        if W and W[0]=='T':
          for (q,o) in pairs(W,s.mode):
            if q!=z and q not in s.pos:
              s.lat.add((q,o));break
    if (z,v) in s.lat:e=e or 'B3a'
    if test is not None and test==v and 'B3b' not in s.mut:e=e or 'B3b'
    s.pos[z]=len(s.log);s.log.append(z)
    if c is not None:
      s.byd.setdefault((c,v),z)
      for n in s.names(z):s.armed.add(n)
      if z[0]=='st' and z[4]==2 and 'pieces' not in s.mut:
        cap=s.look(('cap',)+z[1:4],z[6])
        if cap:
          for d in cap[4]:s.armed.add((('lf',)+z[1:4],d))
    if e and not s.ev:s.ev=e
    return v
  def check(s,ob,key):
    i,rk,root,acc,(lam,pc,u,be,no),_=ob
    if IDS[i]['rank']!=rk or acc[1]!=Mt(acc[0]):return None
    h=s.call(('hd',i,rk,key,root,acc));a=s.call(('st',key,0,rk,1,key,(h,i,rk,lam)))
    c=s.call(('cap',key,0,rk,pc));b=s.call(('st',key,0,rk,2,a,c))
    if s.call(('lf',key,0,rk,0,'ok'))!=pc[0] or u!=M(i,b%P):return None
    z=('st',key,0,rk,3,b,(u,be,no));s.call(z);return z
  def judge(s,z,path=()):   # the judge of the game reads tables off the log
    if z in path:return 'loop'
    if z in s.fin:return 'ok'
    r=s.rd(z);W=s.table(z,r)
    if not r or not s.tsat(r,W):return 'concede'
    if r[0]=='H':return 'ok'
    if 'brfirst' in s.mut and W[6] is not None:return 'concede'
    for (q,o) in pairs(W,s.mode):
      if s.call(q,o)!=o:return 'refuse'
    if W[6] is not None:return 'concede'
    for c in kids(W,s.mode):
      x=s.judge(c,path+(z,))
      if x!='ok':return x
    s.fin.add(z);return 'ok'
  def visit(s,ob,z,recs,key,mk):
    i,rk=ob[0],ob[1];lam,pc,u,be,no=ob[4];R=recs.get(z)
    if R is None:return False
    if s.mode=='hashed':
      if s.call(('rec',key,i,R),lam)!=lam:return False
    else:
      if s.call(('cap',key,0,rk,pc),None)is None:return False
      k=be if 'nobeta' not in s.mut else recs.get((z,'k'),be)
      if s.call(('lf',key,0,rk,1+k,R),pc[1+k])!=pc[1+k]:return False
    m=(s.O[z],) if 'markstate' in s.mut else (i,rk,s.O[z])+((key,) if 'markkey' in s.mut else ())
    if m in mk:return True
    mk.add(m)
    if R[0]!='T' or R[1]!=i:return False
    for (q,o) in pairs(R,s.mode):
      if s.call(q,o)!=o:return False
    for ob2,c in zip(R[5],kids(R,s.mode)):
      if not s.visit(ob2,c,recs,key,mk):return False
    return True
  def unfold(s,z,key,root,path=(),seen=None):
    seen=set() if seen is None else seen
    if z in path:return 'loop'
    r=s.rd(z);W=s.table(z,r)
    if not r or not s.tsat(r,W):return 'notable'
    if r[0]=='H':return 'ok'
    if W[2]!=key or W[3]!=root or W[6] is not None:return 'words'
    if z in seen:return 'ok'
    if any(q not in s.pos or s.O[q]!=o for q,o in pairs(W,s.mode)):return 'pair'
    ks=kids(W,s.mode)
    for j,c in enumerate(ks):
      if s.pos[c]>=s.pos[z]:return 'order'
      if j<len(W[5]):
        ob=W[5][j]
        if ob[3][1]!=Mt(ob[3][0]) or ob[5]!=M(ob[0],c[5]%P):return 'claim'
      x=s.unfold(c,key,W[5][j][2] if j<len(W[5]) else None,path+(z,),seen)
      if x!='ok':return x
    seen.add(z);return 'ok'
  def run(s,ob,recs,key='K'):
    z=s.check(ob,key)
    if not z:return 'reject'
    if s.mode=='game':
      x=s.judge(z)
      if x=='refuse':return x
      if x!='ok':return 'FAIL:'+x
    else:
      mk=set(s.marks)
      if not s.visit(ob,z,recs,key,mk):return 'reject'
      s.marks=mk
    x=s.unfold(z,key,ob[2]);return 'accept' if x=='ok' else 'FAIL:'+x
def fsum(d,c):return sum(x*pow(c,j,P) for j,x in enumerate(d))%P
# table: ('T',id,key',root,acc,children,s,hist,outs); child=(id,rank,root,acc,(lam,pieces,u,beta,nonce),hint)
def gen(W,mode,ans):
  _,i,k,root,acc,ch,s,hi,_o=W;rk=IDS[i]['rank'];ok=True;msg=[];d=[];ks=[]
  h=ans(('hd',i,rk,k,root,acc))
  for (ci,cr,cro,ca,(lam,pc,u,be,no),hint) in ch:
    hh=ans(('hd',ci,cr,k,cro,ca));a=ans(('st',k,0,cr,1,k,(hh,ci,cr,lam)));c=ans(('cap',k,0,cr,pc))
    l=ans(('lf',k,0,cr,0,'ok'));b=ans(('st',k,0,cr,2,a,c));z=('st',k,0,cr,3,b,(u,be,no));e=ans(z);ks.append(z)
    ok&=(l==pc[0] and u==hint and cr<=rk);msg.append((e,ci,cr,hint));d+=[ca[1]-Mt(ca[0]),hint-M(ci,b%P)]
  if ch:
    c=ans(('fo',k,i,rk,tuple(msg)))%P;want=(c,(Mt(c)+fsum(d,c))%P)
  else:want=ACC0
  if IDS[i]['hist']:
    a=ans(('h1',hi[0]));z=('h2',a,hi[1]);ans(z);ks.append(z)
  dp=ch[0][2] if i==1 else ans(('app',i,tuple(c[2] for c in ch),hi and hi[0]))
  br=s is not None and ans(('F',s))==TAU
  return h,ok and (root==dp if s is None else br),want,ks
_c={}
def parse(W,mode):
  if W not in _c:
    it=iter(W[8]);ps=[]
    def ans(q):
      o=next(it);ps.append((q,o));return o
    r=gen(W,mode,ans);_c[W]=(ps,r)
  return _c[W]
pairs=lambda W,m:parse(W,m)[0]
kids=lambda W,m:parse(W,m)[1][3]
def sat(W,x,mode):
  if W[0]!='T' or W[1]!=x[1] or IDS[W[1]]['rank']!=x[2] or len(W[5])!=len(IDS[W[1]]['slots']):return False
  h,ok,want,_=parse(W,mode)[1];return ok and h==x[0] and want==W[4]
# ---- honest prover on a lazy oracle
def prove(g,i,ch,recs,key='K',n=0):
  rk=IDS[i]['rank'];hi=None
  if IDS[i]['hist']:hi=(('stm',n),g.call(('hl',('ok',('stm',n)))))
  W0=('T',i,key,None,None,tuple(ch),None,hi,())
  _,_,acc,_=gen(W0,g.mode,lambda q:g.call(q) if q[0]!='hd' or q[4] is not None else 0)
  root=ch[0][2] if i==1 else g.call(('app',i,tuple(c[2] for c in ch),hi and hi[0]))
  outs=[];W1=('T',i,key,root,acc,tuple(ch),None,hi,())
  gen(W1,g.mode,lambda q:(outs.append(g.call(q)),outs[-1])[1]);W=W1[:8]+(tuple(outs),)
  lam=g.call(('rec',key,i,W)) if g.mode=='hashed' else None
  pc=tuple(g.call(('lf',key,0,rk,j,x)) for j,x in enumerate(('ok',W,W)))
  a=g.call(('st',key,0,rk,1,key,(outs[0],i,rk,lam)));c=g.call(('cap',key,0,rk,pc));b=g.call(('st',key,0,rk,2,a,c))
  u=M(i,b%P);z=('st',key,0,rk,3,b,(u,0,n));g.call(z);recs[z]=W
  return (i,rk,root,acc,(lam,pc,u,0,n),u)
# ---- programmed structures: any digraph, chosen digests, chosen defects
def build(rng,mode,ext,graph,defect=None,share=0.0):
  O={};pool=[];n=len(graph)
  def dg():
    if pool and rng.random()<share:return rng.choice(pool)
    v=rng.getrandbits(40);pool.append(v);return v
  ids=[(rng.choice([0,3]) if not g else len(g)) for g in graph]
  D=[{k:dg() for k in 'habcelmnf'} for _ in graph];l0={0:dg(),1:dg()}
  root=[None]*n;R0=dg()
  for v in range(n):root[v]=dg() if ids[v]!=1 else None
  for v in range(n):
    w=v;seen=set()
    while ids[w]==1 and w not in seen:seen.add(w);w=graph[w][0]
    if root[v] is None:root[v]=root[w] if root[w] is not None else R0
  dv=rng.randrange(n);be=[rng.randrange(2) for _ in graph]
  if ext=='val':be=[D[v]['e']&1 for v in range(n)]
  acc=[((D[v]['f']%P,Mt(D[v]['f']%P)) if graph[v] else ACC0) for v in range(n)]
  u=[M(ids[v],D[v]['b']%P) for v in range(n)]
  if defect=='hint' and dv:
    u[dv]=(u[dv]+1)%P
    for v in range(n):
      if dv in graph[v] and graph[v].count(dv)==1:
        D[v]['f']-=D[v]['f']%P;acc[v]=(0,Mt(0))
  if defect=='acc' and dv and graph[dv]:
    acc[dv]=(acc[dv][0],(acc[dv][1]+1)%P);w=graph[dv][0];c=D[dv]['f']%P
    if w and w!=dv and c and graph[dv].count(w)==1:u[w]=(u[w]+pow(c,-1,P))%P
    for v in range(n):
      if len(graph[v])==2 and graph[v][1]==dv and graph[v][0]!=dv and v!=dv:
        D[v]['f']-=D[v]['f']%P;acc[v]=(0,Mt(0))
  if defect=='eqstate':
    lo=[v for v in range(n) if not graph[v]];hi_=[v for v in range(n) if graph[v]]
    if lo and hi_:
      dv=rng.choice(lo);D[dv]['e']=D[rng.choice(hi_)]['e']
      if ext=='val':be[dv]=D[dv]['e']&1
  ob=[(ids[v],IDS[ids[v]]['rank'],root[v],acc[v],(D[v]['l'] if mode=='hashed' else None,(l0[IDS[ids[v]]['rank']],D[v]['m'],D[v]['n']),u[v],be[v],v),u[v]) for v in range(n)]
  for v in range(n):
    i,rk=ob[v][:2];O[('lf','K',0,rk,0,'ok')]=l0[rk]
    h=O.setdefault(('hd',i,rk,'K',root[v],acc[v]),D[v]['h']);a=O.setdefault(('st','K',0,rk,1,'K',(h,i,rk,ob[v][4][0])),D[v]['a'])
    c=O.setdefault(('cap','K',0,rk,ob[v][4][1]),D[v]['c']);b=O.setdefault(('st','K',0,rk,2,a,c),D[v]['b']);O.setdefault(('st','K',0,rk,3,b,(u[v],be[v],v)),D[v]['e'])
    D[v]['z']=('st','K',0,rk,3,b,(u[v],be[v],v));D[v]['h']=h
  recs={}
  for v in range(n):
    i,rk=ob[v][:2];hi=None;s=None;k='K';ro=root[v]
    if IDS[i]['hist']:
      hi=(('stm',v),dg());O[('hl',('ok' if not(defect=='hist' and v==dv) else 'no',('stm',v)))]=hi[1]
    if defect in('branch','branchlie') and v==dv:
      s=v;O[('F',s)]=TAU if defect=='branch' else dg()
    if defect=='key' and v==dv:k='K2'
    if defect=='root' and v==dv and i!=1:ro=dg()
    outs=[]
    def ans(q):
      if q not in O:
        if q[0]=='fo':O[q]=D[v]['f']
        elif q[0]=='app':O[q]=ro
        elif q[0]=='hd' and not outs:O[q]=D[v]['h']
        elif q[0]=='lf':O[q]=l0[q[3]]
        elif q[0]=='st' and q[4]==2:O[q]=O.get(('st','K')+q[2:],dg())
        else:O[q]=dg()
      o=TAU if q[0]=='F' else O[q]
      if defect in('lie','eqstate') and v==dv and q[0]=='app':O[q]=dg()
      outs.append(o);return o
    W=('T',i,k,ro,acc[v],tuple(ob[w] for w in graph[v]),s,hi,())
    gen(W,mode,ans);W=W[:8]+(tuple(outs),)
    junk=('J',v);mem=[junk,junk];mem[be[v]]=W
    if defect in('junk','hint') and v==dv:mem[be[v]]=junk
    for j in(0,1):O.setdefault(('lf','K',0,rk,1+j,mem[j]),ob[v][4][1][1+j])
    if defect=='twin' and v==dv:O[('lf','K',0,rk,1+be[v],junk)]=ob[v][4][1][1+be[v]]
    if mode=='hashed':O.setdefault(('rec','K',i,W),D[v]['l'])
    recs[D[v]['z']]=W
    if defect=='two' and v==dv and mode=='committed' and i==0:   # Ext's member lies, the other member is shown
      L=W[:8]+((W[8][0],W[8][1]),);L=L[:7]+(('x',),)+L[8:]
      pc=ob[v][4][1];del O[('lf','K',0,rk,1+be[v],W)];O.pop(('lf','K',0,rk,2-be[v],junk),None)
      O[('lf','K',0,rk,1+be[v],L)]=pc[1+be[v]];O[('lf','K',0,rk,2-be[v],W)]=pc[2-be[v]];recs[(D[v]['z'],'k')]=1-be[v]
  return O,ob,recs
def dfs(O,ob,recs,mode,ext,mut,cap=200000):
  cells=list(O);seen=set();st=[G(O,mode,mut,ext)];res={};wit=None
  while st and len(seen)<cap:
    g=st.pop();t=g.copy();x=t.run(ob[0],recs);k=(x,t.ev is not None);res[k]=res.get(k,0)+1
    if x.startswith('FAIL') and not t.ev and not wit:wit=(x,[z[0]+str(z[4] if z[0]in('st','lf') else '') for z in t.log])
    for z in cells:
      if z in g.pos:continue
      h=g.copy();h.call(z)
      if h.ev:continue
      last=tuple(q for q in h.log if q[0]=='h2' or(q[0]=='st' and q[4]==3))
      key=(frozenset(h.pos),frozenset(h.lat),last)
      if key not in seen:seen.add(key);st.append(h)
  return res,wit,bool(st)
