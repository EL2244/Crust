# The fee-note protocol on free terms (code) beside its leak function on names.
# Tests: a mask meets one plaintext, the closure equals the table of openings, both runs branch alike, equal leak gives equal view.
# usage: term_model.py SCHEDULES SECRETS MUTANTS LAMBDA DROPPED PROFILES   ("-" for an empty list)
# thin = short payment, fat = long payment, bat = channel note, pubin = single-use transparent input, tk = tag key, sh = shared key of the KEM; a ciphertext is opaque until its key and coin are both known
import random, sys, hashlib, collections
MU=set(sys.argv[3].split(',')) if len(sys.argv)>3 else set()
C=3;E=2;AD=1;Q=3;KEYM='keys' in MU;jd=lambda *a:0 if 'dedupe' in MU else a;LAM=int(sys.argv[4]) if len(sys.argv)>4 else 2
class W:
  def __init__(s): s.t={};s.k=[];s.mp={}
  def mk(s,*a):
    i=s.t.get(a)
    if i is None: i=len(s.k);s.t[a]=i;s.k.append(a)
    return i
w=None
def N(v):return w.mk('n',v)
def K0(v):return w.mk('c',v)
def At(v):return w.mk('a',v)
def H(t,*a):return w.mk('H',t,*a)
def P(x):return w.mk('P',x)          # a short word read when made
def Tu(*a):return w.mk('T',*a)
def M(t,*y):
  p=Tu(*y); o=w.mp.setdefault(t,p)
  if o!=p: w.two=True
  return w.mk('M',t,p)
def un(t,s,n):
  k=w.k[s]
  if k[0]=='M' and k[1]==t: return list(w.k[k[2]][1:])
  if k[0]=='X' and w.k[k[1]][1]==t: return [k[2]]      # mauled by a known difference
  return [H('junk',t,s,N(i)) for i in range(n)]
def num(x): k=w.k[x]; return k[1] if k[0]=='n' else None
def EK(kd):return w.mk('ek',kd)
def CT(e,m):return w.mk('ct',e,m)
def SH(e,m):return w.mk('sh',e,m)
def dec(kd,c):
  k=w.k[c]
  return SH(k[1],k[2]) if k[0]=='ct' and k[1]==EK(kd) else H('rej',kd,c)
def kids(i):
  k=w.k[i]
  return k[2:] if k[0]=='H' else () if k[0] in 'nca' else (k[1],) if k[0]=='Pc' else k[1:]
def closure(shown,extra=()):
  U=[];seen=set();st=list(shown)+list(extra)
  while st:
    i=st.pop()
    if i in seen: continue
    seen.add(i);U.append(i);st.extend(kids(i))
  U.sort();kn=set(shown);op=set();ch=True
  while ch:
    ch=False
    def add(x):
      nonlocal ch
      if x not in kn: kn.add(x);ch=True
    for i in U:
      k=w.k[i];c=k[0]
      if c in('n','c','P','Pc'): add(i)
      elif c=='a': pass
      elif c=='T':
        if i in kn:
          for x in k[1:]: add(x)
        elif all(x in kn for x in k[1:]): add(i)
      elif c=='H':
        if i not in op and all(x in kn for x in k[2:]): op.add(i);add(i);ch=True
      elif c=='M':
        if i in kn and k[1] in op: add(k[2])
      elif c=='ek':
        if k[1] in kn: add(i)
      elif c=='ct':
        if k[1] in kn and k[2] in kn: add(i)
        if i in kn and w.k[k[1]][1] in kn: add(k[2])
      elif c=='sh':
        if k[1] in kn and k[2] in kn: add(i)
  return kn,op
def canon(view,kn,op):
  hd={};memo={}
  def h(i): return hd.setdefault(i,len(hd))
  def f(i):
    if i in memo: return memo[i]
    k=w.k[i];c=k[0]
    if c in 'nc': r=k
    elif c=='T': r=('T',)+tuple(f(x) for x in k[1:])
    elif c=='H' and i in op: r=('H',k[1])+tuple(f(x) for x in k[2:])
    elif c=='M' and k[1] in op: r=('M',f(k[1]),f(k[2]))
    elif c=='P' and k[1] in op: r=('P',f(k[1]))
    elif c=='ek' and k[1] in kn: r=('ek',f(k[1]))
    elif c=='ct' and k[1] in kn and k[2] in kn: r=('ct',f(k[1]),f(k[2]))
    elif c=='ct' and 'ctkey' in MU: r=('ct',f(k[1]),('h',h(i)))      # a KEM whose ciphertexts show their key
    elif c=='sh': r=('sh',f(k[1]),f(k[2]))
    else: r=('h',h(i))
    r=hashlib.blake2b(repr(r).encode(),digest_size=10).hexdigest();memo[i]=r;return r
  return hashlib.blake2b(repr([(a,[f(x) for x in b]) for a,b in view]).encode(),digest_size=12).hexdigest()
# ---- objects on terms
class Acc:
  def __init__(s,i):
    s.i=i;s.sk=At(('sk',i));s.vr=H('vr',s.sk);s.avk=H('avk',H('hv',s.vr),H('root',s.sk));pr=H('pr',s.vr)
    s.nk,s.ik,s.ovk,s.ck,s.hk=[H(t,pr) for t in('nk','ik','ovk','ck')]+[H('hk',s.vr)];s.cl={}
  def tk(s,c): return H('tk',s.ik,w.mk('Pc',s.ik,c))
  def cls(s,j,R):
    if j not in s.cl: s.cl[j]=R.randrange(Q)
    return s.cl[j]
  def addr(s,j,R):
    be=H('beta',s.ik,j);kd=H('kd',s.ik,j if 'kdcls' not in MU else w.mk('Pc',s.ik,s.cls(j,R)))
    return Ad(H('pk',H('ak',s.avk,be),H('nh',s.nk)),j,s.tk(s.cls(j,R)),EK(kd),kd,be)
  def own(s,i,g,psi,v):
    j=P(H('O',s.ck,N(i),g));be=H('kb',s.vr,j);return Nt(s.avk,be,H('kn',s.vr,j),H('O',s.ck,N(i+1),g),psi,v)
class Ad:
  def __init__(s,pk,j,tk,ek,kd=None,be=None):
    s.pk,s.j,s.tk,s.ek,s.kd,s.be=pk,j,tk,ek,kd,be;s.he=H('he',ek);s.dg=H('dg',j,tk,s.he);s.fp=H('fp',pk,s.dg)
def cmf(rcm,pk,psi,v): return H('cm',H('kap',rcm,pk),psi,v)
class Nt:
  def __init__(s,avk,be,nk,rcm,psi,v):
    s.be,s.nk,s.rcm,s.psi,s.v=be,nk,rcm,psi,v;s.ak=H('ak',avk,be);s.pk=H('pk',s.ak,H('nh',nk));s.kap=H('kap',rcm,s.pk)
    if psi is not None: s.cm=H('cm',s.kap,psi,N(v));s.mk=H('mk',nk,s.ak,rcm,psi)
def nf(mk,e):return H('nf',mk,N(e))
def link(ovk,fp): x=H('chi',ovk,fp);return x,H('K',fp,x)
def note(K,fp,pk,pad,v,x,t):
  k=H('k',K,pad);rc=H('rcm',k,fp,v,x,t);cm=cmf(rc,pk,pad,v);return k,rc,cm
def bw(K,cm,x,i): return H('T',K,N(i)) if(i==0 and 'statnk' in MU)or(i==1 and 'statr' in MU) else H('T',K,N(i),cm,N(x))
def tau(k,nu):return H('tau',k,nu)
def entry(a,A,r,pl,K,chi,o,k,cm,v,x,t,m,ovk,j=None,tk=None):
  Nr=H('N',A,N(r));tk=tk or a.tk;c=CT(a.ek,m);sh=SH(a.ek,m)
  return [tau(tk,P(Nr)),M(H('p2',tk,Nr),j or a.j),M((H('p6',sh,Nr) if 'pltk' not in MU else H('px',tk,Nr)),N(pl)),M(H('p2',ovk,Nr),N(pl)),M(H('me',k,cm),N(v),N(x),N(t)),
    M(H('T',K,N(3),cm) if 'seal0' not in MU else H('T',K,N(3)),o),M(H('mu',cm,sh,c),chi),M(H('ms',ovk,cm),a.pk,a.dg),c]
class Body: pass
def nu(b,r): return b.ov.get(r) or P(H('N',b.A[-1],N(r)))
def rd(K,fp,pk,e,cm,pad):
  k=H('k',K,pad);v,x,t=un(H('me',k,cm),e,3);rc=H('rcm',k,fp,v,x,t)
  return (num(v),num(x),rc) if cmf(rc,pk,pad,v)==cm else None
class St:
  def __init__(s): s.F=set();s.dig={};s.aud=0;s.mark=set();s.used=set();s.paid=set();s.lock=[];s.hdr=[]
  def cp(s):
    t=St();t.F=set(s.F);t.dig=dict(s.dig);t.aud=s.aud;t.mark=set(s.mark);t.used=set(s.used);t.paid=set(s.paid);t.lock=list(s.lock);t.hdr=list(s.hdr);return t
# facts: ('nf',h,bi,place) ('ent',h,bi,r) ('cel',h,bi,place); bi = index of the body in G.bodies
def derive_T(G,o,F):   # the code, on terms
  a=G.acc[o];got={n.cm:(n,0) for n in G.mint[o]};sp=set();lk=[];bats=[];need=[];paid=set();cred=[];old=[]
  for h,bi in sorted({(f[1],f[2]) for f in F if f[0]!='cel'}):
    b=G.bodies[bi];m=h//E;A=b.A[-1];n=len(b.pairs)
    wd={b.pairs[f[3]][m-b.e]:f[3] for f in F if f[0]=='nf' and f[1:3]==(h,bi)}
    es=sorted(f[3] for f in F if f[0]=='ent' and f[1:3]==(h,bi))
    if 'at0all' in MU or any(nf(l['mk'],m)==b.pairs[0][m-b.e] for l in lk): wd[b.pairs[0][m-b.e]]=0
    ins={wd[nf(g.mk,m)]:g for g,_ in got.values() if nf(g.mk,m) in wd}
    mine=bool(ins) or any(b.ents[r-1][0]==tau(a.ck,nu(b,r)) for r in es)
    hit=[l for l in lk if wd.get(nf(l['mk'],m))==0 and n>2 and (l['j'] is None or m<=l['x'])]
    pl=lambda x:(num(x) if num(x) is not None and num(x)<n else 0)
    jobs=[(pl(un(H('p7',l['K'],A),b.slot[0],1)[0]),b.slot[1],(lambda cm,l=l:l),jd(0,l['j'] is None)) for l in hit]
    for r in es:
      e=b.ents[r-1];Nr=H('N',A,N(r))
      for u in range(Q):
        if tau(a.tk(u),nu(b,r))==e[0]:
          j=un(H('p2',a.tk(u),Nr),e[1],1)[0];d=a.addr(j,G.R2);sh=dec(d.kd,e[8])
          def acc(cm,d=d,u=u,e=e,j=j,sh=sh):
            if a.cls(j,G.R2)!=u and 'nocls' not in MU: return None
            x=un(H('mu',cm,sh,e[8]),e[6],1)[0];K=H('K',d.fp,x)
            return dict(K=K,fp=d.fp,pk=d.pk,j=j,be=d.be,o=un(H('T',K,N(3),cm) if 'seal0' not in MU else H('T',K,N(3)),e[5],1)[0])
          if 'skipcel' in MU and a.cls(j,G.R2)!=u: continue
          jobs.append((pl(un((H('p6',sh,Nr) if 'pltk' not in MU else H('px',a.tk(u),Nr)),e[2],1)[0]),e[4],acc,jd(r,False)))
      if mine and e[0]!=tau(a.ck,nu(b,r)):
        def out(cm,e=e):
          pk,dg=un(H('ms',a.ovk,cm),e[7],2);fp=H('fp',pk,dg);return dict(K=link(a.ovk,fp)[1],fp=fp,pk=pk,j=None,o=H('ak',a.avk,H('O',a.ck,N(0),fp)))
        jobs.append((pl(un(H('p2',a.ovk,Nr),e[3],1)[0]),e[4],out,jd(r,True)))
    rc=un(H('p7',a.ck,A),b.rec,4)
    nd=[('cel',h,bi,y[0],y[3]) for y in jobs]+([('cel',h,bi,pl(rc[2]),jd(-1,0))]+[('ent',h,bi,r) for r in range(1,len(b.ents)+1)] if mine else [])
    need+=[y for y in nd if y not in F];sp|={g.cm for g in ins.values()};old+=[(l['mk'],l['h'],l['x'],h) for l in hit if l['j'] is not None];lk=[l for l in lk if l not in hit]
    for q,e,f,u in jobs:
      if('cel',h,bi,q,u) not in F: continue
      cm,pad=b.pairs[q];l=f(cm)
      z=l and rd(l['K'],l['fp'],l['pk'],e,cm,pad)
      if not z: continue
      v,x,r=z
      if l['j'] is not None:
        got.setdefault(cm,(Nt(a.avk,l['be'],a.nk,r,pad,v),h));paid.add(a.cl[l['j']]);cred.append((bi,q))
      if x: lk.append(dict(l,v=v,cm=cm,x=x,h=h,bi=bi,q=q,mk=H('mk',bw(l['K'],cm,x,0),l['o'],bw(l['K'],cm,x,1),A)))
    if not mine or('cel',h,bi,pl(rc[2]),jd(-1,0)) not in F or num(rc[0]) is None: continue
    cm,g=b.pairs[pl(rc[2])];wv=num(rc[0])-b.fee
    for t in(a.own(1,g,g,num(rc[1])),a.own(3,g,A,wv)):
      if t.cm in(cm,b.chg): got.setdefault(t.cm,(t,h))
    lo=(n-1)//C*C;bs=[ins[u].be if u in ins else H('O',a.ck,N(5),rc[3],N(u-lo+1)) for u in range(lo,lo+C)]
    for l in lk:
      if l['j'] is None and l['bi']==bi:
        t=Nt(a.avk,H('O',a.ck,N(0),l['fp']),bw(l['K'],l['cm'],l['x'],0),bw(l['K'],l['cm'],l['x'],1),A,wv)
        if t.cm==b.chg:
          got.setdefault(t.cm,(t,h));ga=H('gam',H('O',a.ck,N(5),rc[3],N(0)));aks=[H('ak',a.avk,y) for y in bs]
          if H('A',H('rk',ga,*aks),rc[3])==A: bats.append((l['fp'],t.cm,min(l['x'],h//E+2+LAM),h,[l['cm'],N(l['x']),ga,bs[0],rc[3]]+aks))
  ob={l['mk'] for l in lk};wa=[(l['mk'],l['h'],l['x'] if l['j'] is not None else l['h']//E+2+LAM) for l in lk if(l['j'] is not None or 'tryown' in MU) and not('best' in MU and any(y['j']==l['j'] and y['v']>l['v'] for y in lk))]
  ask=[(g.mk,h,-(h//E+2+LAM) if g.mk in ob and not KEYM else 99) for c,(g,h) in got.items() if c not in sp and(g.v or 'nozero' not in MU)]+wa*KEYM
  return dict(old=old*(not KEYM),wa=wa*(not KEYM),got=got,sp=sp,bats=bats,need=need,paid=paid,ask=ask,cred=cred)
def derive_N(G,o,F):   # the leak function, on names and marks only
  got={('mint',o,i):0 for i in range(len(G.mint[o]))};sp=set();lk=[];bats=[];need=[];paid=set();cred=[];old=[]
  for h,bi in sorted({(f[1],f[2]) for f in F if f[0]!='cel'}):
    b=G.bodies[bi];m=h//E;nm=b.nm;n=len(nm['pl'])
    wd={nm['pl'][f[3]][1]:f[3] for f in F if f[0]=='nf' and f[1:3]==(h,bi)}     # class of the spent note
    es=sorted(f[3] for f in F if f[0]=='ent' and f[1:3]==(h,bi))
    if nm['pl'][0][0]=='sp' and('at0all' in MU or any(l['c']==nm['pl'][0][1] for l in lk)): wd[nm['pl'][0][1]]=0
    ins=[g for g in got if g[:3] in wd];mine=bool(ins) or any(nm['row'][r]==(o,'ck') for r in es);own=nm['o']==o
    hit=[l for l in lk if wd.get(l['c'])==0 and n>2 and(not l['in'] or m<=l['x'])]
    jobs=[]
    for l in hit:
      t=nm['thin'];ok=t and t['link']==l['link'];jobs.append((t['q'] if ok else 0,t if ok and t['ok'] else None,l['in'],jd(0,not l['in'])))
    for r in es:
      t=nm['ent'][r];ro=nm['row'][r]
      if ro and ro[0]==o and ro[1]!='ck': jobs.append((t['q'] if t and t['to']==o and t['pl'] else 0,t if t and t['to']==o and t['ok'] and t['cl']==ro[1] else None,True,jd(r,False)))
      if mine and ro!=(o,'ck'): t=t and own and t.get('out',t);jobs.append((t['q'] if t else 0,t or None,False,jd(r,True)))
    pc=nm['pc'] if own else 0
    nd=[('cel',h,bi,y[0],y[3]) for y in jobs]+([('cel',h,bi,pc,jd(-1,0))]+[('ent',h,bi,r) for r in range(1,len(nm['ent'])+1)] if mine else [])
    need+=[y for y in nd if y not in F];sp|=set(ins);old+=[(l['c'],l['h'],l['x'],h) for l in hit if l['in']];lk=[l for l in lk if l not in hit]
    for q,t,i,u in jobs:
      if('cel',h,bi,q,u) not in F or not t: continue
      if i: got.setdefault(t.get('nt') or('out',nm['P'],q),h);paid.add(t['cl']);cred.append((bi,q))
      if t['x']: lk.append({'link':t['link'],'in':i,'x':t['x'],'h':h,'bi':bi,'c':('fee',nm['P'],0) if t['real'] or(own and not i) else('ph',bi,q)})
    if not(mine and own) or('cel',h,bi,pc,jd(-1,0)) not in F: continue
    got.setdefault(('out',nm['P'],pc),h);fe=('fee',nm['P'],0,b.fee)
    if not nm['x']: got.setdefault(fe,h)
    elif any(not l['in'] and l['bi']==bi for l in lk):
      got.setdefault(fe,h);lo=(n-1)//C*C
      if all(nm['pl'][u][0]=='out' or any(g[:3]==nm['pl'][u][1] for g in ins) for u in range(lo,n)): bats.append((nm['lead'],fe,min(nm['x'],h//E+2+LAM),h))
  ob={l['c'] for l in lk};wa=[(l['c'],l['h'],l['x'] if l['in'] else l['h']//E+2+LAM) for l in lk if l['in'] or 'tryown' in MU];ask=[(g[:3],h,-(h//E+2+LAM) if g[:3] in ob and not KEYM else 99) for g,h in got.items() if g not in sp]+wa*KEYM
  return dict(old=old*(not KEYM),wa=wa*(not KEYM),got=got,sp=sp,bats=bats,need=need,paid=paid,ask=ask,cred=cred)

class Nm:
  def __init__(s,x): s.x=x
class Diff(Exception): pass
def eq(a,b,s):
  if a!=b: raise Diff(s+' %r %r'%(a,b))
class Tape(random.Random):
  def __init__(s,seed,fl=None): s.b=random.Random(seed);s.k=0;s.fl=fl or(-1,0)
  def random(s):
    s.k+=1;x=s.b.random();return s.fl[1] if s.k==s.fl[0] else x
  def _randbelow(s,n): return int(s.random()*n)
class Game:
  def __init__(G,seed,prof,sv=0,so=0,fl=(0,0,0)):
    global w; w=W();w.two=False;G.Rv=Tape(seed*9+sv,fl[1]);G.Ro=Tape(seed*7+so,fl[2]);G.poor=[];G.Rs=random.Random(1);G.R=Tape(seed,fl[0]);G.R2=random.Random(seed+7);G.prof=prof
    G.acc=[Acc(i) for i in range(3)];G.view=[];G.L=[];G.bodies=[];G.seen=[];G.chain=[[]];G.ids=[0];G.nb=1;G.plans=[];G.ad=[];G.held=[]
    G.mint=[[Nt(a.avk,H('kb',a.vr,K0(('d',a.i,i))),H('kn',a.vr,K0(('d',a.i,i))),H('kr',a.ck,K0(('d',a.i,i))),K0(('psi',a.i,i)),30) for i in range(3)] for a in G.acc]
    G.cm={n.cm:('mint',o,i) for o in range(3) for i,n in enumerate(G.mint[o])};G.st=[[St()] for _ in G.acc];G.rev=set();G.z=0;G.hc=0;G.log=[]
  def b(G): return max(len(G.chain)-1-AD,0)
  def show(G,a,ts,l): G.view.append((a,list(ts)));G.L.append((a,l))
  def kn(G,extra=()): return closure([x for _,t in G.view for x in t],extra)
  def stand(G,s):
    s=s.cp();f=0
    while f<len(s.hdr) and f<=G.b() and s.hdr[f]==G.ids[f]: f+=1
    s.F={y for y in s.F if y[1]<f};s.dig={h:d for h,d in s.dig.items() if h<f};s.aud=min(s.aud,max(f-1,0)//E);s.hdr=s.hdr[:f];return s
  def pick(G,o):
    l=G.st[o];return l[-1] if G.R.random()>G.prof['loss'] else G.R.choice(l)
  def both(G,o,F):
    t,n=derive_T(G,o,F),derive_N(G,o,F)
    eq({G.cm[c]:h for c,(_,h) in t['got'].items()},n['got'],'got');eq({G.cm[c] for c in t['sp']},n['sp'],'sp');eq(t['need'],n['need'],'need');eq(t['cred'],n['cred'],'cred')
    eq([(G.cm[y[1]],y[2]) for y in t['bats']],[(y[1],y[2]) for y in n['bats']],'bats');eq([y[1:] for y in t['ask']],[y[1:] for y in n['ask']],'ask');eq(t['paid'],n['paid'],'paid');eq([y[1:] for y in t['wa']],[y[1:] for y in n['wa']],'wa');return t,n
  def full(G,i): a=G.ad[i][0];G.held.append(i);G.rev.add(('full',i));G.show('full',[a.pk,a.j,a.tk,a.ek]+([N(G.ad[i][2])] if 'pubcl' in MU and G.ad[i][1] is not None else []),('A',i))
  def issue(G,o,toC):
    s=G.pick(o).cp();a=G.acc[o];fr=[u for u in range(Q) if u not in s.used|s.paid] or [u for u in range(Q) if u not in s.paid] or list(range(Q))
    G.z+=1;j=P(H('j',a.ik,At(('z',G.z))));a.cl[j]=G.R.choice(fr);G.ad.append((a.addr(j,G.R2),o,a.cl[j]));s.used.add(a.cl[j]);G.st[o].append(s)
    if toC: G.full(len(G.ad)-1)
  def haddr(G,k):
    G.hc+=1;c=lambda t:K0((t,G.hc));src=G.ad[G.held[k%len(G.held)]] if k and G.held else None
    G.ad.append((Ad(c('pk'),src[0].j if src and k%2 else c('j'),src[0].tk if src else c('tk'),EK(c('kd')),c('kd')),None,(src[1],src[2]) if src and src[1] is not None else src and src[2]));G.show(('haddr',k),[],0);G.full(len(G.ad)-1)
  def rowof(G,i): a=G.ad[i];return (a[1],a[2]) if a[1] is not None else a[2]
  def send(G,o,to,ni,cap,pubin,short,sweep,once=False,close=False):
    s=G.stand(G.pick(o));a=G.acc[o];t,n=G.both(o,s.F);em=(len(G.chain)-1)//E+2;lk={l[0] for l in s.lock};R=G.R
    fl=G.filed(G.b());fr=[y for y in t['bats'] if y[1] not in t['sp'] and y[2]>em and y[1] not in lk][::-1]
    sN={G.bodies[bi].nm['pl'][q][1] for _,bi,q in fl.values() if G.bodies[bi].nm['pl'][q][0]=='sp'};eq([G.cm[y[1]] for y in fr],[y[1] for y in n['bats'] if y[2]>em and y[1] not in n['sp'] and y[1] not in{G.cm[c] for c in lk}][::-1],'free')
    bs={y[1] for y in t['bats']}|{c for c in t['got'] if G.cm[c][0]=='fee' and G.plans[G.cm[c][1]].x}
    av=[g for c,(g,_) in t['got'].items() if c not in t['sp'] and c not in lk and c not in bs]
    R.shuffle(av);ins=av[:ni]+[g for c,(g,_) in t['got'].items() if sweep and(av or pubin) and c in bs and c not in t['sp'] and c not in lk][:1];to=list(to);R.shuffle(to);ev=None
    cl=[g for c,(g,_) in t['got'].items() if close and c in bs and c not in t['sp'] and c not in lk and not(G.plans[G.cm[c][1]].to[0][0] in[y[0] for y in to] and c in[f[1] for f in fr])][:1];ins=cl+ins
    for y in to*(not cl):
      z=[f for f in fr if f[0]==G.ad[y[0]][0].fp and f[1] not in[g.cm for g in ins]]
      if z:
        hit=any(nf(t['got'][z[0][1]][0].mk,m) in fl for m in range(em));eq(hit,G.cm[z[0][1]][:3] in sN,'met')
        if not hit: ev=z[0];to.remove(y);to.insert(0,y);ins.insert(0,t['got'][ev[1]][0])
        break
    vc=sum(g.v for g in ins)+(9 if pubin else 0)-cap-sum(y[1] for y in to)
    G.poor.append(vc<0)
    if vc<0 or not(ins[bool(ev or cl):] or pubin) or(short and len(to)>(ev is not None)): G.show('refused',[],0);return
    x=(em+LAM if KEYM else 99) if to and LAM and not once and not('vmin' in MU and not ev and to[0][1]<2) else 0
    G.z+=1;p=Body();i=len(G.plans);G.plans.append(p);p.o,p.x,p.em,p.cap,p.ins,p.to,p.ev,p.pubin,p.e0=o,x,em,cap,ins,to,ev,pubin,None
    ck=H('ck',a.hk,At(('z',G.z)));co=lambda *k:H('co',ck,*[N(u) for u in k]);nn=len(ins)+len(to)+1;b0=bool(ev or cl);od=list(range(b0,nn));G.Ro.shuffle(od);od=[0]*b0+od
    p.u=K0(('id',G.z)) if pubin else None;p.g0=min(range(len(ins)),key=lambda k:od[k]) if ins else 0;p.g=p.u or ins[p.g0].cm;p.tr=co(0);rho=p.rho=H('rho',p.tr,p.g);act=[None]*nn;nm=dict(P=i,o=o,x=x,pl=[None]*nn,row={},ent={},thin=None,lead=to and(o,to[0][0]))
    for k,g in enumerate(ins): act[od[k]]=('s',g,co(1,k));nm['pl'][od[k]]=('sp',G.cm[g.cm][:3],G.cm[g.cm])
    outs=[]
    for k,(ai,v,tx) in enumerate(to):
      d=G.ad[ai][0];q=od[len(ins)+k];sd=co(2,k);pad=H('pad',rho,sd);chi,K=link(a.ovk,d.fp);xx=x if k==0 else 0;kk,rc,cm=note(K,d.fp,d.pk,pad,N(v),N(xx),N(tx))
      g=Body();g.cm,g.psi,g.rcm,g.pk,g.v,g.kap,g.s,g.k=cm,pad,rc,d.pk,v,H('kap',rc,d.pk),sd,kk;act[q]=('o',g,co(3,k));outs.append((d,q,K,chi,g,xx,tx,ai));G.cm[cm]=('out',i,q);nm['pl'][q]=('out',)
    q=nm['pc']=od[-1];sd=co(4);pad=H('pad',rho,sd);g=a.own(1,pad,pad,vc);g.s=sd;act[q]=('o',g,co(5));G.cm[g.cm]=('out',i,q);nm['pl'][q]=('out',);p.vc=vc
    bl=lambda d:H('O',a.ck,N(0),d.fp)
    p.fn=(lambda A,v:Nt(a.avk,bl(outs[0][0]),bw(outs[0][2],outs[0][4].cm,x,0),bw(outs[0][2],outs[0][4].cm,x,1),A,v)) if x else(lambda A,v:a.own(3,pad,A,v))
    p.A=[];p.cell=[];c=(nn+C-1)//C
    for j in range(c):
      cs=act[j*C:j*C+C];B=H('B',*[H('al'+y[0],y[2],y[1].cm) for y in cs],H('af',p.fn(None,0).kap,N(cap)) if j==c-1 else N(0));rest=H('rest',B,rho,N(em))
      cz=(lambda u:H('O',a.ck,N(5),rest,N(u))) if j==c-1 else(lambda u:co(6,j,u))
      be=[cs[u][1].be if u<len(cs) and cs[u][0]=='s' else cz(u+1) for u in range(C)];ga=H('gam',cz(0));rk=H('rk',ga,*[H('ak',a.avk,y) for y in be])
      p.A.append(H('A',rk,rest));p.cell.append((cz(0),be,ga,rk,B))
    A=p.A[-1];p.rec=M(H('p7',a.ck,A),N(cap),N(vc),N(q),rest);p.rest=rest;p.ents=[];p.slot=[H('O',a.ck,N(7),A,N(0)),H('O',a.ck,N(7),A,N(1))];p.act=act;p.outs=outs
    for k,(d,q,K,chi,g,xx,tx,ai) in enumerate(outs):
      e=dict(to=G.ad[ai][1],cl=G.ad[ai][2],q=q,pl=1,ok=1,x=xx,link=(o,ai),real=1,v=g.v,t=tx,a=ai)
      if k==0 and ev: p.slot=[M(H('p7',K,A),N(q)),M(H('me',g.k,g.cm),N(g.v),N(xx),N(tx))];nm['thin']=e
      else:
        r=len(p.ents)+1;p.ents.append(entry(d,A,r,q,K,chi,H('ak',a.avk,bl(d)),g.k,g.cm,g.v,xx,tx,H('m',a.ovk,d.fp,g.cm),a.ovk));nm['ent'][r]=e;nm['row'][r]=G.rowof(ai)
    if pubin: r=len(p.ents)+1;p.ents.append([tau(a.ck,P(H('N',A,N(r))))]+[N(0)]*8);nm['ent'][r]=None;nm['row'][r]=(o,'ck')
    p.sk=[P(H('O',a.ck,N(13),y[4].cm)) for y in outs];p.nm=nm;s.lock+=[(g.cm,i,em) for g in ins];G.st[o].append(s);G.log.append(('plan',i,o,to,[G.cm[g.cm] for g in ins],x))
    return i
  def words(G,b): return b.A+b.slot+[b.rec]+[y for e in b.ents for y in e]
  def filed(G,upto): return {G.bodies[bi].pairs[q][h//E-G.bodies[bi].e]:(h,bi,q) for h in range(upto+1) for bi in G.chain[h] for q in range(len(G.bodies[bi].pairs))}
  def prove(G,i,fee,rel,job):
    p=G.plans[i];s=G.stand(G.pick(p.o));t,n=G.both(p.o,s.F);b=G.b();e=b//E;fl=G.filed(b)
    sN={G.bodies[bi].nm['pl'][q][1] for _,bi,q in fl.values() if G.bodies[bi].nm['pl'][q][0]=='sp'}
    vT=all(g.cm in t['got'] and not any(nf(g.mk,m) in fl for m in range(e+1)) for g in p.ins);eq(vT,all(y[2] in n['got'] and y[1] not in sN for y in p.nm['pl'] if y[0]=='sp'),'prove')
    if not vT or e>p.em or(p.e0 is not None and e>p.e0+1) or(p.ev and any(l[0]==p.ev[1] and l[1]!=i for l in s.lock)): G.show('wait',[],0);return
    if p.e0 is None: p.e0=e
    f=Body();f.A,f.slot,f.rec,f.ents,f.nm,f.ov,f.e,f.fee,f.an,f.u,f.o0=p.A,p.slot,p.rec,p.ents,p.nm,{},e,fee,(b,G.ids[b]),p.u,None
    f.pairs=[(nf(y[1].mk,e),nf(y[1].mk,e+1)) if y[0]=='s' else(y[1].cm,y[1].psi) for y in p.act];f.chg=p.fn(p.A[-1],p.cap-fee).cm;G.cm[f.chg]=('fee',i,0,fee)
    G.bodies.append(f);s.lock+=[(g.cm,i,p.em) for g in p.ins];G.st[p.o].append(s);bi=len(G.bodies)-1
    if job:
      ts=p.A+[p.rho,p.tr,p.g,p.fn(None,0).kap,f.chg]+[y for c in p.cell for y in[c[2]]+[H('ak',G.acc[p.o].avk,u) for u in c[1]]]+[u for y in p.act for u in([y[2],y[1].nk,y[1].psi,y[1].rcm,y[1].cm] if y[0]=='s' else[y[2],y[1].s,y[1].kap])]+[u for y in f.pairs for u in y]
      G.rev.add(('job',i));G.show(('job',e,fee,p.cap,p.em,f.an,p.pubin,tuple((y[0],y[1].v,t['got'][y[1].cm][1] if y[0]=='s' else 0) for y in p.act)),ts,('J',bi))
    if rel: G.release(bi)
  def release(G,bi):
    f=G.bodies[bi];G.seen.append(bi);G.show(('body',len(f.pairs),f.e,f.fee,len(f.ents),f.an,f.u is not None),G.words(f)+[u for y in f.pairs for u in y]+[f.chg],('B',bi))
  def request(G,i):
    p=G.plans[i];a=G.acc[p.o];fn=p.fn(None,0);G.rev.add(('req',i));ts=[a.avk]+G.words(p)+[p.rho,fn.pk,fn.rcm]+[y for c in p.cell for y in[c[0]]+c[1]]+[u for y in p.act for u in(y[2],y[1].pk,y[1].psi,y[1].rcm,y[1].cm)]+(p.ev[4] if p.ev else[])
    if p.ev: ts+=[p.outs[0][0].pk,p.outs[0][0].dg]
    G.show(('req',p.cap,p.em,p.x,p.pubin,bool(p.ev),tuple((y[0],y[1].v) for y in p.act),tuple((y[1],y[6]) for y in p.outs)),ts,('R',i))
    for y in p.outs[bool(p.ev):]: G.full(y[7])
  def mine(G,ks):
    h=len(G.chain);ok=[];fl=G.filed(h-1);dt={(x,y[0]//E) for x,y in fl.items()};ids={G.bodies[bi].u for bl in G.chain for bi in bl};As={G.bodies[bi].A[-1] for bl in G.chain for bi in bl}
    for k in ks:
      f=G.bodies[G.seen[k]];v=f.an[0]<h and G.ids[f.an[0]]==f.an[1] and f.e<=h//E<=f.e+1 and not any((y[0],f.e) in dt or(y[1],f.e+1) in dt for y in f.pairs) and(f.u is None or f.u not in ids) and f.A[-1] not in As
      if v: ok.append(G.seen[k]);dt|={(y[h//E-f.e],h//E) for y in f.pairs};ids.add(f.u);As.add(f.A[-1])
      G.show(('mine',k,v),[],0)
    G.chain.append(ok);G.ids.append(G.nb);G.nb+=1;G.show('block',[],0)
  def reorg(G,k): k=min(k,len(G.chain)-1);del G.chain[len(G.chain)-k:];del G.ids[len(G.ids)-k:];G.show(('reorg',k),[],0)
  def sync(G,o,mode,lie):
    s=G.stand(G.pick(o));a=G.acc[o];b=G.b();e=b//E;fl=G.filed(b);old={(bi,q) for bi,q in derive_N(G,o,s.F)['cred']};known=G.kn([nf(y[0],m) for y in derive_T(G,o,s.F)['ask'] for m in(e,)])[0] if mode==2 else()
    ls={h:[(nu(G.bodies[bi],r),G.bodies[bi].ents[r-1][0],(h,bi,r),G.bodies[bi].nm['row'][r]) for bi in G.chain[h] for r in range(1,len(G.bodies[bi].ents)+1)] for h in range(b+1)}
    def r2(bi,q,m): g=G.bodies[bi];c=g.nm['pl'][q];return g.o0 if q==0 and g.o0 else(P(g.pairs[q][m-g.e]),c[1]+(m,) if c[0]=='sp' else None)
    l2={h:[r2(bi,0,h//E)+((h,bi),) for bi in G.chain[h] if len(G.bodies[bi].pairs)>2 and not KEYM] for h in range(b+1)};bad=None
    if lie:
      k,u,hh=lie;hh%=b+1;es=[(bi,r) for bi in G.seen for r in range(1,len(G.bodies[bi].ents)+1)]
      if k=='echo' and es: bi,r=es[u%len(es)];ls[hh].append((nu(G.bodies[bi],r),G.bodies[bi].ents[r-1][0],None,G.bodies[bi].nm['row'][r]))
      if k=='forge' and G.held: ai=G.held[u%len(G.held)];ls[hh].append((K0('nu'),tau(G.ad[ai][0].tk,K0('nu')),None,G.rowof(ai)))
      if k=='omit' and ls[hh]: ls[hh].pop(u%len(ls[hh]))
      if k=='omit2' and l2[hh]: l2[hh].pop(u%len(l2[hh]))
      if k=='plant' and G.seen:
        g=G.bodies[G.seen[-1-u%len(G.seen)]];l2[hh].append((P(nf(g.mkw[0],hh//E)),g.mkw[1]+(hh//E,),None) if getattr(g,'mkw',0) else r2(G.seen[-1-u%len(G.seen)],0,g.e+(hh//E>g.e))+(None,))
      if k in('ent','cel','nf') and G.seen: bad=(k,G.seen[u%len(G.seen)])
    dg={h:(tuple(y[:2] for y in l),tuple(y[0] for y in l2[h])) for h,l in ls.items()};hs=[h for h in ls if s.dig.get(h)!=dg[h]];hs=hs if KEYM or not hs else list(range(hs[0],b+1));keys=[a.tk(u) for u in range(Q)]+[a.ck]
    ps=[(h,i) for h in hs for i,y in enumerate(ls[h]) if any(tau(k,y[0])==y[1] for k in keys)];eq(ps,[(h,i) for h in hs for i,y in enumerate(ls[h]) if y[3] and y[3][0]==o],'pass')
    seen=set();owed=False;F=s.F;tr=[];ts=[];ln=[];sN={G.bodies[bi].nm['pl'][q][1]+(h//E,):(h,bi,q) for h,bi,q in fl.values() if G.bodies[bi].nm['pl'][q][0]=='sp'}
    while True:
      t,n=G.both(o,F);p2=[('r2',h,i) for h in hs for i,y in enumerate(l2[h]) if any(u<h and h//E<=x and P(nf(k,h//E))==y[0] for k,u,x in t['wa']+[z[:3] for z in t['old'] if z[3]>=h or 'oldall' in MU])]
      eq(p2,[('r2',h,i) for h in hs for i,y in enumerate(l2[h]) if any(u<h and h//E<=x and k+(h//E,)==y[1] for k,u,x in n['wa']+[z[:3] for z in n['old'] if z[3]>=h or 'oldall' in MU])],'pass2');qs=[('row',h,i) for h,i in ps]+p2+t['need']+[('nf',m,k,c[0]) for(k,h,x),c in zip(t['ask'],n['ask']) for m in range(max(s.aud if(c[0],h) in s.mark else 0,h//E),min(x,e)+1 if x>0 else min(1-x,e))]
      qs=[y for y in dict.fromkeys(qs) if y[:3]+y[3:]*(y[0]!='nf') not in seen];u=set();q2=[]
      for y in qs:
        k=y[:3]+y[3:]*(y[0]!='nf')
        if k not in u: u.add(k);q2.append(y)
      if not q2: break
      seen|=u;cnt=collections.Counter();nd=[]
      for y in q2:
        if y[0]=='nf':
          z=fl.get(nf(y[2],y[1]));z=z if z and z[0]//E==y[1] else None;eq(z,sN.get(y[3]+(y[1],)),'hit');cnt['nf',y[1]]+=1
          if mode==3 or mode==2 and(y[1]<e or nf(y[2],y[1]) in known): ts.append(nf(y[2],y[1]));ln.append(('nf',y[3],y[1]));nd.append(('w',y[1]))
          if z:
            cnt['hd',y[1]]+=1;nd.append(('hd',z[0],G.seen.index(z[1]),z[2]))
            if bad==('nf',z[1]): owed|=y[1]<e
            else: F.add(('nf',)+z)
        elif y[0]=='r2':
          z=l2[y[1]][y[2]][2];cnt['hd',y[1]//E]+=1;nd.append(y)
          if not z or bad==('nf',z[1]): owed=True
          elif not G.bodies[z[1]].o0: F.add(('nf',)+z+(0,))
        elif y[0]=='row':
          z=ls[y[1]][y[2]][2];cnt['ent',y[1]//E]+=1;nd.append(y)
          if z and bad!=('ent',z[1]): F.add(('ent',)+z)
          else: owed=True
        else:
          cnt[y[0],y[1]//E]+=1;nd.append((y[0],y[1],G.seen.index(y[2]),y[3]))
          if bad==(y[0],y[2]): owed=True
          else: F.add(y)
      tr.append((tuple(sorted(cnt.items())),tuple(sorted(nd)) if mode>1 else 0))
    s.hdr=G.ids[:b+1];s.paid|=t['paid'];owed|=bool(t['need'])
    if not owed:
      s.dig=dg;s.aud=e;s.mark={(c[0],c[1]) for c in n['ask']}
      s.lock=[l for l in s.lock if e<=l[2]+1]
    G.st[o].append(s)
    if mode:
      z=sorted(range(len(ts)),key=lambda i:G.Rs.random());G.show(('sync',mode,lie,tuple(hs),tuple(tr)),[ts[i] for i in z],('S',[ln[i] for i in z]))
    ak=sorted((G.seen.index(bi),q) for bi,q in set(n['cred'])-old if G.bodies[bi].nm['o'] is None or G.bodies[bi].nm.get('ack'))
    if ak: G.show(('ack',tuple(ak)),[],0)
  def hostile(G,k,u,u2,v,x):
    G.hc+=1;c=lambda *t:K0((t,G.hc));f=Body();b=G.b();f.e=b//E;f.fee=0;f.an=(b,G.ids[b]);f.u=None;f.ov={};f.A=[c('A')];A=f.A[0];f.slot=[c('s',0),c('s',1)];f.rec=c('rec');f.chg=c('chg');f.pairs=[(c('p',0),c('p',1)),(c('p',2),c('p',3)),(c('p',4),c('p',5))];f.ents=[];f.bat=f.o0=None
    bi=len(G.bodies);Pn=('h',bi);nm=f.nm=dict(P=Pn,o=None,x=0,pl=[('sp',('x',Pn,0)),('out',),('out',)],row={},ent={},thin=None,pc=0,lead=None)
    hs=[i for i in G.held if G.ad[i][1] is not None];es=[(j,r) for j in G.seen for r,t in G.bodies[j].nm['ent'].items() if G.bodies[j].nm['o'] is not None and not G.bodies[j].nm.get('ack')];x=x and f.e+x;ok=False
    def pay(d,ai,chi,oo,ln,real,**kw):
      K=H('K',d.fp,chi);kk,rc,cm=note(K,d.fp,d.pk,c('pad'),N(v),N(x),N(0));f.pairs[1]=(cm,c('pad'));G.cm[cm]=('out',Pn,1);f.bat=(d,ai,chi,oo,ln,H('mk',bw(K,cm,x,0),oo,bw(K,cm,x,1),A)) if x and real else None
      if x: f.mkw=(H('mk',bw(K,cm,x,0),oo,bw(K,cm,x,1),A),('fee',Pn,0) if real else('ph',bi,1))
      return dict(to=G.ad[ai][1],cl=G.ad[ai][2],q=1,pl=1,ok=1,x=x,link=ln,real=real,a=ai),K,kk,cm
    if k in('pay','cross') and hs:
      ai=hs[u%len(hs)];d=G.ad[ai][0];a2=hs[u2%len(hs)] if k=='cross' else ai;t,K,kk,cm=pay(d,ai,K0(('chi',u2%2)),K0('o'),('h',ai,u2%2),v!=1)
      f.ents=[entry(d,A,1,1,K,K0(('chi',u2%2)),K0('o'),kk,cm,v,x,0,c('m'),c('ovk'),tk=G.ad[a2][0].tk)];nm['ent'][1]=t;nm['row'][1]=G.rowof(a2);ok=True
    sd=[(j,r) for j,r in es if('vr',G.bodies[j].nm['o']) in G.rev and G.bodies[j].nm['ent'][r] and G.bodies[j].nm['ent'][r]['to'] is not None and not G.bodies[j].nm.get('ack')]
    sd=[y for y in sd if G.bodies[y[0]].A[-1] not in{G.bodies[z].A[-1] for bl in G.chain for z in bl}][::-1][:2]
    if k in('resign','move') and sd:   # the payer's seed is open
      j,r=sd[u%len(sd)];g=G.bodies[j];t=g.nm['ent'][r];d=G.ad[t['a']][0];e=list(g.ents[r-1]);cm=g.pairs[t['q']][0];chi,K=link(G.acc[g.nm['o']].ovk,d.fp);oo=H('ak',G.acc[g.nm['o']].avk,H('O',G.acc[g.nm['o']].ck,N(0),d.fp))
      if k=='resign':
        f.__dict__.update(g.__dict__);f.ents=list(g.ents);f.ents[r-1]=e;nm=f.nm=dict(g.nm,ack=1,ent=dict(g.nm['ent']),row=dict(g.nm['row']));ok=True;A=f.A[-1]
        if u2==0: e[5]=w.mk('M',H('T',K,N(3),cm),Tu(K0('o')));nm['ent'][r]=dict(t,real=0);oo=K0('o')
        if u2==1: q=(t['q']+1)%len(f.pairs);e[2]=w.mk('X',e[2],N(q));nm['ent'][r]=dict(t,q=q,ok=0,out=t)
        if u2==2: e[8]=c('y');nm['ent'][r]=dict(t,pl=0,ok=0,out=t)
        if u2==3: e[6]=w.mk('X',e[6],c('chi'));nm['ent'][r]=dict(t,ok=0,out=t)
        if u2==4: e[1]=c('j');nm['ent'][r]=dict(t,to=None,out=t)
        if u2==5: e[0]=c('tau');nm['row'][r]=None
        if t['x'] and u2==0: f.mkw=(H('mk',bw(K,cm,t['x'],0),oo,bw(K,cm,t['x'],1),A),('ph',bi,t['q']))
      elif G.table()['tk'](t['a']) and g.u is None:
        p=G.plans[g.nm['P']];z=[y[1] for y in p.act].index(p.ins[p.g0]);q=u2%2*2;f.e,f.an=g.e,g.an;f.pairs[q]=g.pairs[t['q']];f.pairs[1]=g.pairs[z];nm['pl']=[('out',),g.nm['pl'][z],('out',)];Nr=H('N',A,N(1))
        f.ents=[[tau(d.tk,P(Nr)),w.mk('M',H('p2',d.tk,Nr),Tu(d.j)),c('pl'),c('pl2')]+e[4:]];nm['row'][1]=g.nm['row'][r];nm['ent'][1]=dict(t,q=0,ok=q==0,real=0,nt=('out',g.nm['P'],t['q']));ok=True
    if k=='grind':
      l=[j for j in G.seen if getattr(G.bodies[j],'mkw',0)]
      if l: g=G.bodies[l[u%len(l)]];m=len(G.chain)//E;f.o0=(P(nf(g.mkw[0],m)),g.mkw[1]+(m,));ok=True
    if k=='thin':
      fl=G.filed(len(G.chain)-1);bs=[j for h in range(b+1) for j in G.chain[h] if getattr(G.bodies[j],'bat',None) and not any(nf(G.bodies[j].bat[5],m) in fl for m in range(f.e+1))]
      if bs:
        j=bs[u%len(bs)];d,ai,chi,oo,ln,mk=G.bodies[j].bat;f.pairs[0]=(nf(mk,f.e),nf(mk,f.e+1));nm['pl'][0]=('sp',('fee',('h',j),0));ok=True
        if u2%3: t,K,kk,cm=pay(d,ai,chi,oo,ln,1);t['ok']=u2%3==1;f.slot=[M(H('p7',K,A),N(1)),M(H('me',kk,cm),N(v),N(x),N(0)) if t['ok'] else c('e')];nm['thin']=t
    if k in('junk','copy','ct','forge') and es:
      j,r=es[u%len(es)];g=G.bodies[j];t=g.nm['ent'][r];e=list(g.ents[r-1]);Nr=H('N',A,N(1));nm['ent'][1]=None
      if k=='copy': f.ov[1]=nu(g,r);f.ents=[e];nm['row'][1]=g.nm['row'][r];ok=True
      elif t and t['to'] is not None:
        d=G.ad[t['a']][0];T=G.table();chi,K=link(G.acc[g.nm['o']].ovk,d.fp);sh=dec(d.kd,e[8]);kn=G.kn([d.tk,d.ek,chi,sh])[0];nm['row'][1]=g.nm['row'][r]
        eq((d.tk in kn,d.ek in kn,chi in kn,sh in kn),(T['tk'](t['a']),T['full'](t['a']),T['K'](t['link']),T['full'](t['a']) and T['K'](t['link'])),'adm')
        if k=='junk' and d.tk in kn: f.ents=[[tau(d.tk,P(Nr)),M(H('p2',d.tk,Nr),d.j if u2%2 else c('j'))]+e[2:]];ok=True
        if k=='ct' and d.ek in kn:   # a chosen place, under the copied ciphertext if its shared key is known, else under an own one
          ct=e[8] if sh in kn else CT(d.ek,c('m'));f.ents=[[tau(d.tk,P(Nr)),M(H('p2',d.tk,Nr),d.j),M(H('p6',dec(d.kd,ct),Nr),N(1))]+e[3:8]+[ct]];nm['ent'][1]=dict(t,q=1,ok=0);ok=True
        if k=='forge' and d.ek in kn and chi in kn:
          t2,K,kk,cm=pay(d,t['a'],chi,K0('o'),t['link'],1);f.ents=[entry(d,A,1,1,K,chi,K0('o'),kk,cm,v,x,0,c('m'),c('ovk'))];nm['ent'][1]=t2;ok=True
    G.show(('host',k,u,u2,v,x,ok),[],0)
    if ok: G.bodies.append(f);G.seen.append(bi)
  def reveal(G,k,u):
    a=G.acc[u%3]
    if k in('ivk','ovk','vr'): G.rev.add((k,a.i));G.show(k,{'ivk':[a.avk,H('nh',a.nk),a.ik],'ovk':[a.ovk],'vr':[a.avk,a.vr]}[k],('K',a.i))
    elif k=='full' and G.ad: G.full(u%len(G.ad))
    elif k=='short' and G.ad: i=u%len(G.ad);G.rev.add(('short',i));G.show('short',[G.ad[i][0].pk,G.ad[i][0].dg],('A',i))
    elif k=='sjob' and G.plans:
      i=u%len(G.plans);p=G.plans[i];G.rev.add(('sjob',i));G.show(('sjob',len(p.A)),[G.acc[p.o].avk]+p.A+[y for c in p.cell for y in[c[2],w.k[p.A[p.cell.index(c)]][3]]+c[1]],('Z',i))
    elif k=='req' and G.plans: G.request(u%len(G.plans))
    elif k=='tell':
      l=[(bi,y) for bi in G.seen if G.bodies[bi].nm['o'] is not None for y in G.plans[G.bodies[bi].nm['P']].outs]
      if l: bi,y=l[u%len(l)];G.rev|={('short',y[7]),('tell',G.bodies[bi].nm['P'],y[1])};G.show(('tell',G.seen.index(bi),y[1]),[y[4].k,y[0].pk,y[0].dg],('A',y[7]))
  def table(G):   # table: who opens what, on names
    r=G.rev;vr=lambda o:('vr',o) in r;ik=lambda o:vr(o) or('ivk',o) in r;ov=lambda o:vr(o) or('ovk',o) in r
    sn={G.bodies[b].nm['P'] for b in G.seen if G.bodies[b].nm['o'] is not None}|{y[1] for y in r if y[0]=='req'}
    fat={t['link'] for i in sn for t in G.plans[i].nm['ent'].values() if t}
    full=lambda a:('full',a) in r or ik(G.ad[a][1])
    short=lambda a:full(a) or('short',a) in r or any(l[1]==a and ov(l[0]) for l in fat) or any(y[0]=='req' and G.plans[y[1]].ev and G.plans[y[1]].to[0][0]==a for y in r)
    tk=lambda a:full(a) or any(G.rowof(y[1])==G.rowof(a) for y in r if y[0]=='full')
    K=lambda l:ov(l[0]) and short(l[1]) or l in fat and full(l[1]) and(G.ad[l[1]][1] is None or ik(G.ad[l[1]][1]))
    return dict(vr=vr,ik=ik,ov=ov,sn=sn,fat=fat,full=full,short=short,tk=tk,K=K)
  def finish(G,off=()):
    T=G.table();kn,op=G.kn();r=G.rev;eq(w.two,False,'mask');mo=lambda m:w.k[m][0]=='M' and w.k[m][1] in op
    tell=lambda i,t:T['K'](t['link']) or('tell',i,t['q']) in r
    for i in T['sn']:
      p=G.plans[i];eq(mo(p.rec),T['vr'](p.o),'rec');t=p.nm['thin']
      eq((mo(p.slot[0]),mo(p.slot[1])) if t else(p.slot[0] in op,)*2,(T['K'](t['link']),tell(i,t)) if t else(T['vr'](p.o),)*2,'slot')
      for k,t in p.nm['ent'].items():
        e=p.ents[k-1]
        if not t: eq(e[0] in op,T['vr'](p.o),'own');continue
        a=t['a'];f=T['full'](a) and T['K'](t['link']);eq([e[0] in op]+[mo(y) for y in e[1:8]]+[all(y in kn for y in kids(e[8]))],[T['tk'](a),T['tk'](a),f,T['ov'](p.o),tell(i,t),T['K'](t['link']),f,T['ov'](p.o),f],'ent')
    J=[y[1] for y in r if y[0]=='job'];Rq=[y[1] for y in r if y[0]=='req'];sp=lambda l:{y[1] for i in l for y in G.plans[i].nm['pl'] if y[0]=='sp'}
    evd={G.cm[G.plans[i].ev[1]][1] for i in Rq if G.plans[i].ev};ak=sp(J+Rq+[y[1] for y in r if y[0]=='sjob'])|{y[1] for i in evd for y in G.plans[i].nm['pl'][(len(G.plans[i].act)-1)//C*C:] if y[0]=='sp'}
    def rec(c):
      if c[0]!='out': return None
      t=G.plans[c[1]].nm if isinstance(c[1],int) else G.bodies[c[1][1]].nm
      return next((y for y in list(t['ent'].values())+[t['thin']] if y and y['q']==c[2]),None)
    ok=lambda l:T['K'](l) and(l in T['fat'] or T['vr'](l[0]) or any(c[0]=='fee' and G.plans[c[1]].x and G.plans[c[1]].nm['lead']==l for c in ak))
    def nfo(c,o):   # who names the spend of a note of class c, owner o
      if c in sp(J): return True
      if c[0]=='fee' and G.plans[c[1]].x: return ok(G.plans[c[1]].nm['lead'])
      t=rec(c)
      if not t: return T['vr'](o)
      return(T['vr'](o) or any(rec(y) and rec(y)['to']==o for y in sp(J))) and(T['ik'](o) or any(rec(y) and rec(y)['a']==t['a'] for y in ak)) and(not isinstance(c[1],int) or tell(c[1],t) or c[1] in Rq or c in sp(Rq))
    for bi in G.seen:
      f=G.bodies[bi];i=f.nm['P']
      if f.nm['o'] is None: continue
      eq([y[0] in op for y,c in zip(f.pairs,f.nm['pl']) if c[0]=='sp'],[bool(nfo(c[1],f.nm['o'])) for c in f.nm['pl'] if c[0]=='sp'],'nf')
      eq(f.chg in op,bool(i in J+Rq or('fee',i,0) in sp(J+Rq) or(ok(f.nm['lead']) if f.nm['x'] else T['vr'](f.nm['o']))),'chg')
    def key(c):   # names of ak, nk of a note class
      if c[0]!='mint' and not isinstance(c[1],int): t=G.bodies[c[1][1]].nm;t=t['ent'].get(1) or t['thin'];return(Nm(('ad',t['a'])),Nm(('nk',t['to']))) if c[0]=='out' else 0
      if c[0]=='fee' and G.plans[c[1]].x: return(Nm(('ln',G.plans[c[1]].nm['lead'])),)
      for y in(G.plans[c[1]].outs if c[0]=='out' else()):
        if y[1]==c[2]: return(Nm(('ad',y[7])),Nm(('nk',G.ad[y[7]][1])))
      return 0
    kz=lambda c:key(c) or(Nm(c),)   # a note on a key of its own names that key: jobs and requests that hold one blind show it equal
    def born(c): return c if c[0]=='mint' else(c[0],Nm(('P',c[1])) if isinstance(c[1],int) else G.seen.index(c[1][1]),c[2])
    def ad(a):
      o=G.ad[a][1];return(Nm(('ad',a)),T['tk'](a) and 'cls' not in off and Nm(('cl',G.rowof(a) or a)),o is not None and T['ik'](o) and Nm(('acc',o)))
    def wn(x,c,m): return(Nm(('nf',c,m)),x in op and(born(c),m,kz(c)) if not(c[0]=='fee' and 'watch' in off) else 0)
    def pay(i,t,o,th):
      a=t['a'];K=T['K'](t['link']);q=t['q'] if 'place' not in off else 0
      return(not th and T['tk'](a) and 'arr' not in off and(Nm(('j',G.ad[a][0].j)),Nm(('cl',G.rowof(a) or a))),not th and T['ov'](o) and(Nm(('acc',o)),ad(a),q),
        K and(Nm(('ln',t['link'])),ad(a),q,T['ov'](o) and Nm(('acc',o))),tell(i,t) and(t['v'],t['x'] if 'x' not in off else 0,t['t'],ad(a),q))
    def memo(i):
      p=G.plans[i];t=p.nm['thin'];z=t and pay(i,t,p.o,1)
      return(Nm(('P',i)),z if z and any(z) else 0,[t and pay(i,t,p.o,0) for t in p.nm['ent'].values()],T['vr'](p.o) and(Nm(('acc',p.o)),p.cap,p.vc,p.nm['pc'],[y[0]=='sp' and(born(y[1]),kz(y[1])) for y in p.nm['pl']]))
    def last(i): p=G.plans[i];n=len(p.act);return(Nm(('P',i)),[y[0]=='sp' and(key(y[1]) or(born(y[1]),kz(y[1]))) if y[0]=='sp' and p.act[u][1].ak in dup else 0 for u,y in list(enumerate(p.nm['pl']))[(n-1)//C*C:]])
    dup={x for x in kn if w.k[x][:2]==('H','ak')}
    L=[]
    for(a,l),(_,ts) in zip(G.L,G.view):
      if l and l[0]=='A': l=(ad(l[1]),a=='full' and Nm(('j',G.ad[l[1]][0].j)),G.ad[l[1]][0].pk in op and G.ad[l[1]][1] is not None and Nm(('nk',G.ad[l[1]][1])))
      elif l and l[0]=='K': l=(Nm(('acc',l[1])),a!='ovk' and Nm(('nk',l[1])))
      elif l and l[0]=='Z': p=G.plans[l[1]];l=(Nm(('P',l[1])),Nm(('acc',p.o)),[kz(c[1])[0] if c[0]=='sp' else Nm(('b',l[1],u)) for u,c in enumerate(p.nm['pl']+[('o',)]*(-len(p.act)%C))],T['vr'](p.o) and[c[0]=='sp' and born(c[1]) for c in p.nm['pl']],T['ik'](p.o) and[c[0]=='sp' and bool(rec(c[1])) and(ad(rec(c[1])['a']),Nm(('j',G.ad[rec(c[1])['a']][0].j))) for c in p.nm['pl']])
      elif l and l[0]=='S': l=[wn(x,c,m) for x,(_,c,m) in zip(ts,l[1])]
      elif l and l[0] in'BJ':
        f=G.bodies[l[1]];i=f.nm['P'];p=G.plans[i];J=l[0]=='J'
        l=(memo(i) if not J else(Nm(('P',i)),[pay(i,t,p.o,1) for t in sorted((t for t in list(p.nm['ent'].values())+[p.nm['thin']] if t and tell(i,t)),key=lambda t:t['q'])],memo(i)[3]),[((wn(y[0],c[1],f.e),wn(y[1],c[1],f.e+1)) if c[0]=='sp' else((Nm(('cm',i,u)),y[0] in op and('v',p.act[u][1].v)),(Nm(('pad',i,u)),False))) for u,(y,c) in enumerate(zip(f.pairs,f.nm['pl']))],
          Nm(('chg',i,f.fee)),f.chg in op and 'cap' not in off and p.cap,J and([c[0]=='sp' and c[2][3:] for c in f.nm['pl']],0))
      elif l and l[0]=='R':
        i=l[1];p=G.plans[i];l=(memo(i),Nm(('acc',p.o)),[c[0]=='sp' and(born(c[1]),kz(c[1]),c[2][3:]) for c in p.nm['pl']],p.nm['pc'],[ad(y[7]) for y in p.outs],p.ev and 'ev' not in off and(last(G.cm[p.ev[1]][1]),G.plans[G.cm[p.ev[1]][1]].x,G.cm[p.ev[4][0]][2]))
      L.append((a,l))
    hd={}
    def cn(x):
      if isinstance(x,Nm): return('#',hd.setdefault(repr(x.x),len(hd)))
      if isinstance(x,(list,tuple)): return tuple(cn(y) for y in x)
      return x if x else 0
    return hashlib.blake2b(repr(cn(L)).encode(),digest_size=12).hexdigest(),canon(G.view,kn,op)
PROF={'chain':dict(loss=0,rev=[],srv=[0],host=[],toC=0),'loss':dict(loss=.4,rev=[],srv=[0],host=[],toC=0),'hold':dict(loss=.2,rev=['full','short','tell'],srv=[0],host=['pay','cross','thin','grind','junk','copy','ct'],toC=.5),
 'srv':dict(loss=.2,rev=[],srv=[0,1],host=['pay','thin','copy','grind'],toC=.3),'liar':dict(loss=.2,rev=['full'],srv=[0,1,2,2,3],host=['pay','cross','thin','grind','junk','copy','ct'],toC=.4),
 'keys':dict(loss=.2,rev=['ivk','ovk','vr','short','full','tell','req','sjob'],srv=[0],host=['forge','thin','ct','junk','resign','resign','move','move'],toC=.2,job=.3),'job':dict(loss=0,rev=['short','req','full','sjob','ivk'],srv=[0],host=[],toC=.2,job=.5),
 'seed':dict(loss=.3,rev=['vr','vr','full'],srv=[0,1,2],host=['resign','resign','move','grind'],toC=.3,early=1),
 'all':dict(loss=.3,rev=['ivk','ovk','vr','short','full','tell','req','sjob'],srv=[0,1,2,3],host=['pay','cross','thin','grind','junk','copy','ct','forge','resign','move'],toC=.3,job=.2)}
def play(pub,sec,pn,off=(),sv=0,so=0,fl=(0,0,0)):
  # pub seeds A's public schedule, sec the hidden requests and coins
  pr=PROF[pn];G=Game(sec,pr,sv,so,fl);A=random.Random(pub);R=G.R
  for k in range(A.randrange(2,4)): G.issue(R.randrange(3),A.random()<pr['toC'])
  if pr['toC'] and A.random()<.4: G.haddr(A.randrange(3))
  po=R.randrange(2)
  if pr.get('early'): G.reveal('vr',po)
  for step in range(A.randrange(3,8)):
    m=A.random();np_=A.choice([1,1,1,2,0]);ni=A.choice([1,1,2]);ln=A.random()<.15;fee=A.randrange(2);rel=A.random()<.9;job=A.random()<pr.get('job',0);drop=A.random()<.25+.25*pr.get('early',0);k2=A.randrange(6);k3=A.randrange(6);md=A.choice(pr['srv']);lie=(A.choice(['echo','forge','omit','omit2','plant','plant','ent','cel','nf']),k2,k3) if md>1 and A.random()<.7 else None
    hk=A.choice(pr['host'] or[0]);rk=A.choice(pr['rev'] or[0]);hv=A.randrange(1,3);hx=A.choice([0,1,3]);gap=A.choice([1,1,1,2,3]);n0=len(G.seen)
    if pr.get('early') and .4<m<.6: m=.75
    if m<.6:
      i=G.send(po if R.random()<.8 else R.randrange(3),[(R.randrange(len(G.ad)) if R.random()<.6 else 0,G.Rv.randrange(1,3),G.Rv.randrange(2)) for _ in range(np_)],max(ni-R.randrange(2),not ln),G.Rv.choice([1,2]),ln,R.random()<.05,R.random()<.12 and 'sweep' in MU,R.random()<.1,R.random()<.15)
      if i is not None: G.prove(i,fee,rel,job)
    elif m<.68 and G.plans: G.prove(R.randrange(len(G.plans)),fee,rel,job)
    elif m<.8 and hk: G.hostile(hk,k2,k3,hv,hx)
    elif m<.88 and rk: G.reveal(rk,R.randrange(60))
    elif m<.93: G.issue(R.randrange(3),A.random()<pr['toC'])
    elif m<.96: G.reorg(1+k2%2)
    if not drop or k3==0:
      G.mine(list(range(n0,len(G.seen))) if not drop else [k2%len(G.seen)] if G.seen else [])
      for _ in range(gap-(k2==0)): G.mine([])
      who=R.randrange(3)
      for o in range(3):
        if o==who or R.random()<.8: G.sync(o,md if o==who else 0,lie if o==who else None)
  if pr['rev'] and A.random()<.7: G.reveal(A.choice(pr['rev']),R.randrange(60))
  return G,G.finish(off)
if __name__=='__main__':
  npub,nsec=int(sys.argv[1]),int(sys.argv[2]);off=set(sys.argv[5].split(',')) if len(sys.argv)>5 else set();pf=sys.argv[6].split(',') if len(sys.argv)>6 else PROF
  for pn in pf:
    pairs=miss=over=df=thin=nv=bv=no=bo=0;ex=None
    for pub in range(npub):
      a={};b={};ks=(9,9,9)
      for sec in range(nsec):
        if sec%8==0: base=pub*10**6+sec;fl=(0,0,0)
        else:
          Z=random.Random(pub*999+sec);u=Z.choice([0,0,1,2]);fl=[0,0,0];fl[u]=(Z.randrange(1,ks[u]+2),Z.random())
        try:
          G,(L,V)=play(pub,base,pn,off,fl=fl)
          if sec%8==0: ks=(G.R.k,G.Rv.k,G.Ro.k)
        except Diff as e:
          df+=1;ex=ex or('diff',pub,sec,str(e)[:300]);continue
        if pn in('chain','loss','srv','liar') and sec%8==0:   # values and orders must not move numbers
          try:
            G2,(_,V2)=play(pub,pub*10**6+sec,pn,off,sv=1);G3,_=play(pub,pub*10**6+sec,pn,off,so=1)
            if G2.poor==G.poor and not any(y[1] is None for y in G.ad):
              nv+=1
              if V2!=V: bv+=1;ex=ex or('val',pub,sec)
            if pn!='liar':
              no+=1
              if[a for a,_ in G3.view]!=[a for a,_ in G.view]: bo+=1;ex=ex or('ord',pub,sec)
          except Diff as e: df+=1
        thin+=any(p.ev for p in G.plans);lg=repr((G.log,[p.nm['pl'] for p in G.plans],[y[1:] for y in G.ad]))
        if L in a:
          pairs+=a[L][2]!=lg
          if a[L][0]!=V: miss+=1;ex=ex or('miss',pub,sec,a[L][1])
        else: a[L]=(V,sec,lg)
        if b.setdefault(V,L)!=L: over+=1
    print(pn,'runs',npub*nsec,'thin',thin,'equalL pairs',pairs,'MISS',miss,'DIFF',df,'over',over,'values',nv,'BAD',bv,'orders',no,'BAD',bo,ex,flush=True)
