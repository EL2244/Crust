# flat_spends.py N none|STOP..: the flat design's last game L against the ideal world, on common
# tables. The attacker Z may choose the toy hash at unread points, which stands for luck.
# Plans have three outputs and two input slots, with two nullifiers per slot. Epochs (eras) last 3 blocks.
import random,sys,collections
class G:
  def __init__(s,seed,cut):
    s.R=random.Random(seed); s.cut=cut; s.H={}; s.C={}; s.log={}; s.inv={}; s.mk={}; s.named=[]; s.pl=[]; s.Lk={}; s.Fk={}; s.FL={}
    s.told=set(); s.sh=set(); s.tips=[None]; s.blk=[[]]; s.ka=[[]]; s.shp=[set()]; s.Fc=[[]]; s.tup={}; s.rel={}; s.Z=collections.defaultdict(list)
    s.terms={}; s.dec_ow=set(); s.int_pk=[]; s.used={}; s.clash=0; s.cnt=collections.Counter(); s.dep=[0]; s.Fl=[{}]; s.Sp=[set()]; s.Fm=[set()]; s.dt=set(); s.CR=[[]]
  def n(s): return s.R.getrandbits(48)
  def h(s,*k):
    if k not in s.H: s.H[k]=s.n()
    y=s.H[k]
    if k[0]!='pl' and s.log.setdefault(y,k)!=k: s.clash=1
    return y
  def c(s,*k):
    if k not in s.C: s.C[k]=s.n()
    return s.C[k]
  def luck(s,k,y):
    if k not in s.H: s.H[k]=y
  def ak(s,u): return s.h('ak',s.c('bl',u),s.c('kd',u[0])) if s.mk[u]['bl'] else s.h('pl',s.c('*ak',u))
  def nh(s,u): return s.h('nk',s.c('nk',u)) if s.mk[u]['nk'] else s.c('nh',u)
  def pr(s,u): return (s.h('pk',s.ak(u),s.nh(u)),s.c('ek',u))
  def enc(s,ek,pt,co): D=s.c('dem',ek>>1,co,pt); s.inv[(ek>>1,co,D)]=pt; return (co,D)
  def dec(s,u,E): return s.inv.get((s.c('ek',u)>>1,)+E)
  def pad(s,A,a): return s.c('pad',A,a)&7
  def us(s): return [(A,i) for A in s.named for i in (0,1)]
  def ow(s,q,j):
    p=s.pl[q]
    if p['ro'][j]: return s.h('ow',s.c('r',q,j),p['pk'][j])
    return s.h('pl',s.c('*ow',q,j)) if p['op'] else None
  def cm(s,sym,ow,a,j,v):
    if ow is not None: return s.h('cm',ow,a,j,v)
    y=s.h('pl',s.c('*cm',sym,a,j,v)); s.terms[(sym,a,j,v)]=y; return y
  def hon(s,o): return o and o[0][0] in (0,1,2)
  def plan(s,A,outs,ro,op,tp,w,fr,li=(),fi=()):
    m={s.pr(u):u for u in s.us()}; kl=(A,tuple((s.pr(o[0]) if s.hon(o) else o[0],)+o[1:] for o in outs),tp,w,fr,tuple((o[0],s.c('r',*o[1]) if isinstance(o[1],tuple) and s.ro(o[1]) else o[1])+o[2:] for o in li))
    fo=tuple(({s.pr(u):u for u in s.sh}.get(o[0],o[0]),)+o[1:] for o in outs); kf=(A,fo,tp,w,fr,fi)
    s.int_pk+=[(o[0][0],set(s.sh),list(s.named)) for o in outs if not s.hon(o)]
    if kl not in s.Lk:
      q=s.Lk[kl]=len(s.pl); o=[((A,0),w,None)]+[(m.get(x[0],x[0]),)+x[1:] for x in outs]+[None]*(2-len(outs))
      r=[ro[0]]+[bool(x) and (ro[j] or not s.hon(x) or s.mk[x[0]]['dk']) for j,x in enumerate(o) if j]
      p=dict(li=li,fi=fi,A=A,o=o,fo=[o[0]]+list(fo)+[None]*(2-len(outs)),ro=r,op=op,tp=tp,w=w,pk=[x and (s.pr(x[0]) if s.hon(x) else x[0])[0] for x in o]); s.pl.append(p)
      if s.R.random()<.04 and s.Z['ow']: s.luck(('pl',s.c('*ow',q,s.R.randrange(3))),s.R.choice(s.Z['ow'])[1])
      p['E']=[0]+[(s.c('e1',q,j),s.c('e2',q,j)) if not x or (s.hon(x) and not s.mk[x[0]]['dk']) else s.enc((s.pr(x[0]) if s.hon(x) else x[0])[1],(x[1],s.c('r',q,j),x[2]),s.c('co',q,j)) for j,x in enumerate(o) if j]
      U=[x for k,x in enumerate(s.pl[:-1]) if x['op'] and k not in s.told]
      if U and s.R.random()<.05: s.luck(('pl',s.c('*B',q)),U[-1]['B'])
      p['B']=s.h('B',s.c('th',q),s.ow(q,0),w,tp,tuple(o[3] for o in li)) if op else s.h('pl',s.c('*B',q)); p['a']=a=s.h('nm',p['B'])
      p['cm']=[s.cm((q,j),s.ow(q,j),a,j,x[1] if x else 0) for j,x in enumerate(o) if j]; p['y']=w^s.pad(A,a)
    return s.Lk[kl],s.Fk.setdefault(kf,len(s.Fk))
  def form(s,q,fee): p=s.pl[q]; return (p['a'],p['tp'],(s.cm((q,0),s.ow(q,0),p['a'],0,p['w']-fee),)+tuple(p['cm']),tuple(p['E']),p['y'],fee)
  def m(s,f): return (f[0],f[1],f[2][1:],f[3],f[4])
  def ch(s,t):
    while t: yield t; t=s.tips[t]
  def Lcr(s,t):
    out=[]
    for i,(a,tp,cm,E,y,fee,_,_) in enumerate(s.blk[t]):
      for A in s.named:
        q=[k for k,p in enumerate(s.pl) if p['A']==A and p['E'][1][1]==E[1][1]]; v=(y^s.pad(A,a))-fee
        if v>=0 and s.cm((q[0],0) if q else (A,E[1][1]),s.ow(q[0],0) if q else None,a,0,v)==cm[0]: out.append((i,0,(A,0),(q[0],0) if q else ('x',A),v,None,0))
      for j in (1,2):
        tb=[(k,b) for k,p in enumerate(s.pl) for b in (1,2) if p['E'][b]==E[j] and (s.hon(p['o'][b]) or not p['o'][b])]
        for u in s.us():
          if tb:
            k,b=tb[0]; o=s.pl[k]['o'][b]
            if o and o[0]==u:
              if s.cm((k,b),s.ow(k,b),a,j,o[1])==cm[j]: out.append((i,j,u,(k,b),o[1],o[2],0))
              continue
            if not o or not s.mk[o[0]]['dk'] or s.pl[k]['cm'][b-1]==cm[j]: continue
          x=s.dec(u,E[j])
          if x:
            w=s.h('ow',x[1],s.pr(u)[0])
            if s.h('cm',w,a,j,x[0])==cm[j]: out.append((i,j,u,x[1],x[0],x[2],1)); s.dec_ow.add(w)
    return out
  def name(s,u,r,c,key=None):
    if isinstance(r,tuple) and r[0]=='x': return r
    ro=not isinstance(r,tuple) or s.pl[r[0]]['ro'][r[1]]; rv=s.c('r',*r) if isinstance(r,tuple) else r
    if ro and s.mk[u]['nk']: return ('o',s.c('nk',u),rv,c)
    k=(u if ro else r,c)
    return k if key is None or s.used.setdefault(k,key)==key else ('fresh',key)
  def ro(s,r): return not isinstance(r,tuple) or (r[0]!='x' and s.pl[r[0]]['ro'][r[1]])
  def nf(s,u,r,c,f,key=None): return s.c('nf',str(s.name(u,r,c,key)),f)
  def st(s,t,f):
    z=[x for x in s.ch(t) if s.dep[x]<=f[6]]; return (f,tuple((g[2],(s.dep[x]-1)//3) for x in z for g in s.blk[x]),tuple(frozenset(s.Fl[t].get(e,())) for e in range(f[6]//3)))
  def Ls(s,t): return [(x,i,j,u,r,v,tx,s.blk[x][i][2][j],not any(s.nf(u,r,s.blk[x][i][2][j],f) in s.Fl[t].get(f,()) for f in range((s.dep[x]-1)//3,8))) for x in s.ch(t) for i,j,u,r,v,tx,_ in s.CR[x]]
  def Fs(s,t): return [(x,i,j,o,tx,o not in s.Sp[t]) for x in s.ch(t) for i,j,o,tx in s.Fc[x]]
  def post(s,t,b):
    f=b[0]; er=s.dep[t]//3; e=f[6]//3; Fl={k:set(v) for k,v in s.Fl[t].items()}
    if f[6]>s.dep[t] or er>e+1 or er>5: return
    for x in f[7]:
      if x[0] in Fl.get(e,()) or x[1] in Fl.get(e+1,()): return
      Fl.setdefault(er,set()).add(x[er-e])
    co={f[1] for x in s.ch(t) for f in s.blk[x]}
    if any(f[1] and f[1] in co for f in b): return
    n=len(s.tips); s.dep.append(s.dep[t]+1); s.Fl.append(Fl); s.Sp.append(set(s.Sp[t])); s.Fm.append(set(s.Fm[t])); s.tips.append(t); s.blk.append(b); s.shp.append(set(s.sh)); ka=[]; cr=[]; back={s.c('r',q,j):(q,j) for q in s.told for j in range(3) if s.pl[q]['ro'][j]}
    for i,f in enumerate(b):
      a,tp,cm,E,y,fee=f[:6]; q=s.rel.get(s.st(t,f)); ka.append(q is not None); c=[]
      if q is None: q=([k for k in s.told if s.pl[k]['op'] and s.m(s.form(k,1))==s.m(f)]+[None])[0]
      if q is not None:
        if q in s.Fm[n] or s.Sp[n]&set(s.pl[q]['fi']): s.bad=1
        s.Fm[n].add(q); s.Sp[n]|=set(s.pl[q]['fi']); s.cnt['spend']+=len(s.pl[q]['fi']); s.cnt['b']+=not ka[-1]
      elif any(p['a']==a and p['li'] for p in s.pl): s.cnt['twin real']+=1
      if q is not None: c=[(j,o[0],(q,j),o[1]-(0 if j else fee),o[2]) for j,o in enumerate(s.pl[q]['fo']) if s.hon(o)]
      for k in sorted(s.told):
        p=s.pl[k]
        if q is None and p['E'][1][1]==E[1][1] and s.ow(k,0) is not None:
          assert (p['A'],0) in s.sh; v=(y^s.pad(p['A'],a))-fee
          if v>=0 and s.h('cm',s.ow(k,0),a,0,v)==cm[0]: c.append((0,(p['A'],0),(k,0),v,None)); s.cnt['change']+=1
      for j in (1,2):
        tb=[(k,x) for k in sorted(s.told) for x in (1,2) if s.pl[k]['E'][x]==E[j] and (s.hon(s.pl[k]['fo'][x]) or not s.pl[k]['fo'][x])]
        if tb and q is not None: continue
        if tb:
          k,x=tb[0]; o=s.pl[k]['fo'][x]
          if o and s.ow(k,x) is not None and s.h('cm',s.ow(k,x),a,j,o[1])==cm[j]: c.append((j,o[0],(k,x),o[1],o[2])); s.cnt['copy']+=1
          if not o or not s.mk[o[0]]['dk'] or s.pl[k]['cm'][x-1]==cm[j]: continue
        for u in sorted(s.sh):
          x=(not tb or o[0]!=u) and s.dec(u,E[j])
          if x and s.h('cm',s.h('ow',x[1],s.pr(u)[0]),a,j,x[0])==cm[j]: c.append((j,u,back.get(x[1],x[1]),x[0],x[2])); s.cnt['dec']+=1
      for j,u,r,v,tx in c: cr.append((i,j,s.tup.setdefault(cm[j],(u,r,v,a,j)),tx))
    s.ka.append(ka); s.Fc.append(cr)
  def stop(s):
    on=lambda x: x not in s.cut; CR=[s.Lcr(t) for t in range(len(s.tips))]; s.CR=CR; T=s.terms; tv=set(T.values())
    if s.clash and on('clash'): return 'clash'
    own={s.form(q,f[5])[2][j]:((q,j),f[0],j,(s.pl[q]['o'][j] or (0,0))[1]-(0 if j else f[5])) for (f,_,_),q in s.rel.items() for j in range(3)}
    if on('tiea') and any(p['a']==s.pl[k]['a'] and q!=k and not p['op'] for q,p in enumerate(s.pl) for k in s.told): return 'tie a'
    O={s.blk[t][x[0]][2][x[1]]:x[2:4] for t in range(len(CR)) for x in CR[t]}; TN={s.nf(u,r,c,f):c for c,(u,r) in O.items() for f in range(8)}
    if on('tie') and (len(tv)<len(T) or any(own.get(y,k)!=k for k,y in T.items())): return 'tie'
    P=[(q,j,s.ow(q,j)) for q,p in enumerate(s.pl) for j in range(3) if s.ow(q,j) is not None]
    if on('owner') and any(not s.pl[q]['ro'][j] and (w in s.dec_ow or any(w==z[2] and z[:2]!=(q,j) for z in P)) for q,j,w in P): return 'owner'
    if on('pk') and len({s.nh(u) for u in s.us()})<len(s.us()): return 'pk'
    for pk,sh,nm in s.int_pk:
      if any(s.pr(u)[0]==pk and u not in sh and on('blind' if u[0] in nm else 'unnamed') for u in s.us()): return 'blind-pk'
    un={p['E'][j][1] for q,p in enumerate(s.pl) if q not in s.told for j in (1,2)}
    for t in range(1,len(s.tips)):
      if on('blind') and any(x[6] and x[2] not in s.shp[t] for x in CR[t]): return 'blind'
      c=[x for z in s.ch(t) for f in s.blk[z] for x in f[2]]
      sp=[y for z in s.ch(t) for f in s.blk[z] for y in {TN[x] for w in f[7] for x in w if x in TN}]
      if len(set(c))<len(c) or (on('rep') and len(set(sp))<len(sp)): return 'repeat'
      for f,k in zip(s.blk[t],s.ka[t]):
        if on('early') and any(E[1] in un for E in f[3][1:]): return 'early'
        if k: continue
        if on('stray') and (any(x in tv for x in f[2]) or any(p['a']==f[0] and not p['op'] for p in s.pl)): return 'stray'
        q=([q for q,p in enumerate(s.pl) if p['op'] and s.m(s.form(q,1))==s.m(f)]+[None])[0]; ci=[o[3] for o in s.pl[q]['li']] if q is not None else []
        if on('name') and any(x in s.dt or (x in TN and TN[x] not in ci) for w in f[7] for x in w): return 'stray name'
        if q is not None and on('dev') and (s.form(q,f[5])!=f[:6] or any(x not in c for x in ci) or any(((ci+[0,0])[i]==y)!=(f[7][i]==tuple(s.nf(*O[y],y,f[6]//3+d) for d in (0,1))) for y in O for i in (0,1))): return 'dev'
  def diff(s):
    for t in range(1,len(s.tips)):
      L=sorted((i,j,u,v,str(x),str(s.name(u,r,s.blk[t][i][2][j]))) for i,j,u,r,v,x,_ in s.CR[t])
      F=sorted((i,j,o[0],o[2],str(x),str(s.name(o[0],o[1],s.blk[t][i][2][j],o))) for i,j,o,x in s.Fc[t])
      if L!=F or sorted(x[:3]+(x[8],bool(s.ro(x[4]))) for x in s.Ls(t))!=sorted(x[:3]+(x[5],bool(s.ro(x[3][1]))) for x in s.Fs(t)): return 1
  def step(s):
    R=s.R; Z=s.Z; k=R.choices(range(6),[.4,2,5,5,5,6])[0]; t=R.randrange(max(0,len(s.tips)-3),len(s.tips)); lk=lambda: R.random()<.015
    if k==0 and len(s.named)<3:
      A=len(s.named)
      if s.named and R.random()<.25 and not s.mk[(A,1)]['nk']:
        u=R.choice(s.us()); s.C.setdefault(('nh',(A,1)),s.nh(u)); s.luck(('pl',s.c('*ak',(A,1))),s.ak(u)); s.C.setdefault(('ek',(A,1)),s.c('ek',u)^R.randrange(4))
      s.named.append(A)
    if not s.named: return
    u=R.choice(s.us())
    if k==1 and (u[1] or s.mk[u]['dk']): s.sh.add(u); Z['pr'].append(s.pr(u))
    if k==2:
      outs=[]
      for _ in range(R.randint(0,2)):
        pk,ek=R.choice(Z['pr']); x=[R.choice(s.us()),R.choice(s.us()),(pk,ek),(pk,ek^1),(9,ek)][R.randrange(5)]
        if lk(): x=s.pr((R.randrange(3),R.randrange(2)))
        outs.append((x,R.choice([0,5]),R.choice('ab')))
      if Z['int'] and R.random()<.3: A,o,tp=R.choice(Z['int']); m={s.pr(v):v for v in s.us()}; outs=[(m.get(x[0],x[0]),)+x[1:] for x in o]
      else: A,tp=u[0],R.randint(1,5)
      Z['int'].append((A,outs,tp)); I=[x for x in s.Ls(t) if x[3][0]==A and x[8]]; I=sorted(R.sample(I,min(len(I),R.randint(0,2))),key=lambda x:x[7]); op=R.random()<.7 and all(s.ro(x[4]) and s.mk[x[3]]['bl'] for x in I)
      l,f=s.plan(A,outs,[R.random()<.55 for _ in range(3)],op,0 if I else tp,6,0,tuple((x[3],x[4],x[5],x[7]) for x in I),tuple(s.tup[x[7]] for x in I))
      if s.FL.setdefault(f,l)!=l or len(set(s.FL.values()))<len(s.FL): s.bad=1
    if k==3 and s.pl:
      q=R.randrange(max(0,len(s.pl)-3),len(s.pl)); p=s.pl[q]
      a=not any(s.m(f)==s.m(s.form(q,1)) for z in s.ch(t) for f in s.blk[z]) and {o[3] for o in p['li']}<={x[7] for x in s.Ls(t) if x[8]}
      if a!=(q not in s.Fm[t] and set(p['fi'])<={x[3] for x in s.Fs(t) if x[5]}): s.bad=1
      if not a: return
      e=s.dep[t]//3; fl=lambda w: any(w[d] in s.Fl[t].get(e+d,()) for d in (0,1)); N=[tuple(s.nf(o[0],o[1],o[3],e+d) for d in (0,1)) for o in p['li']]
      if N!=[tuple(s.nf(o[0],o[1],x[3],e+d,o) for d in (0,1)) for o,x in zip(p['fi'],p['li'])]: s.bad=1
      for i in range(len(N),2):
        w=[tuple(s.c('d',q,i,r,e+d) for d in (0,1)) for r in range(9)]; N.append([x for x in w if not fl(x)][0])
        if not p['op']: s.dt|=set(w[0]); s.bad|=fl(w[0])
      s.sh|={o[0] for o in p['fi'] if s.ro(o[1]) and s.mk[o[0]]['nk']}; Z['n']+=[x for w in N for x in w]
      s.told.add(q); s.sh|={o[0] for j,o in enumerate(p['fo']) if s.hon(o) and (p['ro'][j] or (p['op'] and not j))}
      f=s.form(q,R.randint(1,2))+(s.dep[t],tuple(N)); s.rel[s.st(t,f)]=q; Z['f'].append(f); Z['ow']+=[(p['E'][j or 1],s.ow(q,j),(p['o'][j] or (0,0))[1],j) for j in range(3) if s.ow(q,j) is not None]; Z['r']+=[s.c('r',q,j) for j in range(3) if p['ro'][j]]
      B=R.choice(s.named)
      if lk() and B!=p['A']: s.luck(('pl',s.c('*cm',(B,p['E'][1][1]),f[0],0,(f[4]^s.pad(B,f[0]))-f[5])),f[2][0])
      if p['op']: Z['tw'].append(q); l=s.dep[R.randrange(max(0,len(s.tips)-3),len(s.tips))]; o=(p['li'] or [0])[0]; Z['f'].append(s.form(q,3)+(l,tuple(tuple(s.nf(x[0],x[1],x[3],l//3+d) if R.random()<.96 else s.n() for d in (0,1)) for x in p['li'])+tuple(tuple(s.nf(o[0],o[1],o[3],l//3+2+d) if o and R.random()<.3 else s.n() for d in (0,1)) for i in range(len(p['li']),2))))
    if k==4 and Z['f']:
      c={x for z in s.ch(t) for f in s.blk[z] for x in f[2]}; g=[f for f in Z['f'][-6:] if R.random()<.02 or (not c&set(f[2]) and (f[5]==3 or s.st(t,f) in s.rel))]
      if g: s.post(t,[R.choice(g)])
    if k==5:
      tw=s.pl[R.choice(Z['tw'])] if Z['tw'] and R.random()<.5 else R.choice(s.pl) if s.pl and lk() else None
      a=tw['a'] if tw else R.randrange(4); cm=[s.n()]; E=[0]; y=R.randrange(8)
      for j in (1,2):
        c=R.randrange(5); e,m=(s.n(),s.n()),s.n()
        if c<2:
          pk,ek=s.pr(u) if lk() else R.choice(Z['pr']); r=s.c('r',len(s.pl)-R.randrange(2),j) if lk() else R.choice(Z['r']+[s.n()]); v=R.choice([0,5])
          if Z['ow'] and R.random()<.06: s.luck(('ow',r,pk),R.choice(Z['ow'])[1])
          if tw and tw['op'] and R.random()<.12: r=s.n(); v=(tw['o'][j] or (0,0))[1]; s.luck(('ow',r,pk),s.ow(s.pl.index(tw),j))
          w=s.H.setdefault(('ow',r,pk),s.n())
          if Z['f'] and lk(): s.luck(('cm',w,a,j,v),R.choice(Z['f'])[2][j])
          e,m=s.enc(ek,(v,r,'z'),s.n()),s.H.setdefault(('cm',w,a,j,v),s.n())
        if c in (2,3) and Z['ow']: e,w,v,_=R.choice(Z['ow']); m=s.H.setdefault(('cm',w,a,j,v),s.n())
        if s.pl and lk(): q=len(s.pl)-1; e=s.pl[q]['E'][j]; m=s.cm((q,j),s.ow(q,j),a,j,(s.pl[q]['o'][j] or (0,0))[1])
        E.append(e); cm.append(m)
      c0=[x for x in Z['ow'] if not x[3]]
      if c0 and R.random()<.5:
        e,w,_,_=R.choice(c0); E[1]=(R.choice([e[0],s.n()]),e[1]); v=R.randrange(7); cm[0]=s.H.setdefault(('cm',w,a,0,v),s.n())
        if tw: y=tw['y']^tw['w']^(v+1)
      if R.random()<.97 and set(cm)&{x for z in s.ch(t) for f in s.blk[z] for x in f[2]}: return
      s.post(t,[(a,R.choice([tw['tp'],0]) if tw else 0,tuple(cm),tuple(E),y,1,s.dep[t],((s.n(),s.n()),(R.choice(Z['n']) if Z['n'] and lk() else s.c('d',len(s.pl)-1,1,0,s.dep[t]//3) if lk() else s.n(),s.n())))])
def run(seed,cut,C):
  s=G(seed,cut); s.bad=0; s.Z['pr'].append((7,8)); s.named.append(0)
  for A in range(3):
    for i in (0,1): nk=s.R.random()<.7; s.mk[(A,i)]=dict(nk=nk,bl=nk and s.R.random()<.8,dk=s.R.random()<.35)
  for i in range(70):
    s.step(); w=s.stop()
    if w: C['stop '+w]+=1; break
    C['moves']+=1
    if s.bad or s.diff(): C['FAULT']+=1; C['first']=C['first'] or seed; break
  C.update(s.cnt)
N=int(sys.argv[1])
for cut in sys.argv[2:]:
  if not set(cut.split('+'))<=set('none clash tiea tie owner pk blind unnamed rep early stray name dev'.split()): sys.exit('unknown stop '+cut)
  C=collections.Counter()
  for z in range(1,N+1): run(z,cut.split('+'),C)
  print(cut,N,dict(sorted(C.items())),flush=True)
