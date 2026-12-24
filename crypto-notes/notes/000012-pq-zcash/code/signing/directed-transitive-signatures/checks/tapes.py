# tapes.py a|b|c|d|e, or x CONTROL : toy of the scheme without key cycle. Ideal cells, real tapes and stacks, every read checked against the key order; rows are 2-3 spines with malicious profiles.
import random,sys
from collections import Counter
from cells import W,Order,INF
import graphs as gr
r=random.Random(11); CT=Counter(); rk=gr.rk; PASS='pass'; JK='J'; ONE=(None,None)
class M:
  def __init__(m,K,l,LAM,off=(),u=None):
    m.K,m.LAM,m.off=K,LAM,set(off); m.w=w=W(2,l,r)
    if u: w.u=u; w.pre={u}
    m.H=((2*l+1)*3**(LAM-1)).bit_length()+1; assert (2*l+1)*3**(LAM-1)<2**(m.H-1); m.H-=3*('fewtiers' in m.off)
    m.names=[]; m.c={}
    for k in range(K+1):
      for n in 'YPS':
        if (n,k)!=('S',K) and not((n,k)==('P',K) and 'noPK' in m.off): m.names.append((n,k)); m.c[n,k]=[Tape(m,'Y') for _ in range(m.H)] if n=='Y' else Tape(m,n)
    m.cache={}
  # ---- rows: closed ('c',lev,a,b,F,L,E,acc); open ('n',lev,kids)
  def tok(m,t): return t if (t==PASS or t in m.w.pre or ('noverify' in m.off and t is not None)) else None
  def segs(m,T): return [T] if T[0]=='c' else [s for x in T[2] for s in m.segs(x)]
  def ok(m,x,y): return x[3]==y[2] and all(x[5][j] is None or x[5][j]!=y[4][j] for j in range(rk(x[3])+1,m.K+1))
  def mg(m,x,y,lev=0): return ('c',lev,x[2],y[3],tuple(a if a is not None else b for a,b in zip(x[4],y[4])),tuple(b if b is not None else a for a,b in zip(x[5],y[5])),x[6]|y[6],x[7] and y[7])
  def fold(m,l):
    o=l[0]
    for x in l[1:]:
      if not m.ok(o,x): return None
      o=m.mg(o,x)
    return o
  def wf(m,s):
    for j in range(1,m.K+1):
      F,L=s[4][j],s[5][j]
      if 'iff' not in m.off and (F is None)!=(L is None): return False
      if ('rankj' not in m.off and any(x is not None and rk(x)<j for x in (F,L))) or (rk(s[2])>=j and F!=s[2]) or (rk(s[3])>=j and L!=s[3]): return False
      if m.off&{'iff','rankj'} and j>1 and any(s[i][j] is not None and (s[i][j-1] is None or rk(s[i][j-1])>rk(s[i][j])) for i in (4,5)): return False
      if not m.off&{'iff','rankj'} and j>1 and F is not None and s[4][j-1] is None: return False   # and then at all lower k
      if not m.off&{'iff','rankj'} and any(s[i][j] is not None and rk(s[i][j])>j and s[i][j+1]!=s[i][j] for i in (4,5)): return False   # one of rank >k recurs at k+1
    return s[7]
  def shape(m,T,lf=True,rt=True):
    if T[0]=='c': return T[1]==0 or not(lf or rt)
    k=T[2]; return (lf or rt) and 2<=len(k)<=3 and all(x[1]==T[1]-1 and m.shape(x,lf and i==0,rt and i==len(k)-1) for i,x in enumerate(k))
  def row(m,T):
    if T is None or T==JK: return None
    c=m.cache.get(id(T))
    if c is None:
      s=m.segs(T); o=m.fold(s) if T[1]<m.LAM and m.shape(T) and all(map(m.wf,s)) else None
      if o and 'cutin' in m.off and o[4:6]!=m.leaf(o[2],o[3])[4:6]: o=None
      c=m.cache[id(T)]=(T,o and (o,sum(3**x[1] for x in s)))
    return c[1]
  def close(m,T):
    if T[0]=='c': return T
    k=[m.close(x) for x in T[2]]; good=True
    if len(k)==3:
      i=r.getrandbits(1); good=m.ok(k[i],k[i+1]); k[i:i+2]=[m.mg(k[i],k[i+1])]
    good=good and m.ok(*k); o=m.mg(k[0],k[1],T[1]); CT['noncompliant']+=not good
    return o if good else o[:7]+(False,)
  def fix(m,T,lf=True,rt=True):
    if T[0]=='c' or not(lf or rt): return m.close(T)
    return ('n',T[1],tuple(m.fix(x,lf and i==0,rt and i==len(T[2])-1) for i,x in enumerate(T[2])))
  def ins(m,T,B,rt):
    if T[1]==B[1]: return [T,B] if rt else [B,T]
    k=list(T[2]); k=k[:-1]+m.ins(k[-1],B,rt) if rt else m.ins(k[0],B,rt)+k[1:]
    return [('n',T[1],tuple(k))] if len(k)<4 else [('n',T[1],tuple(k[:2])),('n',T[1],tuple(k[2:]))]
  def mul(m,*xs):
    o=ONE
    for y in xs:
      t=m.tok(o[1]); t=t if t is not None else m.tok(y[1]); A,B=o[0],y[0]
      if A is None or B is None: o=(B if A is None else A,t); continue
      a,b=m.row(A),m.row(B)
      if not(a and b and m.ok(a[0],b[0])): o=(JK,t); continue
      z=m.ins(A,B,1) if A[1]>=B[1] else m.ins(B,A,0); T=z[0] if len(z)==1 else ('n',z[0][1]+1,tuple(z))
      if T[1]>=m.LAM:
        p=m.close(T)[7]; CT['pass made']+=p; o=(JK,t if t is not None else PASS if p and 'nopass' not in m.off else None)
      else: o=(m.fix(T),t)
    return o
  def sound(m,l):
    l=[x[0] for x in l if x[0] is not None]; z=[m.row(x) for x in l]
    if not l or not all(z): return None
    o=m.fold([x[0] for x in z]); return o and (o,sum(x[1] for x in z))
  def hi(m,o,k,e):
    if 'nofill' in m.off and e is not None: return True
    if e is not None and 'k+1' not in m.off: return all(x==(e if e is not None and rk(e)>=j else None) for j in range(k+1,m.K+1) for x in (o[4][j],o[5][j]))
    if 'k+1' in m.off: return k==m.K or o[4][k+1]==e==o[5][k+1]
    return all(x is None or rk(x)<=k or x==e for x in o[4][1:]+o[5][1:])
  # ---- reads
  def rd(m,t,S,cur):
    m.w.need(t.hi,cur); c=m.cache.get(id(S))
    if c is None: c=m.cache[id(S)]=(S,t.parse(S))
    return c[1]
  def ht(m,k,S,upto,cur):
    for s in range(upto):
      p=m.rd(m.c['Y',k][s],S[s],cur)
      if p['holds'] or not p['void']: return s,p
    return upto,None
  def ends(m,X,k,cur):   # None if not reached
    if k==0: return X['s'],X['t']
    e=m.ends(X,k-1,cur)
    if e is None or m.short(X,k-1,cur): return None
    o=[]
    for i,n in enumerate('PS'):
      if rk(e[i])>k-1: o.append(e[i])
      else: z=m.sound(m.rd(m.c[n,k-1],X[n,k-1],cur)['list']); o.append(z[0][3-i] if z else 0)
    return tuple(o)
  def empty(m,e,k): return k>=1 and e[0]==e[1]
  def short(m,X,k,cur):
    e=m.ends(X,k,cur)
    if m.empty(e,k): return rk(e[0])<=k
    g,p=m.ht(k,X['Y',k],m.H,cur)
    if g==m.H: return False
    z=m.sound(p['list']); return bool(z) and z[0][2:4]==e and ('norank' in m.off or m.hi(z[0],k,None)) and ('noweight' in m.off or z[1]>=2**g)
  def used(m,X,c,cur):
    n,k=c; e=m.ends(X,k,cur)
    if e is None or m.empty(e,k): return False
    return n=='Y' or (not m.short(X,k,cur) and rk(e['PS'.index(n)])<=k)
  def val(m,X,c,cur):
    if not m.used(X,c,cur): return ONE
    p=m.ht(c[1],X[c],m.H,cur)[1] if c[0]=='Y' else m.rd(m.c[c],X[c],cur)
    key=('v',id(p))
    if key not in m.cache: m.cache[key]=(p,m.mul(*p['list']))
    return m.cache[key][1]
  def J(m,L,R,k,cur):
    if k==0 or (m.ends(L,k,cur)[1]==m.ends(R,k,cur)[0] and 'nodrop' not in m.off): return ONE
    return m.mul(m.val(L,('S',k-1),cur),m.J(L,R,k-1,cur),m.val(R,('P',k-1),cur))
  def held(m,X,c,cur):
    p=m.ht(c[1],X[c],m.H,cur)[1] if c[0]=='Y' else m.rd(m.c[c],X[c],cur)
    return p['tok'] if p and p['holds'] else None
  def fresh(m,c,e,void=0): return [t.fresh(e,void) for t in m.c[c]] if c[0]=='Y' else m.c[c].fresh(e)
  def form(m,k,ins,J):
    out=[]
    for s,t in enumerate(m.c['Y',k]):
      h={c:m.ht(k,S,s,t.lo) for c,S in ins.items()}; live=[c for c in ins if h[c][1] is None]
      D=lambda c: m.mul(*h[c][1]['list']) if c in ins else ONE
      if len(live)==2: out.append(t.fresh(ONE,1))
      elif live: out.append(t.step(ins[live[0]][s],(ONE,m.mul(J,D(1))) if live[0]==0 else (m.mul(D(0),J),ONE)))
      else:
        if s and out[-1][0]=='f': e=out[-1][1]
        else: e=m.mul(D(0),J,D(1))
        out.append(('f',e,t.fresh(e,0)))
    out=[x[2] if x[0]=='f' else x for x in out]
    if all(m.tidy(k,S)[0] for S in ins.values()):
      CT['tidy']+=1; td,la=m.tidy(k,out); CT['tidy, fail']+=not td
      hs=sorted([m.ht(k,S,m.H,INF)[0] for S in ins.values()]+[-1,-1])[-2:]; gs=max(hs[1],hs[0]+1)
      if gs<m.H:
        CT['tidy, height']+=1; g,p=m.ht(k,out,m.H,INF)
        if m.tok(J[1]) is not None: CT['tidy, fail']+=not la
        if not la:
          CT['tidy, fail']+=g!=gs
          li=lambda c: m.ht(k,ins[c],m.H,INF)[1]['list'] if c in ins else []
          z=m.sound(li(0)+[J]+li(1))
          if z: z2=m.sound(p['list']); CT['tidy, sound']+=1; CT['tidy, fail']+=not(z2 and z2[0][2:6]==z[0][2:6] and z2[1]>=z[1])
    return out
  def merge(m,L,R):
    if R is None: Z={'s':L['s'],'t':L['t']}; I=(L,)
    else: assert L['t']==R['s']; Z={'s':L['s'],'t':R['t']}; I=(L,R)
    for i,c in enumerate(m.names):
      n,k=c; cur=m.c[c][0].lo if n=='Y' else m.c[c].lo
      tk=next((t for d in m.names[:i] for X in I if not('usedonly' in m.off and not m.used(X,d,cur)) for t in [m.held(X,d,cur)] if t is not None),None)
      if tk is not None and 'norule' not in m.off: Z[c]=m.fresh(c,(None,tk)); continue
      re=[j for j in range(len(I)) if m.ends(I[j],k,cur) is not None]
      if len(re)==2:
        J=m.J(L,R,k,cur); CT['J token']+=n=='Y' and J[1] is not None
        if n=='Y': Z[c]=m.form(k,{j:I[j][c] for j in re if m.used(I[j],c,cur) or 'nomask' in m.off},J); continue
        a=int(n=='S'); A,B=I[a],I[1-a]
        if not m.short(A,k,cur): Z[c]=m.c[c].step(A[c],ONE)
        elif not m.short(B,k,cur):
          y=m.val(A,('Y',k),cur); e=m.mul(y,J) if n=='P' else m.mul(J,y)
          Z[c]=m.c[c].step(B[c],e) if m.used(B,c,cur) or 'stepunused' in m.off else m.fresh(c,e)
        else: Z[c]=m.fresh(c,ONE)
      elif re: Z[c]=m.form(k,{re[0]:I[re[0]][c]},ONE) if n=='Y' else m.c[c].step(I[re[0]][c],ONE)
      else: Z[c]=m.fresh(c,ONE)
    return Z
  def tidy(m,k,S):
    g,p=m.ht(k,S,m.H,INF); u=m.w.u
    td=all(m.rd(m.c['Y',k][s],S[s],INF)['b']<u for s in range(g)) and (p is None or p['lat'] or p['b']<u)
    return td,bool(p and p['lat'] and (td or 'latnotidy' in m.off))
  def good(m,X,why=None):
    for c in m.names:
      n,k=c
      if n=='Y':
        td,la=m.tidy(k,X[c])
        if la: return True
        if m.used(X,c,INF) and not td and 'notidy' not in m.off: return why and why.append((c,'untidy'))
      else:
        p=m.rd(m.c[c],X[c],INF)
        if p['lat']: return True
        if m.used(X,c,INF):
          i='PS'.index(n); z=m.sound(p['list']); e=m.ends(X,k,INF)
          if not(p['b']<m.w.u and z and z[0][2+i]==e[i] and rk(z[0][3-i])>k and m.hi(z[0],k,z[0][3-i])): return why and why.append((c,'test',p['b'],bool(z)))
    return True
  def firstlat(m,X): return next((c for c in m.names if (m.tidy(c[1],X[c])[1] if c[0]=='Y' else m.rd(m.c[c],X[c],INF)['lat'])),None)
  def top(m,X):
    a,b=[],[]
    for k in range(m.K+1):
      ls=lambda c:(m.ht(k,X[c],m.H,INF)[1] if c[0]=='Y' else m.rd(m.c[c],X[c],INF))['list'] if m.used(X,c,INF) else []
      if m.short(X,k,INF): return [s for x in a+ls(('Y',k))+b if x[0] is not None for s in m.segs(x[0])]
      if k==m.K: return None
      a=a+ls(('P',k)); b=ls(('S',k))+b
  def topok(m,X):
    if m.firstlat(X): return True
    z=m.top(X); return bool(z) and z[0][2]==X['s'] and z[-1][3]==X['t'] and all(x[3]==y[2] and x[7] for x,y in zip(z,z[1:]))
  def leaf(m,a,b): return ('c',0,a,b,tuple(None if not j else a if rk(a)>=j else b if rk(b)>=j else None for j in range(m.K+1)),tuple(None if not j else b if rk(b)>=j else a if rk(a)>=j else None for j in range(m.K+1)),frozenset([(a,b)]),True)
  def src(m,x,v,y):
    X={c:m.fresh(c,ONE) for c in m.names}; X['s'],X['t']=x,y
    if v is None: X['Y',0]=m.fresh(('Y',0),(m.leaf(x,y),None))
    else: X['P',0]=m.fresh(('P',0),(m.leaf(x,v),None)); X['S',0]=m.fresh(('S',0),(m.leaf(v,y),None))
    return X
class Tape:
  def __init__(o,m,kind):
    o.m,o.k=m,kind; w=o.w=m.w; o.r=[];o.Y=[];o.X=[]
    for j in range(w.l): o.r.append(w.key()); o.Y.append(w.key()); o.X.append({a:w.key() for a in (1,2,3)})
    o.t=[{a:w.key() for a in (1,2,3)} for j in range(w.l)]; o.tt=w.key(); o.lo,o.hi=o.r[0],o.tt; o.one=(ONE,ONE) if kind=='Y' else ONE
  def nz(o,p): t=o.tk(p); return ((p[0][0],t),(p[1][0],None))
  def em(o,a,b): m=o.m; return o.nz((m.mul(o.nz(a)[0],o.nz(b)[0]),m.mul(o.nz(b)[1],o.nz(a)[1]))) if o.k=='Y' else m.mul(a,b) if o.k=='P' else m.mul(b,a)
  def tk(o,e): v=lambda t:t if (t==PASS or t in o.w.pre) else None; return next((v(x[1]) for x in (e if o.k=='Y' else [e]) if v(x[1]) is not None),None)
  def arc(o,j,z,cur): o.w.need(o.r[j],cur); return 4*z//o.w.q
  def walk(o,S,upto,cur):
    out=[]
    for j in range(upto):
      z,F=S; a=o.arc(j,z,cur); on,G,N=o.w.dec(o.Y[j],F,cur)
      if on and a>=1: S=o.w.dec(o.X[j][a],N,cur); out.append((a,G))
      else: S=N; out.append((a,None))
    return out,S
  def es(o,lv,cur): return [o.one if G is None else o.w.dec(o.t[j][a],G,cur) for j,(a,G) in enumerate(lv)]
  def parse(o,S):
    w=o.w; lv,T=o.walk(S,w.l,INF); b=sum((a>=2)<<j for j,(a,_) in enumerate(lv)); e=o.es(lv,INF); vd,top=w.dec(o.tt,T,INF)
    tc=b if b in w.pre else next((o.tk(x) for x in e if o.tk(x) is not None),None); to=top[1] if (top[1]==PASS or top[1] in w.pre) else None
    ls=[x[0] for x in e]+[top]+[x[1] for x in e[::-1]] if o.k=='Y' else e+[top] if o.k=='P' else [top]+e[::-1]
    return dict(b=b,void=vd,list=ls,holds=tc is not None or to is not None,lat=tc is not None or (to is not None and b<w.u),tok=tc if tc is not None else to)
  def fresh(o,e,void=0):
    w=o.w; S=(o.tt,(void,e))
    for j in reversed(range(w.l)): S=((w.q//8+w.noise())%w.q,(o.Y[j],(0,None,S)))
    return S
  def step(o,Sp,e):
    w=o.w
    def pr(j,cur,do=True):
      lv,_=o.walk(Sp,w.l,cur); b=sum((a>=2)<<i for i,(a,_) in enumerate(lv)); es=o.es(lv[:j+1],cur)
      if not do: return None
      x=e if b not in w.pre else o.em(e,((None,b),ONE) if o.k=='Y' else (None,b))
      for y in es: x=o.em(x,y)
      return x
    zs=[(o.walk(Sp,j,o.r[j])[1][0]+3*w.q//8+w.noise())%w.q for j in range(w.l)]; ap=[a for a,_ in o.walk(Sp,w.l,INF)[0]]
    i=next((j for j in range(w.l) if 4*zs[j]//w.q>ap[j]),w.l)   # only to skip products never parsed; reads are still checked
    x=pr(w.l-1,o.tt,i==w.l); S=(o.tt,(0,((JK,None if 'wrapdrop' in o.m.off else o.tk(x)) if o.k=='Y' else x) if x else None))
    for j in reversed(range(w.l)):
      k=o.Y[j]; a0=o.arc(j,o.walk(Sp,j,k)[1][0],k); a=o.arc(j,zs[j],k); N={};G={}
      for c in range(a0+1,4): N[c]=(o.X[j][c],o.walk(Sp,j+1,o.X[j][c])[1]); G[c]=(o.t[j][c],pr(j,o.t[j][c],j==i and c==a))
      S=(zs[j],(k,(1,G[a],N[a]) if a>a0 else (0,None,S)))
    return S
  def make(o,ls,b,void=0,cur=None,old=None,fake=False):   # ls: elements in list order, padded by units
    w=o.w; arcs=[2*(b>>j&1)+r.getrandbits(1) for j in range(w.l)]; n=(2 if o.k=='Y' else 1)*w.l+1; ls=list(ls)
    while len(ls)<n: ls.insert(r.randint(0,len(ls)),ONE)
    if fake: ls=[(x[0],r.choice([None,'x'])) for x in ls]
    if o.k=='S': ls=ls[::-1]
    e=[(ls[j],ls[-1-j]) if o.k=='Y' else ls[j] for j in range(w.l)]; top=ls[w.l]
    if cur is not None:
      j=r.randrange(w.l); e[j]=((e[j][0][0],cur),e[j][1]) if o.k=='Y' else (e[j][0],cur)
    S=(o.tt,(void,(top[0],old if old is not None else top[1])))
    for j in reversed(range(w.l)):
      on=e[j]!=o.one or (arcs[j] and r.random()<.3)
      if on and not arcs[j]: arcs[j]=1
      z=arcs[j]*w.q//4+r.randrange(w.q//4)
      S=(z,(o.Y[j],(1,(o.t[j][arcs[j]],e[j]),(o.X[j][arcs[j]],S)) if on else (int(arcs[j]==0 and r.random()<.5),None,S)))
    return S
nodes=lambda k:[0,1,2] if k==0 else [('v',a,k) for a in (0,1)]
def hostile(m,s,t,pl,force=None):
  K,w,H=m.K,m.w,m.H; ge=lambda k,h=K:[v for j in range(k,h+1) for v in nodes(j)]; okl=[b for b in range(w.u) if b not in w.pre]; okb=lambda:r.choice(okl if r.random()<.1 or len(okl)<2 else okl[:-1])
  tokn=lambda:r.choice([PASS]+sorted(w.pre))
  def seg(a,b,lev,top,pn=.4):
    while 1:
      F=[None]*(K+1);L=[None]*(K+1)
      for j in range(1,K+1):
        on=rk(a)>=j or rk(b)>=j or r.random()<(.6 if 'rankj' in m.off and j>top>0 else pn if j<=top or m.off&{'k+1','iff','norank'} else pn/5); pool=(ge(j,max(j,top) if r.random()<.85 else K) if 'rankj' not in m.off or j<=top or not top else nodes(top))+[x for x in (a,b) if rk(x)>=j]*6
        F[j]=a if rk(a)>=j else r.choice(pool) if on else None; L[j]=b if rk(b)>=j else r.choice(pool) if (on if 'iff' not in m.off else on or r.random()<.3) else None
      if not m.off&{'iff','rankj'}:
        for Z_ in (F,L):
          for j in range(1,K):
            if Z_[j] is not None and rk(Z_[j])>j: Z_[j+1]=Z_[j]
        for j in range(2,K+1):
          if F[j-1] is None and r.random()<.7: F[j]=L[j]=None
      x=('c',lev,a,b,tuple(F),tuple(L),frozenset(),True)
      if m.wf(x): CT['seg']+=1; CT['seg with inner hub']+=x[4:6]!=m.leaf(a,b)[4:6]; return x
  def sk(lev,lf=True,rt=True,big=0):
    if lev==0 or not(lf or rt): return lev
    n=3 if big or r.random()<.5 else 2; return (lev,[sk(lev-1,lf and i==0,rt and i==n-1,big) for i in range(n)])
  cnt=lambda x:1 if isinstance(x,int) else sum(map(cnt,x[1]))
  def rows(a,b,k,e,mx,big=0):
    for _ in range(12):
      sh=[sk(m.LAM-1 if big else r.choice([0,0,0,1,r.randrange(m.LAM)]),big=big) for _ in range(mx if big else r.randint(1,mx))]
      p=[a]+[r.choice(ge(k if r.random()<.6 else 0,k)) for _ in range(sum(map(cnt,sh))-1)]+[b]; it=iter(zip(p,p[1:]))
      bd=lambda x: seg(*next(it),x,k,.5/len(p)+.05*(len(p)<6)) if isinstance(x,int) else ('n',x[0],tuple(bd(y) for y in x[1]))
      l=[(bd(x),None) for x in sh]; z=m.sound(l)
      if z and m.hi(z[0],k,e): return l,z[1]
    return [(m.leaf(a,b),None)],1
  def je(): return (r.choice([None,None,JK,m.leaf(r.choice(ge(0)),r.choice(ge(0)))]),None)
  def jt(t,h=.06): return t.make([je() for _ in range(r.randint(0,w.l+1))],r.randrange(w.N),r.getrandbits(1),tokn() if r.random()<h else None,tokn() if r.random()<2*h else None)
  def lt(t):
    u=r.random(); l=[je() for _ in range(r.randint(0,w.l+1))]; v=r.getrandbits(1); fk=r.random()<.5
    return t.make(l,r.choice(sorted(w.pre)),v,fake=fk) if u<.33 else t.make(l,r.randrange(w.N),v,tokn(),fake=fk) if u<.66 else t.make(l,r.randrange(w.u),v,None,tokn(),fake=fk)
  def stack(k,g,l,lat=False,low=None): return [t.make([je() for _ in range(2)],(low or okb)(),1) if s<g else (lt(t) if lat else t.make(l,okb(),0,fake=r.random()<.2)) if s==g else jt(t,.2) for s,t in enumerate(m.c['Y',k])]
  hj=r.choice([0,0,0,0,.06])
  def junk(c):
    if c[0]!='Y': return jt(m.c[c],hj) if hj else m.c[c].make([je()],r.choice([b for b in range(w.N) if b not in w.pre]))
    nb=lambda:r.choice([b for b in range(w.N) if b not in w.pre])
    if hj and r.random()<.4: return [jt(t,.15) for t in m.c[c]]
    return stack(c[1],r.randint(0,H),[je()],hj and r.random()<.1,nb)
  X={c:junk(c) for c in m.names}; X['s'],X['t']=s,t; f,l=s,t; lowb=(lambda:r.choice([b for b in range(w.N) if b not in w.pre])) if 'notidy' in m.off else None
  for k in range(K+1):
    if k and f==l: break
    if rk(f)==k==rk(l) and (r.random()<.4 or (k==K and r.random()<.93)):
      ls,wt=rows(f,l,k,None,2*w.l+1,r.random()<(.06 if 'fewtiers' not in m.off else .6)); g=min(H-1,wt.bit_length()-1) if 'noweight' not in m.off else H-1; X['Y',k]=stack(k,r.choice([g,g,r.randint(0,g)]),ls,low=lowb); break
    u=r.choice([0,1,2,3,4,5]*4+[6]); g=r.choice([H-1,H-1,0,r.randrange(H)])
    if u==0: X['Y',k]=stack(k,H,[])
    elif u==1: X['Y',k]=stack(k,g,[je() for _ in range(3)])
    elif u==2: X['Y',k]=stack(k,g,[])
    elif u==3: X['Y',k]=stack(k,g,rows(f,l,K,None,3)[0])
    elif u==4: ls,wt=rows(f,l,max(k,rk(f),rk(l)),None,3); X['Y',k]=stack(k,min(H-1,wt.bit_length()+r.randint(0,1)),ls)
    elif u==5: X['Y',k]=stack(k,g,rows(r.choice(ge(k,k)),r.choice(ge(k,k)),k,None,3)[0])
    else: X['Y',k]=stack(k,g,rows(f,l,K,None,2*w.l+1,1)[0])
    if m.short(X,k,INF): break
    if k==K:
      if ('P',K) in m.c: X['P',K]=lt(m.c['P',K])
      break
    big=r.random()<.04
    if rk(f)<=k: h=r.choice(ge(k+1)); X['P',k]=m.c['P',k].make(rows(f,h,k,h,w.l+1,big)[0],okb(),fake=r.random()<.2); f=h
    if rk(l)<=k: h=r.choice(ge(k+1)); X['S',k]=m.c['S',k].make(rows(h,l,k,h,w.l+1,big)[0],okb(),fake=r.random()<.2); l=h
  if force or r.random()<pl:
    c=force or r.choice(m.names)
    if 'tU' in m.off:
      us=[m.used(X,d,INF) for d in m.names]; cand=[d for j,d in enumerate(m.names) if not us[j] and any(us[j+1:])]
      if not cand: return X
      c=r.choice(cand)
    i=m.names.index(c); hj=.06*('tU' not in m.off)
    X[c]=stack(c[1],r.choice([0,H-1,H-1,r.randrange(H)]),[],True,(lambda:r.choice([b for b in range(w.N) if b not in w.pre])) if 'latnotidy' in m.off else None) if c[0]=='Y' else lt(m.c[c])
    for d in m.names[i+1:]: X[d]=junk(d)
  return X
def clos(T,off=(),pl=0,stop=10**9,both=0):
  c=Counter(); CT.clear(); ex=[]
  while c['merges']<T and c['F']+c['Ftop']<stop:
    l=r.choice([2,3,3,4]); m=M(r.choice([1,2,3]),l,r.choice([2,3,4,4]),off,u=r.choice([None,2**l-1,2**l-1]))
    if m.w.u<2 or 0 in m.w.pre and r.random()<.9 or not [b for b in range(m.w.u) if b not in m.w.pre]: continue
    fc=r.choice(m.names) if both else None; P=[hostile(m,r.randrange(2),r.randrange(2),pl,fc) for _ in range(9)]; c['skip']+=9; P=[X for X in P if m.good(X)]; c['skip']-=len(P)
    for X in P:
      U=X
      for _ in range(3):
        U2=m.merge(U,None); why=[1]; g=m.good(U2,why); c['unary']+=1; c['F']+=not g; c['Funary']+=not g; c['Ftop']+=bool(g and not m.topok(U2)); c['unary clean']+=m.firstlat(U2) is None
        if not g:
          if len(ex)<3: ex.append(('unary',why[1:],m.firstlat(U)))
          break
        U=U2
      if g and r.random()<.3: P[P.index(X)]=U
    for L,R in [(a,b) for a in P for b in P if a['t']==b['s']]:
      Z=m.merge(L,R); why=[1]; g=m.good(Z,why); c['merges']+=1; c['F']+=not g; c['Ftop']+=not(m.topok(L) and (not g or m.topok(Z)))
      if not g and len(ex)<3: ex.append((why[1:],m.firstlat(L),m.firstlat(R)))
      fl=m.firstlat(Z); c['in latched']+=bool(m.firstlat(L) or m.firstlat(R)); c['out clean']+=fl is None; c['out lat>=lvl1']+=bool(fl and fl[1]>0)
      if fl is None: c['clean, top level %d'%next((k for k in range(m.K+1) if m.short(Z,k,INF)),9)]+=1
      for _ in range(2):
        R2=r.choice(P)
        if g and (fl is None or r.random()<.2) and (R2['s']==Z['t'] or R2['t']==Z['s']): Z=m.merge(Z,R2) if R2['s']==Z['t'] else m.merge(R2,Z); g=m.good(Z); c['later hops']+=1; c['F']+=not g; c['Ftop']+=bool(g and not m.topok(Z))
    c['reads']+=m.w.reads
  return dict(c),{k:v for k,v in CT.items() if v},ex
def dags(T,false):
  c=Counter(); CT.clear()
  while c['merges']<T:
    n=r.choice([2,3,4,6]); G=gr.gen(n,r.randint(n,2*n+1),r); B=gr.longest(G.H); LAM=B.bit_length()+1; m=M(3,6,LAM,u=63)
    src=list(G.src); vs=[v for _,v,_ in src if v]; src+=[(x,v,y) for x,v,_ in src for _,v2,y in src if v and v==v2][:4]
    for _ in range(false): src.append((r.randrange(n),r.choice([None,None]+vs[:2]+[('v',r.randrange(n),r.randint(1,3))]),r.randrange(n)))
    pool={(x,y):(m.src(x,v,y),0) for x,v,y in src}; c['dags']+=1; c['F src']+=sum(not m.good(X) for X,_ in pool.values())
    for it in range(45):
      a=r.choice(list(pool)); nx=[b for b in pool if b[0]==a[1]]
      if not nx or c['merges']>=T: continue
      b=r.choice(nx); (L,o1),(R,o2)=pool[a],pool[b]; Z=m.merge(L,R); Z=m.merge(Z,None) if r.random()<.25 else Z; o=max(o1,o2)+(o1==o2); pool[a[0],b[1]]=(Z,o); c['merges']+=1; c['maxord']=max(c['maxord'],o)
      c['F good']+=not m.good(Z); c['F top']+=not m.topok(Z); c['g=H']+=any(m.ht(k,Z['Y',k],m.H,INF)[0]==m.H for k in range(4))
      tk={m.held(Z,d,INF) for d in m.names}-{None}; rc=gr.reach(G.H,a[0]); bad=b[1] not in rc; c['bad']+=bad; c['lvl2']+=not tk and m.ends(Z,2,INF) is not None and not m.empty(m.ends(Z,1,INF),1)
      if tk: c['token']+=1; c['F pass on true']+=PASS in tk and not false; c['preimage']+=PASS not in tk
      elif bad: c['F bad']+=not any((s[2] in rc or s[2]==a[0]) and s[3] not in rc for s in m.top(Z))
  return dict(sorted(c.items())),{k:v for k,v in CT.items() if v}
if __name__=='__main__':
  sys.setrecursionlimit(100000); p=sys.argv[1]; r.seed(ord(p))
  if p=='a': print('closure, no planted latch',*clos(6000))
  if p=='b': print('closure, latches',*clos(8000,pl=.5))
  if p=='c': print('closure, same component latched in both',*clos(4000,both=1))
  if p=='d': print('true edges',*dags(6000,0))
  if p=='e': print('false edges (1)',*dags(3000,1)); print('false edges (3)',*dags(3000,3))
  if p=='x':
    o=sys.argv[2]; x=clos(1500,tuple(o.split('.')),pl=.8 if 'tU' in o else .5 if o in('norule','usedonly','latnotidy','noverify','noPK') else 0,stop=20); print(' control',o,{k:v for k,v in x[0].items() if k in('merges','later hops','unary','Funary','F','Ftop')},x[1].get('noncompliant',0),x[2][:2],flush=True)
