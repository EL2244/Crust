# All four twins (light or full, hashed or committed) with two history formats. The oracle proof is an ideal local test.
# The adversary programs O at will and picks the order of calls. Claim tested: no event and TV accepts => the object unfolds.
# Events: B1 digest meets an older digest or name, B2 bad challenge, B3 guessed pair, B4 below.
# The simulation trapdoor lets a prover who knows a preimage of a public constant claim any root. Hitting that constant is event B4.
# B3 is taken at records, or at last steps under the flag 'laststep'.
import random,sys,itertools
sys.setrecursionlimit(100000)
P=2**31-1; KEY=777; TAU=999; NC=8; A0=3; M=[3,5,11,2]
IDS={'lf':(0,[],None),'mv':(1,[('lf','mv','mg','hs','hv')],None),'mg':(1,[('lf','mv','mg','hs','hv')]*2,None),'hs':(0,[],'A'),'hv':(0,[],'B')}
NUM={k:i+1 for i,k in enumerate(IDS)}
inv=lambda a:pow(a%P,P-2,P)
eq=lambda p:[(1-p[0])*(1-p[1])%P,p[0]*(1-p[1])%P,(1-p[0])*p[1]%P,p[0]*p[1]%P]
ip=lambda a,b:sum(x*y for x,y in zip(a,b))%P
class Rej(Exception):pass
def need(c):
    if not c: raise Rej()
class W:  # world = one plan
  def __init__(s,full,com,mut,seed,share=False,reuse=0):
    s.full,s.com,s.mut,s.share,s.reuse=full,com,mut,share,reuse;s.r=random.Random(seed);s.O={};s.T={};s.EV={};s.rec={};s.used=[];s.force={};s.busy=set();s.bycls={}
  def plan(s,c,role=None):
    if c not in s.O:
      v=s.force.pop(role,None) if role else None
      d=s.r.randrange(2000,10**9)
      if s.used and s.r.random()<s.reuse:   # hostile: reuse a digest of ANOTHER class
        e=s.r.choice(s.used)
        if e not in s.bycls.get(s.cls(c),()): d=e
      v=v or (None,None); s.O[c]=(v[0] or d, v[1] if v[1] is not None else s.r.randrange(2,P)); s.used.append(s.O[c][0]); s.bycls.setdefault(s.cls(c),set()).add(s.O[c][0])
    return s.O[c]
  def ev(s,k,y):
    if k not in s.EV:
      b=s.r.randrange(1,P); s.EV[k]=(s.r.randrange(P),b)
    return (s.EV[k][0]+y*s.EV[k][1])%P
  def root_y(s,k,k2):
    s.ev(k,0);s.ev(k2,0);a,b=s.EV[k];c,d=s.EV[k2];return (a-c)*inv(d-b)%P
  def tag(s,f): return 'h' if s.share else f
  # ---- verifier, fold, rows (H = oracle or gate reader)
  def V(s,H,key,o,v):   # o object, v=(v1,v2); returns last state, claims
    i,rk=o['id'],o['rank'];h=H(('agg',i,rk,key,o['root'],o['acc']),'h')[0]
    st=H(('st',key,rk,1,key,(h,i,rk),None if s.com else o['lam']),'s1')[0]
    rt=H(('rt',key,rk,o['pc']),'rt')[0]
    st,y=H(('st',key,rk,2,st,rt),'s2'); st,_=H(('st',key,rk,3,st,o['s']),'s3'); st,c=H(('st',key,rk,4,st,o['n']),'s4')
    for j in range(2):
      x=4*j+(c>>2*j&3);col,sib=o['op'][j];d=H(('lf',key,rk,col,x))[0]
      d=H(('nd',key,rk)+((sib,d) if x&1 else (d,sib)))[0];need(d==o['pc'][x>>1])
    st,z=H(('st',key,rk,5,st,0),'s5'); cl=s.claims(i,o['s'],y,z)
    if v is None: v=[ip(w,M) for w in cl]
    if all(ip(w,M)==a for w,a in zip(cl,v)):
      need(o['op'][0][0]==o['op'][1][0]); need(s.pcp(o['op'][0][0],i,(h,i,rk),y,o.get('v0'),o['s']))
    return st,list(zip(cl,v))
  def claims(s,i,sp,y,z): return [[w*(1+sp)%P for w in eq((y,z))],[w*NUM[i]%P for w in eq((z,y))]]
  def pcp(s,hd,i,x,y,v0,sp):
    t=s.T.get(hd); return bool(t) and s.sat(hd,i,x) and s.ev(('S',hd),y)==sp and (s.com or s.ev(t['R'],y)==v0)
  def sat(s,hd,i,x):
    k=(hd,i,x)
    if k in s.busy: return True     # closed loops of tables are allowed
    s.busy.add(k);t=s.T[hd];it=iter(t['R'][0])
    def G(c,role=None):
      a,v=next(it);need(a==c);return v
    try: need(t['id']==i);s.rows(G,t,x);ok=True
    except (Rej,StopIteration): ok=False
    s.busy.discard(k);return ok
  def VH(s,H,f,st_,p):
    g=s.tag(f);st=H((g,'s',1,'FD'+f,st_),'h1')[0]
    if s.full: st=H((g,'s',2,st,p['lam']),'h2')[0]
    tp=H((g,'n',0)+p['kids'])[0];st,y=H((g,'s',3,st,tp),'h3');st,c=H((g,'s',4,st,0),'h4')
    need(H((g,'c',c&1,p['col']))[0]==p['kids'][c&1]);need(s.hp(p['col'],f,st_,y,p.get('v0')));return st
  def hp(s,hd,f,st_,y,v0):
    t=s.T.get(hd)
    if not t or t['id']!=f or t['st']!=st_: return False
    if not s.full: return st_[1]==st_[0]*7
    return t['R'][0]==((('app',f,st_[0]),(st_[1],t['R'][0][0][1][1])),) and s.ev(t['R'],y)==v0
  def fold(s,H,t,S,cl):
    i,key=t['id'],t['key'];rk=IDS[i][0];pi,yo=t['pi'],t['yo'];d=H(('fc',yo),'fc')[0];k=H(('fp',pi),'fp')[0]^yo
    st=H(('fo',key,i,rk,1,key,tuple((a,o['id'],o['rank'],v[0]) for a,o,v in zip(S,t['ch'],t['v']))))[0]
    st,mu=H(('fo',key,i,rk,2,st,tuple(v[1] for v in t['v']),k,d),'mu')
    c=sum(pow(mu,n,P)*v for n,(w,v) in enumerate(cl))%P;w=[sum(pow(mu,n,P)*a[j] for n,(a,v) in enumerate(cl))%P for j in range(4)];m=M;p=[]
    for e in range(2):
      g=lambda X:ip([a+X*(b-a) for a,b in zip(w[::2],w[1::2])],[a+X*(b-a) for a,b in zip(m[::2],m[1::2])])
      if len(t['fm'])<=e:
        h2=(g(2)-2*g(1)+g(0))*inv(2)%P;t['fm']+=[(g(0),h2)]
        if t.get('cheat')==e: s.force['r%d'%e]=(None,(-pi[e])%P)   # coin+pad=0 hides a false sum
      h0,h2=t['fm'][e];st,r=H(('fo',key,i,rk,3+e,st,h0,h2),'r%d'%e);r=(r+pi[e])%P;p+=[r]
      c=(h0+r*(c-2*h0-h2)+r*r*h2)%P;w=[(a+r*(b-a))%P for a,b in zip(w[::2],w[1::2])];m=[(a+r*(b-a))%P for a,b in zip(m[::2],m[1::2])]
    if t.get('acc') is None:t['acc']=(p[0],p[1],m[0])
    need(t['acc'][:2]==tuple(p) and w[0]*t['acc'][2]%P==c)
  def rows(s,H,t,x):
    i=t['id'];rk,sl,hf=IDS[i];S=[];cl=[];need(len(t['ch'])==len(t['v'])==len(sl))
    for o,v,a in zip(t['ch'],t['v'],sl):
      need(o['id'] in a and o['rank']<=rk);st,c=s.V(H,t['key'],o,v);S+=[st];cl+=[(eq(o['acc']),o['acc'][2])]+c
    if hf:s.VH(H,hf,t['st'],t['hp'])
    if sl:s.fold(H,t,S,cl)
    else:t.setdefault('acc',(0,0,M[0]));need(t['acc']==(0,0,M[0]))
    d=sum(o['root'] for o in t['ch']) if sl else 2*t['w']
    br=s.full and H(('app','F',t['sb']),'F')[0]==TAU   # the simulation trapdoor's branch
    t.setdefault('root',d);need(t['root']==d or br)
    h=H(('agg',i,rk,t['key'],t['root'],t['acc']),'h')[0];need(x is None or x==(h,i,rk))
  # ---- provers
  def table(s,i,ch=(),**k):
    t=dict(id=i,key=KEY,ch=list(ch),w=1,sb=s.r.randrange(99),pi=(s.r.randrange(P),s.r.randrange(P)),yo=s.r.randrange(10**9),fm=[]);t.update(k)
    if 'v' not in t:t['v']=[[b for a,b in s.V(s.plan,t['key'],o,None)[1]] for o in ch]
    L=[]
    def G(c,role=None):
      v=s.plan(c,role);L.append((c,v));return v
    s.rows(G,t,None)
    t['R']=(tuple(L),tuple(o.get('v0') for o in ch),t.get('hp',{}).get('v0'));hd=s.r.randrange(10**9);s.T[hd]=t;return hd
  def prove(s,hd,cols=None,root=None,idx=None,rt=None):
    t=s.T[hd];i=t['id'];rk=IDS[i][0];cols=cols or [hd]*NC;rt=rt or hd;R=s.T[rt]['R'];H=s.plan
    o=dict(id=i,rank=rk,root=t['root'] if root is None else root,acc=t['acc'],n=s.r.randrange(10**6))
    lv=[H(('lf',KEY,rk,c,x))[0] for x,c in enumerate(cols)];o['pc']=tuple(H(('nd',KEY,rk,lv[2*j],lv[2*j+1]))[0] for j in range(4))
    if not s.com:o['lam']=H(('rec',i,R),'lam')[0]
    h=H(('agg',i,rk,KEY,o['root'],o['acc']),'h')[0];st=H(('st',KEY,rk,1,KEY,(h,i,rk),o.get('lam')),'s1')[0]
    st,y=H(('st',KEY,rk,2,st,H(('rt',KEY,rk,o['pc']))[0]),'s2');o['s']=s.ev(('S',hd),y)
    if not s.com:o['v0']=s.ev(t['R'],y)
    st=H(('st',KEY,rk,3,st,o['s']),'s3')[0]
    if idx is not None:s.force['s4']=(None,idx)
    st,c=H(('st',KEY,rk,4,st,o['n']),'s4');o['op']=tuple((cols[x],lv[x^1]) for x in(c&3,4+(c>>2&3)))
    st=H(('st',KEY,rk,5,st,0),'s5')[0];o['last']=st
    s.rec.setdefault((i,rk,st,o.get('lam'),o['pc']),(rt,[(x,lv[x^1]) for x,c in enumerate(cols) if c==rt][:A0]) if s.com else R);return o
  def hist(s,f,chi,false=False,R=None,one=False):
    g=s.tag(f);H=s.plan;c=('app',f,chi);v=H(c) if s.full else (chi*7,0);nf=v[0]+false;hd=s.r.randrange(10**9);st_=(chi,nf)
    s.T[hd]=dict(id=f,st=st_,R=(((c,(nf,v[1])),),(),None));R=R or s.T[hd]['R'];p=dict(col=hd,kids=tuple(H((g,'c',b,hd if b==0 or not one else 5))[0] for b in(0,1)))
    if R!=s.T[hd]['R']:s.force['h3']=(None,s.root_y(R,s.T[hd]['R']))
    if one:s.force['h4']=(None,2)
    st=H((g,'s',1,'FD'+f,st_),'h1')[0]
    if s.full:p['lam']=H(('rec',f,R))[0];st=H((g,'s',2,st,p['lam']),'h2')[0]
    st,y=H((g,'s',3,st,H((g,'n',0)+p['kids'])[0]),'h3');p['v0']=s.ev(s.T[hd]['R'],y) if s.full else None
    p['last']=H((g,'s',4,st,0),'h4')[0];s.rec[(f,0,p['last'],p.get('lam'),None)]=R;return dict(st=st_,hp=p)
  # ---- classes, names, readings, events
  def cls(s,c):
    k=c[0]
    if k in('st','fo'): return (c[0],)+c[2:(4 if k=='st' else 5)] if c[1]==KEY else None
    if k in('rt','nd','lf'): return (k,c[2]) if c[1]==KEY else None
    if k in('A','B','h'): return c[:3]
    return (k,)
  def names(s,c):
    k=c[0];N=[]
    if s.cls(c) is None:return N
    if k=='st':
      n=c[3]
      if n>1:N+=[('chain',('st',c[2],n-1),c[4])]
      if n==1:N+=[('hdr',('agg',),c[5][0])]+([] if s.com else [('lam',('rec',),c[6])])
      if n==2:
        N+=[('root',('rt',c[2]),c[5])];r=s.ix.get((('rt',c[2]),c[5]))
        if r:N+=[('piece',('nd',c[2]),d) for d in r[3]]
    if k=='nd':N+=[('half',('lf',c[2]),d) for d in c[3:]]
    if k=='fo':
      n=c[4]
      if n>1:N+=[('fchain',('fo',c[2],c[3],n-1),c[5])]
      if n==1:N+=[('last',('st',r,5),a[0]) for a in c[6] for r in(0,1)]
      if n==2:
        N+=[('fc',('fc',),c[8])];r=s.ix.get((('fc',),c[8]))
        if r:N+=[('fp',('fp',),r[1]^c[7])]
    if k in('A','B','h'):
      if c[1]=='s' and c[2]>1:N+=[('hchain',(k,'s',c[2]-1-(c[2]==3 and not s.full)),c[3])]
      if c[1:3]==('s',2):N+=[('hlam',('rec',),c[4])]
      if c[1:3]==('s',3):N+=[('htop',(k,'n',0),c[4])]
      if c[1]=='n':N+=[('hkid',(k,'c',b),c[3+b]) for b in(0,1)]
    return [(a,b) for t,a,b in N if t not in s.mut]
  def chain(s,z,pre,pos,n):
    ch=[z]
    while n>1:
      n-=1
      if z[0] in('A','B','h') and n==2 and not s.full:n=1
      e=s.ix.get((pre+(n,),ch[0][pos]))
      if not e:return None
      ch=[e]+ch
    return ch
  def rd(s,z):
    ix=s.ix;k=z[0]
    if k=='st':
      ch=s.chain(z,('st',z[2]),4,z[3])
      if not ch or ch[0][4]!=KEY or ch[0][5][2]!=z[2] or z[3]<2:return None
      x=ch[0][5];R=None
      if not s.com:
        r=ix.get((('rec',),ch[0][6]))
        if not r or r[1]!=x[1]:return None
        R=r[2]
      rt=ix.get((('rt',z[2]),ch[1][5]));U=[]
      for i in range(NC):
        nd=rt and ix.get((('nd',z[2]),rt[3][i>>1]));lf=nd and ix.get((('lf',z[2]),nd[3+(i&1)]));U+=[lf[3] if lf and lf[4]==i else 0]
      return x,R,ch,U,[h for h in sorted(set(U)) if U.count(h)>=A0 and h in s.T]
    if k=='fo':
      ch=s.chain(z,('fo',z[2],z[3]),5,z[4])
      if not ch or ch[0][5]!=KEY or z[4]<2:return None
      cl=[]
      for (a,i,r,v1),v2 in zip(ch[0][6],ch[1][6]):
        e=ix.get((('st',r,5),a));c=e and s.chain(e,('st',r),4,5)
        if not c or c[0][4]!=KEY or c[0][5][1:]!=(i,r):return None
        h=ix.get((('agg',),c[0][5][0]))
        if not h or h[3]!=KEY:return None
        cl+=[(eq(h[5]),h[5][2])]+list(zip(s.claims(i,c[2][5],s.O[c[1]][1],s.O[e][1]),(v1,v2)))
      f=ix.get((('fc',),ch[1][8]));f=f and ix.get((('fp',),f[1]^ch[1][7]))
      return (cl,f[1],ch) if f else None
    if k in('A','B','h') and z[1]=='s' and z[2]>2:
      ch=s.chain(z,(k,'s'),3,z[2])
      if not ch:return None
      f=ch[0][3][2:];R=None
      if s.full:
        r=ix.get((('rec',),ch[1][4]))
        if not r or r[1]!=f:return None
        R=r[2]
      tp=ix.get(((k,'n',0),ch[1+s.full][4]));U=[(tp and ix.get(((k,'c',b),tp[3+b])) or(0,0,0,0))[3] for b in(0,1)]
      return f,R,ch,U,[U[0]] if U[0]==U[1] and U[0] else []
  def bad(s,z):
    r=s.rd(z) if s.cls(z) else None
    if not r:return False
    c=s.O[z][1]
    if z[0]=='st':
      x,R,ch,U,L=r
      if z[3]==2:
        if s.com:return 'pairbad' not in s.mut and any(s.ev(('S',a),c)==s.ev(('S',b),c) for a,b in itertools.combinations(L,2))
        return any(s.T[a]['R']!=R and s.ev(s.T[a]['R'],c)==s.ev(R,c) for a in L)
      if z[3]==4:a,b=U[c&3],U[4+(c>>2&3)];return a==b and a and a not in L
      return False
    if z[0]=='fo':
      cl,pi,ch=r;mu=s.O[ch[1]][1];cc=sum(pow(mu,n,P)*v for n,(w,v) in enumerate(cl))%P;w=[sum(pow(mu,n,P)*a[j] for n,(a,v) in enumerate(cl))%P for j in range(4)];m=M
      old=any(ip(a,M)!=v for a,v in cl);new=cc!=ip(w,m)
      for e,q in enumerate(ch[2:]):
        r_=(s.O[q][1]+pi[e])%P;old=new;cc=(q[6]+r_*(cc-2*q[6]-q[7])+r_*r_*q[7])%P
        w=[(a+r_*(b-a))%P for a,b in zip(w[::2],w[1::2])];m=[(a+r_*(b-a))%P for a,b in zip(m[::2],m[1::2])];new=cc!=ip(w,m)
      return old and not new
    f,R,ch,U,L=r
    if z[2]==3:return s.full and any(s.T[a]['R']!=R and s.ev(s.T[a]['R'],c)==s.ev(R,c) for a in L)
    return U[c&1] and U[c&1] not in L
  def cands(s,z):
    if 'B3' in s.mut:return []
    if 'laststep' in s.mut:   # one candidate, Ext's table, at the LAST step after its value is drawn
      h=z[0] in('A','B','h') and z[1:3]==('s',4) and s.full;r=s.rd(z) if h or(z[0]=='st' and z[3]==5 and s.cls(z)) else None
      if not r:return []
      x,R,ch,U,L=r
      if not h:y=s.O[ch[1]][1];L=[a for a in L if s.pcp(a,x[1],x,y,R and s.ev(R,y),ch[2][5])]
      L=[a for a in L if a in s.T]
      u=L and next(((c,v) for c,v in s.T[L[-1]]['R'][0] if c not in s.L and c!=z),None)
      return [u[0]] if u and s.O.get(u[0])==u[1] else []
    C=[z[2]] if z[0]=='rec' else []
    if s.com and z[0]=='st' and z[3]==2 and s.cls(z):
      r=s.rd(z);C=[s.T[a]['R'] for a in r[4] if s.T[a]['id']==r[0][1]] if r else []
    out=[]
    for R in C:
      u=next(((c,v) for c,v in R[0] if c not in s.L),None)
      if u and s.O.get(u[0])==u[1]:out+=[u[0]]
    return out
  def reset(s):s.L={};s.ix={};s.arm=set();s.pend=set();s.E=[];s.marks=set();s.by={}
  def call(s,z,role=None,test=None):
    if z in s.L:return s.O[z]
    v=s.plan(z);k=(s.cls(z),v[0])
    if k[0]:
      if (k in s.ix and 'col'+z[0] not in s.mut) or k in s.arm:s.E+=['B1']
      if s.bad(z):s.E+=['B2']
      if z[:2]==('app','F') and v[0]==TAU and 'B4' not in s.mut:s.E+=['B4']
    s.pend|=set(s.cands(z))
    if z in s.pend or (test is not None and test in(v,v[0]) and 'B3' not in s.mut):s.E+=['B3']
    s.L[z]=len(s.L)
    if k[0]:s.ix.setdefault(k,z)
    s.arm|=set(s.names(z));return v
  def lazy(s,z,stk):   # call first only what must be older to avoid an event
    if z in s.L or z in stk:return
    stk.add(z)
    while True:
      pre=[c for n in s.names(z) for c in s.by.get(n,()) if c not in s.L and c not in stk]+[c for c in s.cands(z) if c not in stk]
      if not pre:break
      s.lazy(s.r.choice(pre),stk)
    s.call(z)
  # ---- TV
  def kids(s,i,R):
    if i in'AB':return []
    g=R[0];out=[]
    for n in range(len(IDS[i][1])):
      q=g[11*n:11*n+11];x=q[1][0][5];out+=[(x[1],x[2],q[10][1][0],q[1][0][6],q[2][0][3],q[3][0][5],q[3][1][1],R[1][n],q[4][0][5],x[0])]
    if IDS[i][2] and s.full:out+=[(IDS[i][2],0,g[4][1][0],g[1][0][4],None,None,g[3][1][1],R[2],None,None)]
    return out
  def visit(s,a,mk):
    i,rk,last,lam,pc,rt,y,v0,sp,h=a;m=s.mut
    key=h if'memoh'in m and h else last if'memos'in m else(0,0,last)if'memof'in m and i in'AB' else(i,rk,last)
    if 'skipfit'in m and key in mk:return
    R=s.rec.get((i,rk,last,lam,pc));need(R)
    if lam is not None:need(s.call(('rec',i,R),test=lam)[0]==lam);need('nov0'in m or s.ev(R,y)==v0)
    else:
      hd,ps=R;need(len({x for x,_ in ps})>=A0 or'nopath'in m);need(s.call(('rt',KEY,rk,pc),test=rt)[0]==rt)
      for x,sib in([]if'nopath'in m else ps):
        d=s.O[('lf',KEY,rk,hd,x)][0];need(s.call(('nd',KEY,rk)+((sib,d)if x&1 else(d,sib)),test=pc[x>>1])[0]==pc[x>>1]);need(s.call(('lf',KEY,rk,hd,x),test=d)[0]==d)
      need('nos'in m or s.ev(('S',hd),y)==sp);R=s.T[hd]['R']
    if key in mk:return
    mk.add(key)
    if'norq'not in m:
      for c,v in R[0]:need(s.call(c,test=v)==v)
    for b in s.kids(i,R):s.visit(b,mk)
  def TV(s,o):
    mk=s.marks if'keepfail'in s.mut else set(s.marks);L=[];n0=len(s.L)
    def G(c,role=None):v=s.call(c);L.append((c,v));return v
    try:
      s.V(G,KEY,o,None);need('nodec'in s.mut or ip(eq(o['acc']),M)==o['acc'][2]);s.visit(s.kids('mv',(L,(o.get('v0'),),None))[0],mk);s.marks=mk;ok=True
    except Rej:ok=False
    assert s.E or set(s.mut)-{'laststep'} or len(s.L)-n0<=12   # few new calls off the events
    return ok
  # ---- extractor on the log only, and the unfolding
  def unfold(s,i,rk,last,seen,stk=()):
    hist=i in'AB';z=s.ix.get(((s.tag(i),'s',4)if hist else('st',rk,5),last));need(z and z not in stk)
    if z in seen:return seen[z]
    r=s.rd(z);need(r);x,R,ch,U,L=r;y=s.O[ch[-2 if hist else 1]][1]
    if hist:
      need(L and s.hp(L[0],i,ch[0][4],y,R and s.ev(R,y)));need(not s.full or all(c in s.L and s.O[c]==v and (s.L[c]<=s.L[z] if 'laststep' in s.mut else s.L[c]<s.L[ch[2]]) for c,v in s.T[L[0]]['R'][0]));seen[z]=0;return 0
    L=[a for a in L if s.pcp(a,i,x,y,R and s.ev(R,y),ch[2][5])];need(L);t=s.T[L[-1]]
    need(t['key']==KEY and all(c in s.L and s.O[c]==v and (s.L[c]<=s.L[z] if 'laststep' in s.mut else s.L[c]<s.L[ch[1]]) for c,v in t['R'][0]))
    for o,v in zip(t['ch'],t['v']):
      st,cl=s.V(lambda c,r=None:s.O[c],KEY,o,v);need(all(ip(w,M)==a for w,a in cl)and ip(eq(o['acc']),M)==o['acc'][2]);need(s.unfold(o['id'],o['rank'],st,seen,stk+(z,))==o['root'])
    if IDS[i][2]:s.unfold(IDS[i][2],0,t['hp']['last'],seen)
    need(t['root']==(sum(o['root']for o in t['ch'])if t['ch']else 2*t['w']));seen[z]=t['root'];return t['root']
  def run(s,tops,mode):
    s.reset();cs=list(s.O)
    for c in cs:s.by.setdefault((s.cls(c),s.O[c][0]),[]).append(c)
    if mode>0:
      s.r.shuffle(cs);pr={k:s.r.random()for k in'st fo rec A B h'.split()}
      if mode<4:cs.sort(key=lambda c:pr.get(c[0],2))
      if mode==3:cs=[c for c in cs if s.r.random()<.9]
      for c in cs:s.lazy(c,set())
    else:
      for c in cs:s.call(c)
    acc=fail=0;seen={}
    for o in tops:
      if s.TV(o):
        acc+=1
        try:need(s.unfold(o['id'],o['rank'],o['last'],seen)==o['root'])
        except Rej:fail+=1
    return acc,fail,bool(s.E),len(seen)
