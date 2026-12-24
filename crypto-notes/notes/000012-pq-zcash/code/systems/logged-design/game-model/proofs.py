# ideal proofs: leaves in sheaves, approvals, nodes, seals
from ledger import *
Body=NT('Body','key ports pc blob sibs')      # leaf body; head = same with pc, blob folded into rt
Head=NT('Head','key ports prt sibs')
ABody=NT('ABody','key pc blob')
def c1(nx,h): return H('c1',h.key,nx,h.ports,h.prt)
def head(b): return Head(b.key,b.ports,H('prt',b.pc,b.blob),b.sibs)
def climb(nx,h,pl):
    s=list(h.sibs); s[pl]=c1(nx,h); return H('d',*s)
def rec(x,u,d): return (x.ty,x.nx,x.nr if on('q.nr') else 0,u if on('q.u') else 0,d)
def commit(x,u,items):
    """items {g:(key,ports,pc,blob)} -> stub d, bodies; grinds; proves nothing"""
    cs=[0]*SH
    for g,(k,po,pc,bl) in items.items(): cs[g%SH]=c1(x.nx,Head(k,po,H('prt',pc,bl),()))
    d=H('d',*cs); w.ground.add(rec(x,u,d))
    return d,{g:Body(k,po,pc,bl,tuple(0 if i==g%SH else c for i,c in enumerate(cs))) for g,(k,po,pc,bl) in items.items()}
def prove(x,u,wits,keys,free=None):
    it={}
    for g,W_ in wits.items():
        r=relation(x,g,W_,(free or {}).get(g))
        if r is None: return None
        it[g]=(H('key',keys[g]),r[0],r[1],X(H('tape',keys[g]),(x.nx,x.nr,g,W_)))
    d,b=commit(x,u,it)
    for g in wits: w.proved[rec(x,u,d),g]=wits[g]
    return d,b
def Open(rc,g,h): return climb(rc[1],h,g%SH) is rc[4]
def Check(rc,g,b): return isinstance(b,Body) and Open(rc,g,head(b)) and (rc,g) in w.proved
def arec(br,m,g,d): return (H('tya',br if on('a.ty') else 0),m if on('a.m') else 0,g if on('a.g') else 0,d)
def adig(rc,b): return H('da',b.key,rc[1],rc[2],H('prt',b.pc,b.blob))
def aprove(br,m,g,z,k,tk):
    b=ABody(H('key',tk),Lk(k,Fk(z)),X(H('tape',tk),(m,g,z,k))); return areg(br,m,g,b)
def areg(br,m,g,b):
    d=adig(arec(br,m,g,0),b); w.proveda.add(arec(br,m,g,d)); return d,b
def CheckA(rc,b): return isinstance(b,ABody) and adig(rc,b) is rc[3] and rc in w.proveda
# content = (x, g, leaf record, approval record or None)
Ct=NT('Ct','x g rc ra')
def content(x,stubs,g):
    d=dict(stubs); return Ct(x,g,rec(x,g//SH,d['s',g//SH]),arec(x.f.br,x.m,g,d['a',g]) if g<x.f.R and on('V6.appr') else None)
def cname(c):
    n=H('cn',H('lk',*c.rc),c.g)
    return H('pn2',n,H('lka',*c.ra),c.g) if c.ra else n
def clist(c): return ('L',c.x.K,c.ra is not None)
def cpub(c): return (c.rc,c.g,c.ra)
def okcontent(c,b,ab,tie=True):
    if on('T.check') and not Check(c.rc,c.g,b): return False
    if c.ra and not (CheckA(c.ra,ab) and (not on('phi') or ab.pc is b.pc)): return False
    return not tie or Tie(c.x,c.g,b.ports)
# node tree: Node(ty=(br,K,shape), slots, D=(root,depth,place), nonce); slot = (list, pi, name, nv, child)
Node=NT('Node','ty slots D nonce last')
Sl=NT('Sl','lst pi name nv ch')     # ch: None dead or void, ('c',key,g), or Node
VOID=Sl(None,0,0,0,None); SMAX=44; DMAX=3; RD=2
def q1(n): return H('q1',n.ty,tuple((s.lst,s.pi,s.name) for s in n.slots),n.D,n.nonce)
def nname(n): return H('nn',H('nl',q1(n),n.last),n.ty,tuple(s.nv for s in n.slots))
def S_(n): return sum(s.pi for s in n.slots)
def npi(n): return S_(n)+-(-S_(n)//32)
def admits(ty,l,Ks):
    if ty[1] not in Ks: return False
    if l[0]=='L':
        i=Ks.index(ty[1]); return l[1] in Ks[max(i-1,0):i+1]
    return l[1] in Ks and l[1]<=ty[1]
def mknodes(specs,nonce=0,depth=None,keeper=None):
    """one batch; spec=(ty,[(lst,pi,name,pub,ok,ch,bodies)] ); ok None = junk slot, left dead. returns nodes; a node is proved iff every non-junk child passed"""
    ms=[H('msg',ty[2],tuple(c[6] if c else 0 for c in ch)) for ty,ch in specs]
    dp=depth if depth is not None else (len(specs)-1).bit_length()
    root=keeper(ms,1) if keeper else H('root',dp,*ms); out=[]
    hd=[tuple((c[0],c[1],c[2]) if c else (None,0,0) for c in ch) for ty,ch in specs]
    qs=[H('q1',ty,hd[i],(root,dp,i),nonce) for i,(ty,ch) in enumerate(specs)]
    m2=[H('msg2',ms[i],qs[i]) for i in range(len(specs))]
    last=keeper(m2,2) if keeper else H('root2',dp,*m2)
    for i,(ty,ch) in enumerate(specs):
        sl=tuple(VOID if c is None else Sl(c[0],c[1],c[2],H('nv',qs[i],last,c[3]) if c[4] is not None else new('nv'),c[5] if c[4] is not None else None) for c in ch)
        n=Node(ty,sl,(root,dp,i),nonce,last)
        if all(c is None or c[4] is None or c[4] for c in ch): w.provedn.add(nname(n))
        out.append((n,H('nbody',m2[i],root,last)))
    return out
def CheckN(n,b): return nname(n) in w.provedn and isT(b,'nbody') and b.a[1] is n.D[0] and b.a[2] is n.last and b.a[0].a[1] is q1(n)
Seal=NT('Seal','items tag ln')       # item ('full',key,g) ('head',key,g) ('top',i)
def ipub(kind,o):
    if kind=='full': return ('f',cpub(o),o.x.core)
    if kind=='head': return ('h',o.rc[4],o.rc[1],o.g if on('T.hg') else o.g%SH,o.x.core)
    return ('t',o.ty,nname(o))
def fits(r,items,res):
    k=sum(2 if i[0]=='full' and o.ra else 1 for i,o in zip(items,res))
    return 0<k<=r.cap.recs
def slong(items): return 6+2*len(items)
def seal(r,items,res,mat):
    """res: V's records; mat: bodies or heads. None unless the list fits and passes"""
    if not fits(r,items,res): return None
    for it,o,m in zip(items,res,mat):
        if not itemok(it[0],o,m): return None
    pub=H('sp',w.pid,r.name,tuple(ipub(i[0],o) for i,o in zip(items,res))); tag=H('seal',pub,tuple(mat))
    w.sealed.add((pub,tag)); return Seal(tuple(items),tag,slong(items)-tag.rnd%OPT.get('sl',3))
def itemok(kind,o,m):
    if m is None: return False
    if kind=='full': return okcontent(o,m[0],m[1],on('T.tie'))
    if kind=='head': return isinstance(m,Head) and (not on('T.open') or Open(o.rc,o.g,m)) and (not on('T.htie') or Tie(o.x,o.g,m.ports))
    return not on('T.top') or CheckN(o,m)
def vseal(r,s,res):
    return fits(r,s.items,res) and (H('sp',w.pid,r.name,tuple(ipub(i[0],o) for i,o in zip(s.items,res))),s.tag) in w.sealed and s.ln==slong(s.items)-s.tag.rnd%OPT.get('sl',3)
