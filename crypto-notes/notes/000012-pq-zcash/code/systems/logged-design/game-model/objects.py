# objects and operations
from device import *
Obj=NT('Obj','forms tops mat')   # forms ((key,Form,stubs),..); tops: ('c',key,g) or Node; mat: {('full',key,g):(b,ab), ('head',key,g):Head, nname: body}
def release(key,f,st,bd,ap):
    stubs=tuple(st)+tuple((('a',g),ap[g][0]) for g in range(f.R))
    return Obj(((key,f,stubs),),tuple(('c',key,g) for g in range(C_(f.n))),{('full',key,g):(bd[g],ap[g][1] if g<f.R else None) for g in range(C_(f.n))})
def joint(s,forms):
    t=s.t; r=rule(s,t); fl=dict(s.files); ut=dict(s.utxo); c={}
    if len({k for k,_,_ in forms})!=len(forms): raise Bad('key')
    for k,f,st in forms:
        x=vform(s,t,r,f,st,fl,ut)
        for g in range(C_(f.n)): c[k,g]=content(x,st,g)
    return c
def jointok(s,forms):
    try: joint(s,forms); return True
    except Bad: return False
def below(n,acc=None,nodes=None):
    acc=[] if acc is None else acc
    if isinstance(n,Node):
        if nodes is not None: nodes.append(n)
        for x in n.slots:
            if x.ch is not None: below(x.ch,acc,nodes)
    else: acc.append(n[1:])
    return acc
def nodesof(o):
    v=[]
    for t in o.tops: below(t,None,v)
    return v
def items(o):
    nt=[t for t in o.tops if isinstance(t,Node)]
    it=[('full',)+t[1:] for t in o.tops if not isinstance(t,Node)]+[('head',)+k for t in nt for k in below(t)]+[('top',i) for i in range(len(nt))]
    return nt,it
def resolve(o,c,nt,it):
    return [nt[i[1]] if i[0]=='top' else c[i[1:]] for i in it],[o.mat.get(nname(nt[i[1]])) if i[0]=='top' else o.mat.get(i) for i in it]
def roots(nt):
    v=[]
    for t in nt: below(t,None,v)
    return tuple(rootsof({i:n for i,n in enumerate(v)}))
def passes(s,o):
    try:
        c=joint(s,o.forms); nt,it=items(o); r=rule(s,s.t)
        covers(r,c,nt,roots(nt),[Seal(tuple(it),0,0)],skips=(0,))
        return all(itemok(i[0],a,m) for i,a,m in zip(it,*resolve(o,c,nt,it)))
    except Bad as e: w.why=str(e); return False
def join(a,b): return Obj(a.forms+b.forms,a.tops+b.tops,{**a.mat,**b.mat})
def child(o,c,t):
    if isinstance(t,Node): m=o.mat.get(nname(t)); return (('N',t.ty[1]),npi(t),nname(t),nname(t),m is not None and CheckN(t,m),t,m)
    k=c[t[1:]]; m=o.mat.get(('full',)+t[1:]); return (clist(k),8,cname(k),cpub(k),okcontent(k,m[0],m[1],False) or not on('N.check'),t,m)
def merge(s,objs,specs,**kw):
    """one batch: specs[i]=(ty,[top index, None or junk]) over objs[i]"""
    sp=[]
    for o,(ty,ix) in zip(objs,specs):
        c=joint(s,o.forms); sp.append((ty,[child(o,c,o.tops[i]) if isinstance(i,int) else i for i in ix]))
    out=[]
    for o,(ty,ix),(n,b) in zip(objs,specs,mknodes(sp,**kw)):
        m=dict(o.mat); m[nname(n)]=b
        for i in ix:
            if isinstance(i,int):
                t=o.tops[i]
                if isinstance(t,Node): m.pop(nname(t),None)
                else: m[('head',)+t[1:]]=head(m.pop(('full',)+t[1:])[0])
        out.append(Obj(o.forms,tuple(t for i,t in enumerate(o.tops) if i not in ix)+(n,),m))
    return out
def cutn(n,ks):
    if not isinstance(n,Node): return None if n[1] in ks else n
    sl=tuple(x if x.ch is None else x._replace(ch=cutn(x.ch,ks)) for x in n.slots)
    return n._replace(slots=sl) if any(x.ch is not None for x in sl) else None
def cut(o,ks): return Obj(tuple(f for f in o.forms if f[0] not in ks),tuple(t for t in (cutn(t,ks) for t in o.tops) if t),{k:v for k,v in o.mat.items() if not (isinstance(k,tuple) and k[1] in ks)})
def un(a,b):
    if a is None or b is None: return a or b
    if not isinstance(a,Node): return a
    return a._replace(slots=tuple(x._replace(ch=un(x.ch,y.ch)) for x,y in zip(a.slots,b.slots)))
def rekey(n,mp):
    if not isinstance(n,Node): return ('c',mp.get(n[1],n[1]),n[2])
    return n._replace(slots=tuple(x if x.ch is None else x._replace(ch=rekey(x.ch,mp)) for x in n.slots))
def unite(a,b,i=0,j=0):
    """tops a[i], b[j] have one record; equal forms once; an equal bare content once"""
    mp={k:k2 for k,f,_ in b.forms for k2,f2,_ in a.forms if f==f2}
    bt=[rekey(t,mp) for t in b.tops]; bm={((k[0],mp.get(k[1],k[1]),k[2]) if isinstance(k,tuple) else k):v for k,v in b.mat.items()}
    tops=tuple(un(t,bt[j]) if x==i else t for x,t in enumerate(a.tops))+tuple(t for x,t in enumerate(bt) if x!=j)
    return Obj(a.forms+tuple(f for f in b.forms if f[0] not in mp),tops,{**bm,**a.mat})
def depth(n): return 1+max([depth(x.ch) for x in n.slots if isinstance(x.ch,Node)] or [0])
def split(r,it,res,rnd=None):
    ls=[];cur=[];k=0
    for i,(x,o) in enumerate(zip(it,res)):
        d=2 if x[0]=='full' and o.ra else 1
        if cur and (k+d>r.cap.recs or (rnd and rnd.random()<.15)): ls.append(cur);cur=[];k=0
        cur.append(i);k+=d
    return ls+[cur] if cur else ls
def close(s,o,mints=(),take=None,rnd=None,longest=False,force=False):
    r=rule(s,s.t)
    try: c=joint(s,o.forms)
    except Bad as e: w.why=str(e); return None
    nt,it=items(o); res,mat=resolve(o,c,nt,it); se=[]
    for L in split(r,it,res,rnd):
        I=[it[i] for i in L]
        x=Seal(tuple(I),0,slong(I)) if longest else seal(r,I,[res[i] for i in L],[mat[i] for i in L])
        if x is None:
            if not force: w.why='seal'; return None
            x=Seal(tuple(I),new('junk'),slong(I))
        se.append(x)
    return Block(o.forms,tuple(mints),take,tuple(nt),roots(nt),tuple(se))
NOOBJ=Obj((),(),{})
