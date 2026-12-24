# Block-tree model with signed block tags and a stateless Build. Hashes and signatures are ideal.
# Par: grid g, anchor depth, life G, period P, era W of the input order.
import random, hashlib
def F(*a): return hashlib.blake2b(repr(a).encode(),digest_size=8).digest()
class Par:
    def __init__(s,g,depth,G,P,W): s.g,s.depth,s.G,s.P,s.W=g,depth,G,P,W
class Blk:
    __slots__=('id','par','h','notes','spent','ex','anc','npos')
class Tx:
    __slots__=('id','payee','ins','chg','h0','tag','untied','pay')
class World:
    def __init__(s,p,rng,mut):
        s.p,s.r,s.mut=p,rng,mut; s.n=0; s.key=rng.random(); s.arr={}; s.txs=[]
        b=Blk(); b.id=0;b.par=None;b.h=0;b.notes={};b.spent={};b.ex={};b.anc=[b];b.npos=0; s.blocks=[b]; s.best=b
    def fresh(s): s.n+=1; return s.n
    def anchors(s,B,tx,t):
        # anchors h at which tx is valid in a block at height t whose chain holds B as prefix (blocks above B.h are new)
        p=s.p; out=[]
        for h in (tx.h0,tx.h0+p.g):
            if not (t-p.G<=h<=t-p.depth): continue
            if 'nohash' not in s.mut and not (tx.h0<=B.h and B.anc[tx.h0] is tx.tag): continue
            ok=True
            for i in tx.ins:
                if i in B.notes:
                    if B.notes[i][1]>h: ok=False
                elif not (i in s.arr and h>B.h and t>B.h+1): ok=False   # third-party note re-mined at B.h+1
            if ok: out.append(h)
        return out
    def mine(s,par,txs=(),arr=()):
        b=Blk(); b.id=s.fresh(); b.par=par; b.h=par.h+1; b.anc=par.anc+[b]
        b.notes,b.spent,b.ex,b.npos=par.notes,par.spent,par.ex,par.npos
        if txs or arr:
            b.notes,b.spent,b.ex=dict(b.notes),dict(b.spent),dict(b.ex)
            for tx in txs:
                if tx.id in b.ex or any(i in b.spent for i in tx.ins): continue
                if any(i not in par.notes for i in tx.ins): continue
                hs=s.anchors(par,tx,b.h)
                if not hs: continue
                h=s.r.choice(hs)
                for i in tx.ins: b.spent[i]=(b.h,tx)
                b.ex[tx.id]=(b.h,tx)
                b.notes[('c',tx.id,h)]=(tx.chg,b.h,b.npos); b.npos+=1   # nf of output 0 depends on phi(h)
            for a in arr:
                if a not in b.notes: b.notes[a]=(s.arr[a],b.h,b.npos); b.npos+=1
        s.blocks.append(b)
        if b.h>s.best.h: s.best=b
        return b
    def newarr(s,v): a=('a',s.fresh()); s.arr[a]=v; return a
    def canrun(s,B,tx):
        if any(i in B.spent for i in tx.ins): return False
        for t in range(max(B.h+1,tx.h0+s.p.depth),tx.h0+s.p.g+s.p.G+1):
            if s.anchors(B,tx,t): return True
        return False
    def both(s,a,b):
        # exact: is there a chain (any existing block + new blocks) executing both?
        if set(a.ins)&set(b.ins): return False
        for B in s.blocks:
            if (a.id in B.ex or s.canrun(B,a)) and (b.id in B.ex or s.canrun(B,b)): return True
        return False
    def margin(s,V,x):
        hh=max(0,x*s.p.W); return 2+F('b',V.anc[hh].id if 'nohash' not in s.mut else hh)[0]%3
def order(U,need,cut):
    pos=lambda i:U[i][2]
    c1=sorted([i for i,(v,b,q) in U.items() if b<=cut and v>=need],key=pos)
    c2=sorted([i for i,(v,b,q) in U.items() if b<=cut and need/2<=v<need],key=lambda i:(-U[i][0],U[i][2]))
    c3=sorted([i for i,(v,b,q) in U.items() if b>cut and v>=need/2],key=pos)
    return c1+c2+c3
def cover(U,ins,free,tg):
    ins=list(ins); sm=sum(U[i][0] for i in ins)
    for i in sorted([i for i in free if i not in ins],key=lambda i:(-U[i][0],U[i][2])):
        if sm>=tg: break
        ins.append(i); sm+=U[i][0]
    return ins if sm>=tg else None
CAP=1
def mk(w,V,h0,payee,pay,ins,chg=1,id=None):
    t=Tx(); t.id=id or w.fresh(); t.payee=payee; t.ins=ins; t.chg=chg; t.h0=h0; t.tag=V.anc[h0]; t.untied=False; t.pay=pay; w.txs.append(t); return t
def build(w,V,payee,pay,seen,avoid=None):
    # a payment on view V that names the block at the newest anchor; inputs of live payments in seen are skipped
    p=w.p; h0=p.g*((V.h-(p.depth-1))//p.g)
    if h0<0: return None
    A=V.anc[h0]; U={i:n for i,n in A.notes.items() if i not in A.spent}
    busy={}
    for i in U:
        if i in V.spent: busy.setdefault(i,[]).append(V.spent[i][1])
    for tx in seen:
        if tx.id not in V.ex and w.canrun(V,tx):
            for i in tx.ins:
                if i in U: busy.setdefault(i,[]).append(tx)
    free=[i for i in U if i not in busy]; tg=pay+CAP
    if avoid is not None:
        ins=cover(U,[],[i for i in free if i not in avoid],tg)
    else:
        e=h0//p.W; piv=[]
        for x in (e-1,e):
            for i in order(U,pay+w.margin(V,x),x*p.W):
                if i not in busy:
                    if i not in piv: piv.append(i)
                    break
                if any(tx.payee==payee for tx in busy[i]): return None
        ins=cover(U,piv,free,tg)
    if not ins: return None
    return mk(w,V,h0,payee,pay,ins,sum(U[i][0] for i in ins)-tg)
def val(r): return r.choice([1,2,3,5,6,7,9,11,12,13,14,15,20,30,60])
def steps(w,k,pf,pa,po,pm):
    r=w.r; tip=w.best
    for _ in range(k):
        if r.random()<pf:
            tip=r.choice(w.blocks) if r.random()<.3 else tip.anc[max(0,tip.h-r.randint(1,2*w.p.depth+w.p.g))]
        elif r.random()<pf: tip=w.best
        arr=[w.newarr(val(r)) for _ in range(r.choice([1,1,2,4]))] if r.random()<pa else []
        if r.random()<pa: arr+= [a for a in w.arr if a not in tip.notes and r.random()<.7]; r.shuffle(arr)
        tip=w.mine(tip,[t for t in w.txs if r.random()<pm],arr)
        if r.random()<po: build(w,view(w,tip),('o',w.fresh()),r.choice([2,5,10,18]),sub(w))
    return tip
def view(w,tip):
    x=w.r.random()
    return tip if x<.6 else w.best if x<.75 else tip.anc[max(0,tip.h-w.r.randint(0,3*w.p.G))] if x<.9 else w.r.choice(w.blocks)
def sub(w):
    q=w.r.choice([0,0,.5,1]); return [t for t in w.txs if w.r.random()<q]
def world(p,seed,mut):
    r=random.Random(seed); w=World(p,r,mut); s=6/p.G
    tip=w.mine(w.best,(),[w.newarr(val(r)) for _ in range(r.randint(1,6))])
    a=(r.choice([0,.05,.15])*s,r.choice([.1,.3,.6])*s,r.choice([0,.1,.4])*s,r.choice([0,.05,.3])*s)
    tip=steps(w,r.randint(p.depth+p.g,3*p.W+p.g),*a); return w,tip,a
def drift(w,k,pm):
    r=w.r; tip=w.best
    for _ in range(k):
        if r.random()<.12: tip=tip.anc[max(0,tip.h-r.randint(1,6))]
        if r.random()<.4: build(w,tip,('o',w.fresh()),r.choice([2,5,10,18]),[])
        tip=w.mine(tip,[t for t in w.txs if r.random()<(pm if t.payee=='c' else .5)],[w.newarr(val(r))] if r.random()<.2 else [])
    return tip
SMALL=Par(2,2,6,8,6); LIFE48=Par(8,11,48,128,64)
