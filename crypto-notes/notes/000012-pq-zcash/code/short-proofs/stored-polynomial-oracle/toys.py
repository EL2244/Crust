# Pages at toy sizes, over prime fields: error rates against Lemmas 3 and 4, and the attacks of Proposition 1.
# An ideal commitment to the witness stands in for the base IOP.
import random, itertools, math
from hashing import *
class Par:
    def __init__(s,p,k,m,n,t,sp):
        s.p,s.k,s.m,s.n,s.t,s.s=p,k,m,n,t,sp; s.d=k*m-1
        s.dom=list(range(1,n+1))
        s.depth=(n-1).bit_length()
    def code(s): return '' if 'shape' in MUT else '%d,%d,%d'%(s.k,s.m,s.n)
    def page(s): return '' if 'shape' in MUT else s.code()+',%d,%d'%(s.t,s.s)
def ev(c,z,p):
    a=0
    for x in reversed(c): a=(a*z+x)%p
    return a
def col(P,w,j): return w[j::P.m]
def enc(P,w): return [encrow(P,w,i) for i in range(P.n)]
def encrow(P,w,i): return tuple(ev(col(P,w,j),P.dom[i],P.p) for j in range(P.m))
fb=lambda v:b''.join(u(x,32) for x in v)
def leaf(P,i,row): return h('leaf/%s/%d'%(P.code(),i),fb(row))
class PTree:
    "Merkle tree over rows with a flat-hashed cap of height c"
    def __init__(s,P,rows,c=0):
        s.rows=rows; s.c=c; s.T=Tree('node/'+P.code(),P.depth,[leaf(P,i,r) for i,r in enumerate(rows)])
        s.cap=s.T.L[P.depth-c]; s.root=h('cap/'+P.code(),*s.cap)
    def open(s,I): return s.cap,[(s.rows[i],s.T.path(i)[:s.T.depth-s.c]) for i in I]
ORACLE={}; COIN=random.Random(2)
def commit(w):
    c=COIN.randbytes(32); ORACLE[c]=list(w); return c
def expand(seed,cnt,mod,bits=256):
    out=[];i=0; per=512//bits
    while len(out)<cnt:
        x=int.from_bytes(wide('xof/%d'%i,seed),'big'); i+=1
        out+=[((x>>(bits*j))&((1<<bits)-1))%mod for j in range(per)]
    return out[:cnt]
def state(digest,c): return h('omega',digest,c)
def points(P,om): return expand(h('pin',om),P.s,2**(P.p.bit_length()-1))
def positions(P,om):
    "one group for each binary digit of t, and one position in each of its equal intervals"
    x=iter(expand(h('pos',om),P.t,P.n,32)); return [j*(P.n//g)+next(x)%(P.n//g) for g in (2**e for e in range(P.t.bit_length()) if P.t>>e&1) for j in range(g)]
def seedz(rt,c): return state(b'' if 'z_rt' in MUT else rt,b'' if 'z_w' in MUT else c)
def seedI(d,c): return state(b'' if 'I_rt' in MUT else d,b'' if 'I_w' in MUT else c)
def handle(P,rt,om,y): return h('hd/'+P.page(),rt,om,fb(y))
def store_prove(P,w,rt,c=None):
    c=c or commit(w); return dict(c=c,rt=rt,y=[ev(w,z,P.p) for z in points(P,seedz(rt,c))])
def store_verify(P,pf):
    om=seedz(pf['rt'],pf['c']); w=ORACLE[pf['c']]
    need(len(w)==P.k*P.m and len(pf['y'])==P.s,'len')
    need(all(ev(w,z,P.p)==y for z,y in zip(points(P,om),pf['y'])),'store-claims')
    return handle(P,pf['rt'],om,pf['y']),om
def load_prove(P,w,tr,om,y,c=None):
    "an exact load has om = None, and its digest is the root"
    c=c or commit(w); d=handle(P,tr.root,om,y) if om else tr.root
    return dict(c=c,rt=tr.root,om=om,y=y,op=tr.open(positions(P,seedI(d,c))))
def load_verify(P,pf):
    w=ORACLE[pf['c']]; need(len(w)==P.k*P.m and len(pf['y'])==P.s,'len')
    d=handle(P,pf['rt'],pf['om'],pf['y']) if pf['om'] else pf['rt']; I=positions(P,seedI(d,pf['c']))
    cap,ops=pf['op']; need(len(ops)==P.t,'len'); need(h('cap/'+P.code(),*cap)==pf['rt'],'cap')
    for i,(row,pa) in zip(I,ops):
        need(len(cap)<<len(pa)==1<<P.depth,'len')
        need(climb('node/'+P.code(),leaf(P,i,row),i,pa)==cap[i>>len(pa)],'path')
        need(encrow(P,w,i)==tuple(row),'row-claim')
    need(all(ev(w,z,P.p)==y for z,y in zip(points(P,pf['om'] or Z),pf['y'])),'pin-claim')
    return d
def kernel(rows,ncol,p):
    "one nonzero vector in the kernel, or None"
    R=[list(r) for r in rows]; piv=[]; r=0
    for c in range(ncol):
        q=next((i for i in range(r,len(R)) if R[i][c]%p),None)
        if q is None: continue
        R[r],R[q]=R[q],R[r]; iv=pow(R[r][c],-1,p); R[r]=[x*iv%p for x in R[r]]
        for i in range(len(R)):
            if i!=r and R[i][c]: f=R[i][c]; R[i]=[(x-f*y)%p for x,y in zip(R[i],R[r])]
        piv.append(c); r+=1
    fr=[c for c in range(ncol) if c not in piv]
    if not fr: return None
    v=[0]*ncol; v[fr[0]]=1
    for i,c in enumerate(piv): v[c]=-R[i][fr[0]]%p
    return v
def delta(P,zs,S):
    "nonzero vector vanishing at the points zs and on rows S"
    rows=[[pow(z,i,P.p) for i in range(P.k*P.m)] for z in zs]
    for i in S:
        for j in range(P.m):
            r=[0]*(P.k*P.m); r[j::P.m]=[pow(P.dom[i],e,P.p) for e in range(P.k)]; rows.append(r)
    return kernel(rows,P.k*P.m,P.p)
def interp(P,f,S):
    w=[0]*(P.k*P.m)
    for j in range(P.m):
        c=[0]*P.k
        for a in S:
            num=[1];den=1
            for b in S:
                if b!=a:
                    num=[(x-P.dom[b]*y)%P.p for x,y in zip([0]+num,num+[0])]; den=den*(P.dom[a]-P.dom[b])%P.p
            s=f[a][j]*pow(den,-1,P.p)%P.p; c=[(x+s*y)%P.p for x,y in zip(c,num)]
        w[j::P.m]=c
    return tuple(w)
def pin_fail(P,f,w1):
    "exact fraction of z in F^s at which a list element other than w1 agrees with w1"
    L={interp(P,f,S) for S in itertools.combinations(range(P.n),P.k)}-{tuple(w1)}
    e1=[ev(w1,z,P.p) for z in range(P.p)]; bad=set()
    for w in L:
        r=[z for z in range(P.p) if ev(w,z,P.p)==e1[z]]; bad|=set(itertools.product(r,repeat=P.s))
    return len(bad)/P.p**P.s,len(L)
def ok(f,*a):
    try: f(*a); return True
    except Reject: return False
def tests():
    R=random.Random(1); out={}
    # pin lemma, exhaustive in z and in the list, hill-climbing on f
    rows=[]
    for (p,k,m,n,s) in ((251,3,1,8,1),(251,3,1,8,2),(251,2,2,8,1),(251,2,2,8,2),(61,3,1,8,2),(1009,2,1,8,1)):
        P=Par(p,k,m,n,1,s); w1=[R.randrange(p) for _ in range(k*m)]
        f=[tuple(R.randrange(p) for _ in range(m)) for _ in range(n)]; best=pin_fail(P,f,w1)
        for _ in range(60):
            g2=list(f); g2[R.randrange(n)]=tuple(R.randrange(p) for _ in range(m)); x=pin_fail(P,g2,w1)
            if x[0]>=best[0]: best,f=x,g2
        bd=math.comb(n,k)*(P.d/p)**s; assert best[0]<=bd; rows.append((p,k,m,n,s,round(best[0],5),round(bd,5)))
    out['pin(p,k,m,n,s,best,bound)']=rows
    # load: Proposition 2(b), an honest tree and w + delta with delta zero at the pins and on a balanced set of rows
    p=2**61-1; rows=[]
    for (k,m,n,t,s) in ((7,2,16,3,1),(8,2,32,2,3),(11,1,16,4,2)):
        P=Par(p,k,m,n,t,s); w=[R.randrange(p) for _ in range(k*m)]; tr=PTree(P,enc(P,w)); sp=store_prove(P,w,tr.root); hd,sz=store_verify(P,sp)
        g=1<<t.bit_length()-1; a=(k-(s//m+1))//g*g; dl=delta(P,points(P,sz),[j*(n//g)+x for j in range(g) for x in range(a//g)])
        w2=[(x+y)%p for x,y in zip(w,dl)]; N=6000
        fr=sum(ok(load_verify,P,load_prove(P,w2,tr,sz,sp['y'])) for _ in range(N))/N
        assert fr<=((k-1)/n)**t+0.02; rows.append((k,m,n,t,s,round(fr,4),round((a/n)**t,4),round(((k-1)/n)**t,4)))
    out['load(k,m,n,t,s,observed,attack,bound)']=rows
    # Proposition 1, cases 1 to 5: forgeries in 30 tries against the scheme, and against a variant with one dependence removed
    P=Par(p,16,1,256,8,2); P0=Par(p,16,1,256,8,0); rv=lambda n=16:[R.randrange(p) for _ in range(n)]; add=lambda a,b:[(x+y)%p for x,y in zip(a,b)]
    def case1():
        w2=rv(); tr=PTree(P,enc(P,w2)); w1=add(w2,delta(P,points(P,seedz(tr.root,Z)),[]))
        sp=store_prove(P,w1,tr.root); hd,om=store_verify(P,sp); return ok(load_verify,P,load_prove(P,w2,tr,om,sp['y']))
    def case2():
        w1=rv(); c=commit(w1); w2=add(w1,delta(P,points(P,seedz(Z,c)),[])); tr=PTree(P,enc(P,w2))
        sp=store_prove(P,w1,tr.root,c); hd,om=store_verify(P,sp); return ok(load_verify,P,load_prove(P,w2,tr,om,sp['y']))
    def case3():
        w1=rv(); tr=PTree(P,enc(P,w1)); sp=store_prove(P,w1,tr.root); hd,om=store_verify(P,sp)
        w2=add(w1,delta(P,points(P,om),set(positions(P,seedI(hd,Z))))); return ok(load_verify,P,load_prove(P,w2,tr,om,sp['y']))
    def case4():
        w2=rv(); c=commit(w2); v=add(w2,delta(P0,[],set(positions(P0,seedI(Z,c))))); return ok(load_verify,P0,load_prove(P0,w2,PTree(P0,enc(P0,v)),None,[],c))
    def case5():
        A,B=Par(p,4,1,16,4,2),Par(p,19,1,16,4,2); w=rv(4); tr=PTree(A,enc(A,w)); sp=store_prove(A,w,tr.root); hd,om=store_verify(A,sp)
        pf=load_prove(B,add(w+[0]*15,delta(B,points(B,om),range(16))),tr,om,sp['y']); return ok(load_verify,B,pf) and load_verify(B,pf)==hd
    res={}
    for i,nm,f in ((1,'z_w',case1),(2,'z_rt',case2),(3,'I_w',case3),(4,'I_rt',case4),(5,'shape',case5)):
        a=sum(f() for _ in range(30)); MUT.add(nm); b=sum(f() for _ in range(30)); MUT.clear(); assert (a,b)==(0,30); res[i]=(a,b)
    out['cases 1 to 5, forgeries of 30 (scheme, dependence removed)']=res
    w1=[1]*16; w2=[2]*16; tr=PTree(P0,enc(P0,w2)); sp=store_prove(P0,w1,tr.root); hd,om=store_verify(P0,sp)
    out['case 6, no pins: another vector loads']=load_verify(P0,load_prove(P0,w2,tr,om,[]))==hd
    tr=PTree(P,enc(P,w2)); out['case 8, a handle that no store emitted loads']=ok(load_verify,P,load_prove(P,w2,tr,Z,[ev(w2,z,p) for z in points(P,Z)]))
    rows=enc(P,w1); rows[7]=(5,); tr=PTree(P,rows); sp=store_prove(P,w1,tr.root); hd,om=store_verify(P,sp)
    out['case 9, one false row: share of 2000 loads accepted, and 1-t/n']=(sum(ok(load_verify,P,load_prove(P,w1,tr,om,sp['y'])) for _ in range(2000))/2000,1-8/256)
    return out
if __name__=='__main__':
    for k,v in tests().items(): print(k,v)
