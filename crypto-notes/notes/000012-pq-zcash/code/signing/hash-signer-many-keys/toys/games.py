# games.py: the reductions of Theorem 1, Lemma 2 and Theorem 4 at toy widths, against a brute-force forger. Truncated SHA-256 stands for a random function.
# The count 'lost' is of runs in which the forger itself found no valid signature, so that there was nothing to reduce.
import hashlib,random,itertools,sys
from collections import Counter
W=4;L=2;HT=1;K=2;A=2
class Fn:
    def __init__(s,key): s.k=key;s.log=None
    def __call__(s,*x):
        if s.log is not None: s.log.append(x)
        return int.from_bytes(hashlib.sha256(repr((s.k,x)).encode()).digest()[:8],'little')
def digits(y,n1):
    a=[y>>2*i&3 for i in range(n1//2)];c=sum(3-x for x in a);return a+[c&3,c>>2&3]   # a = steps of the verifier; checksum
class Sch:
    def __init__(s,H,n,sw,n1,se): s.H,s.n,s.s,s.n1,s.se=H,n,sw,n1,se;s.v=n1//2+2
    def F(s,P,T,x): return s.H(P,T,x)%2**s.s
    def Th(s,P,T,M):
        t=T[0]
        if t==1 and T[4]>0: return s.F(P,T,M)
        return s.H(P,T,M)%2**(s.n1 if t==4 else s.n)
    def table(s,sec,ev,plant=None):  # ev(T,M) cut value; plant(l,al,i,a,M,V) -> (position, value) at which a chain starts in a hybrid
        M={};V={};dg={}
        def put(T,m): M[T]=m;V[T]=ev(T,m);return V[T]
        low={}
        for I in range(2**(L*HT)):
            r=[]
            for i in range(K):
                lv=[put((5,I,i,J),sec((5,I,i,J))) for J in range(2**A)]
                for j in range(1,A+1): lv=[put((6,I,i,j,q),(lv[2*q],lv[2*q+1])) for q in range(len(lv)//2)]
                r.append(lv[0])
            low[I]=put((7,I),tuple(r))
        for l in range(L-1,-1,-1):
            lv=[]
            for al in range(2**((l+1)*HT)):
                y=put((4,l,al),low[al]) if s.se else low[al]; a=dg[l,al]=digits(y,s.n1);e=[];M['m',l,al]=low[al]
                for i in range(s.v):
                    p0,x=plant(l,al,i,a[i],M,V) if plant else (W-1,sec((1,l,al,i)))
                    M['x',l,al,i,p0]=x
                    for p in range(p0-1,-1,-1): x=put((1,l,al,i,p),x);M['x',l,al,i,p]=x
                    e.append(x)
                lv.append(put((2,l,al),tuple(e)))
            low={q:put((3,l,q),(lv[2*q],lv[2*q+1])) for q in range(len(lv)//2)}
        return M,V,dg,low[0]
    def D(s,P,rt,R,m): d=s.H(P,8,rt,R,m);return d%2**(L*HT),[d>>L*HT+A*i&2**A-1 for i in range(K)]
    def sign(s,P,tb,R,m):
        M,V,dg,rt=tb;I,J=s.D(P,rt,R,m);f=[(M[5,I,i,j],[V[5,I,i,j^1]]+[V[6,I,i,h,j>>h^1] for h in range(1,A)]) for i,j in enumerate(J)]
        return R,f,[([M['x',l,I>>(L-1-l)*HT,i,dg[l,I>>(L-1-l)*HT][i]] for i in range(s.v)],V[2,l,I>>(L-1-l)*HT^1]) for l in range(L-1,-1,-1)]
    def vf(s,P,rt,m,g):
        ev={};R,f,ly=g;I,J=s.D(P,rt,R,m);h={'R':R,'F':0}
        if len(f)!=K or len(ly)!=L or any(len(p)!=A for _,p in f) or any(len(c)!=s.v for c,_ in ly): return False,ev,h
        def E(T,x): ev[T]=(x,s.Th(P,T,x));return ev[T][1]
        r=[]
        for i,j in enumerate(J):
            x=E((5,I,i,j),f[i][0]);h['F']^=f[i][0]
            for q in range(A): x=E((6,I,i,q+1,j>>q+1),(f[i][1][q],x) if j>>q&1 else (x,f[i][1][q]))
            r.append(x)
        x=E((7,I),tuple(r))
        for l,(c,sb) in zip(range(L-1,-1,-1),ly):
            al=I>>(L-1-l)*HT;h['m',l]=x;a=digits(E((4,l,al),x) if s.se else x,s.n1);h['a',l]=a;e=[];h['s',l]=0
            for i in range(s.v):
                z=c[i];h['s',l]^=z
                if z>=2**(s.s if a[i] else s.n): return False,ev,h
                for p in range(a[i]-1,-1,-1): z=E((1,l,al,i,p),z)
                e.append(z)
            x=E((2,l,al),tuple(e));x=E((3,l,al>>1),(sb,x) if al&1 else (x,sb))
        return x==rt,ev,h
    def descent(s,P,tb,op,m,g):
        M,V,dg,rt=tb;ok,ev,h=s.vf(P,rt,m,g);assert ok;I,J=s.D(P,rt,g[0],m)
        def bad(T): assert ev[T][1]==V[T];return ev[T][0]!=M[T]
        for l in range(L):
            al=I>>(L-1-l)*HT
            for T in((3,l,al>>1),(2,l,al)):
                if bad(T): return 'inner',T,ev[T][0]
            if h['m',l]==M['m',l,al]: continue
            if h['a',l]==dg[l,al]: return 'inner',(4,l,al),h['m',l]
            i=min(i for i in range(s.v) if h['a',l][i]>dg[l,al][i])
            for p in range(dg[l,al][i]):
                if bad((1,l,al,i,p)): return 'inner',(1,l,al,i,p),ev[1,l,al,i,p][0]
            T=(1,l,al,i,dg[l,al][i]);assert ev[T][1]==V[T];return 'edge',T,ev[T][0]
        if bad((7,I)): return 'inner',(7,I),ev[7,I][0]
        for i,j in enumerate(J):
            for q in range(A,0,-1):
                if bad((6,I,i,q,j>>q)): return 'inner',(6,I,i,q,j>>q),ev[6,I,i,q,j>>q][0]
        for i,j in enumerate(J):
            if (I,i,j) not in op: return 'edge',(5,I,i,j),ev[5,I,i,j][0]
        return 'cover',None,None
def forger(s,P,pub,sg,rg,kind):
    # brute force from public values: depart at FORS leaves (f), or at layer l by inverting chains (c0,c1), or anywhere by random tries (r)
    M,V,dg,rt=pub;m=1000+rg.randrange(99);R=rg.randrange(2**20);I,J=s.D(P,rt,R,m)
    def inv(T,y):
        c=[x for x in range(2**s.s) if s.Th(P,T,x)==y];return rg.choice(c) if c else None
    hon=lambda l:([M['x',l,I>>(L-1-l)*HT,i,dg[l,I>>(L-1-l)*HT][i]] for i in range(s.v)],V[2,l,I>>(L-1-l)*HT^1])
    path=lambda i,j:[V[5,I,i,j^1]]+[V[6,I,i,h,j>>h^1] for h in range(1,A)]
    if kind=='f':
        f=[(sg.get((I,i,j)) if (I,i,j) in sg else inv((5,I,i,j),V[5,I,i,j]),path(i,j)) for i,j in enumerate(J)];return m,(R,f,[hon(l) for l in range(L-1,-1,-1)])
    for _ in range(400):
        f=[(rg.randrange(2**s.s),path(i,j)) for i,j in enumerate(J)];ly=[hon(l) for l in range(L-1,-1,-1)]
        if kind=='r':
            if s.vf(P,rt,m,(R,f,ly))[0]: return m,(R,f,ly)
            continue
        l=int(kind[1]);al=I>>(L-1-l)*HT
        if l==0: ly[0]=([rg.randrange(2**s.n) for _ in range(s.v)],rg.randrange(2**s.n))
        g=(R,f,ly[:L-1-l]+[([0]*s.v,0)]*(l+1));a=s.vf(P,rt,m,g)[2]['a',l];c=[]
        for i in range(s.v):
            b=dg[l,al][i];x=M['x',l,al,i,min(a[i],b)]
            for p in range(b,a[i]):
                x=inv((1,l,al,i,p),x)
                if x is None: break
            c.append(x)
        if None not in c: ly[L-1-l]=(c,ly[L-1-l][1]);return m,(R,f,ly)
    return None
def pubview(tb):
    M,V,dg,rt=tb;return {k:x for k,x in M.items() if k[0]=='x' and k[4]<=dg[k[1],k[2]][k[3]]},{T:y for T,y in V.items() if T[0]!=1 or T[4]<=dg[T[1],T[2]][T[3]]},dg,rt
def many(n,sw,runs):
    C=Counter()
    for r in range(runs):
        rg=random.Random(r);H=Fn(r);s=Sch(H,n,sw,n,0);P=[rg.getrandbits(40) for _ in range(3)];seen=set();tb=[]
        for u in range(3):   # stage 1 of the joint game: oracle on distinct tweaks, P unseen, real secrets from K1
            def orc(T,M,u=u): assert (u,T) not in seen;seen.add((u,T));return s.Th(P[u],T,M)
            k1=rg.getrandbits(40);tb.append(s.table(lambda T,k1=k1:H('L',k1,T)%2**sw,orc))
        u=rg.randrange(3);sg={}
        for m in range(3):
            g=s.sign(P[u],tb[u],rg.getrandbits(20),m);assert s.vf(P[u],tb[u][3],m,g)[0];I,J=s.D(P[u],tb[u][3],g[0],m);sg.update({(I,i,j):g[1][i][0] for i,j in enumerate(J)})
        o=forger(s,P[u],pubview(tb[u]),sg,rg,rg.choice(['f','c0','c1','r']))
        if not o or not s.vf(P[u],tb[u][3],*o)[0]: C['lost']+=1;continue
        k,T,z=s.descent(P[u],tb[u],sg,*o);M,V=tb[u][:2]
        if k=='cover': C[k]+=1;continue
        if z!=M[T]: assert s.Th(P[u],T,z)==V[T];C['hit won']+=1
        if k=='edge':
            full=s.F(P[u],T,z)==s.F(P[u],T,M[T]);w='chain' if T[0]==1 else 'leaf'
            if z==M[T]:
                assert full;C[w+'=']+=1
                if any(x!=z and s.F(P[u],T,x)==s.F(P[u],T,z) for x in range(2**sw)): C[w+'= SP']+=1
            elif full: C[w+' uncut !=']+=1
    print('many',n,sw,dict(C))
def pre(n,sw,n1,se,runs):
    # last hybrid built from the PRE oracle on the uncut step; with se only chain i* is planted and z comes from the hints
    C=Counter()
    for r in range(runs):
        rg=random.Random(10**6+r);H=Fn(-r);s=Sch(H,n,sw,n1,se);P=rg.getrandbits(40);ch={};col=set();star={}
        def ev(T,M): col.add(T);return s.Th(P,T,M)
        def plant(l,al,i,a,M,V):
            if se and star.setdefault((l,al),rg.randrange(s.v))!=i or a==W-1: return W-1,rg.getrandbits(sw)
            T=(1,l,al,i,a);x=rg.getrandbits(sw);ch[T]=s.F(P,T,x);M[T]=None;V[T]=ch[T] if a else ch[T]%2**n;return a,V[T]
        tb=s.table(lambda T:rg.getrandbits(sw),ev,plant);assert not col&set(ch)
        o=forger(s,P,pubview(tb),{},rg,rg.choice(['c0','c1']))
        if not o: continue
        ok,e,h=s.vf(P,tb[3],*o);assert ok;C['forged']+=1
        if not se:
            k,T,z=s.descent(P,tb,{},*o);C['pre won']+=k=='edge' and T in ch and s.F(P,T,z)==ch[T];continue
        M,V,dg,rt=tb;I,J=s.D(P,rt,h['R'],o[0])
        for l in range(L):
            al=I>>(L-1-l)*HT
            if h['m',l]!=M['m',l,al]:
                a=digits(s.Th(P,(4,l,al),h['m',l]),n1);i=star[l,al];b=dg[l,al][i]
                if a[i]>b:
                    C['star above']+=1;z=h['s',l]
                    for j in range(s.v):
                        if j!=i: z^=M['x',l,al,j,a[j]]
                    for p in range(a[i]-1,b,-1): z=s.F(P,(1,l,al,i,p),z)
                    C['pre won']+=s.F(P,(1,l,al,i,b),z)==ch[1,l,al,i,b]
                break
    print('pre',n,sw,n1,se,dict(C))
def se(n,n1,runs):
    # a valid witness gives Forge* (from hints alone) or a wide hit
    C=Counter()
    for r in range(runs):
        rg=random.Random(2*10**6+r);H=Fn(('s',r));s=Sch(H,n,n,n1,1);P=1;tb=s.table(lambda T:rg.getrandbits(n),lambda T,M:s.Th(P,T,M));M,V,dg,rt=tb;sg={}
        for m in range(3):
            g=s.sign(P,tb,rg.getrandbits(20),m);I,J=s.D(P,rt,g[0],m);sg.update({(I,i,j):g[1][i][0] for i,j in enumerate(J)})
        o=forger(s,P,pubview(tb),sg,rg,rg.choice(['f','c0','c1','r']))
        if not o or not s.vf(P,rt,*o)[0]: continue
        ok,e,h=s.vf(P,rt,*o);I,J=s.D(P,rt,h['R'],o[0]);fs=None
        for l in range(L):
            al=I>>(L-1-l)*HT
            if h['m',l]!=M['m',l,al]:
                a=digits(s.Th(P,(4,l,al),h['m',l]),n1);x=0
                for j in range(s.v): x^=M['x',l,al,j,a[j]]
                fs='digest' if a==dg[l,al] else 'sum' if x==h['s',l] else '';break
        if fs is None:
            x=0
            for i,j in enumerate(J): x^=M[5,I,i,j]
            fs='cover' if all((I,i,j) in sg for i,j in enumerate(J)) else 'fsum' if x==h['F'] else ''
        hit=any(T[0]!=4 and y==V[T] and x!=M[T] for T,(x,y) in e.items());assert fs or hit;C[fs or 'wide hit']+=1
    print('se',n,n1,dict(C))
def short(runs):
    # a signature without its layers, on a message that was not signed
    H=Fn('short');s=Sch(H,4,4,4,0);tb=s.table(lambda T:H('L',T)%16,lambda T,M:s.Th(1,T,M));print('no layers: accepted',sum(s.vf(1,tb[3],1,(R,[(0,[0]*A)]*K,[]))[0] for R in range(runs)),'of',runs)
if __name__=='__main__': many(4,6,3000);many(4,4,1500);many(6,8,600);pre(4,6,4,0,1500);pre(5,5,4,1,3000);se(5,4,3000);se(7,4,1000);short(200)
