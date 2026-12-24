# compositions.py MODE COUNT [LEVELS] : malicious compositions in the stateful scheme; MODE full, enum (profile tests) or a control
import random, sys, itertools
K=3; LAM=3; MODE=sys.argv[1] if len(sys.argv)>1 else 'full'; COUNT=int(sys.argv[2]) if len(sys.argv)>2 else 10000
if len(sys.argv)>3: LAM=int(sys.argv[3])
rk=lambda p:p[1]
V=[('x',0),('y',0),('z',0)]
H={k:[('a',k),('b',k)] for k in range(1,K+1)}
ALLH=[h for k in H for h in H[k]]
def prof(seq,K=K):
    ph=[];om=[]
    for k in range(1,K+1):
        c=[p for p in seq if rk(p)>=k]
        ph.append(c[0] if c else None); om.append(c[-1] if c else None)
    return tuple(ph),tuple(om)
def wf(s,t,ph,om,skip=None,K=K):
    for k in range(1,K+1):
        a,b=ph[k-1],om[k-1]
        if skip!='iff' and (a is None)!=(b is None): return False
        if k>1:
            if a is not None and ph[k-2] is None: return False
            if b is not None and om[k-2] is None: return False
        for e,arr in ((a,ph),(b,om)):
            if e is None: continue
            if rk(e)<k: return False
            if rk(e)>k and arr[k]!=e: return False
        if skip=='endor':
            if rk(s)>=k and s not in(a,b): return False
            if rk(t)>=k and t not in(a,b): return False
        elif skip!='end':
            if rk(s)>=k and a!=s: return False
            if rk(t)>=k and b!=t: return False
    return True
def seqprof(s,t,ph,om,K=K):
    return prof([s]+[p for p in ph if p]+[p for p in reversed(om) if p]+[t],K)==(ph,om)
# message=(s,t,ph,om)
def mtest(L,R):
    if L[1]!=R[0]: return False
    m=L[1]
    for k in range(rk(m)+1,K+1):
        a,b=L[3][k-1],R[2][k-1]
        if a is not None and b is not None and a==b: return False
    return True
def mrg(L,R):
    return (L[0],R[1],tuple(a if a is not None else b for a,b in zip(L[2],R[2])),tuple(b if b is not None else a for a,b in zip(L[3],R[3])))
# tree: ('c',lvl,msg) closed ; ('o',lvl,[children]) open
def shown(T): return [T] if T[0]=='c' else [x for c in T[2] for x in shown(c)]
def shape(T):
    if T[1]>=LAM: return False
    if T[1]==0: return T[0]=='c'
    def sp(n,side):
        if n[1]==0: return n[0]=='c'
        if n[0]!='o' or len(n[2]) not in(2,3) or any(c[1]!=n[1]-1 for c in n[2]): return False
        i=0 if side==0 else len(n[2])-1
        return all(c[0]=='c' for j,c in enumerate(n[2]) if j!=i) and sp(n[2][i],side)
    if T[0]!='o' or len(T[2]) not in(2,3) or any(c[1]!=T[1]-1 for c in T[2]): return False
    return all(c[0]=='c' for c in T[2][1:-1]) and sp(T[2][0],0) and sp(T[2][-1],1)
def merged(ms):
    a=ms[0]
    for b in ms[1:]: a=mrg(a,b)
    return a
SK=MODE[3:] if MODE.startswith('no-') else None
def Vf(s,t,row,why=False):
    def no(w): return w if why else False
    if row=='pass': return True
    if not row or rk(s) or rk(t): return no('empty/ends')
    if not all(shape(P) for P in row): return no('shape')
    ms=[x[2] for P in row for x in shown(P)]
    if ms[0][0]!=s or ms[-1][1]!=t or any(a[1]!=b[0] for a,b in zip(ms,ms[1:])): return no('chain')
    if not all(wf(*m,skip=SK) for m in ms): return no('wf')
    pm=[merged([x[2] for x in shown(P)]) for P in row]
    if MODE!='nopart':
        for m in pm:
            if (m[2],m[3])!=prof([m[0],m[1]]): return no('part')
    cuts=[m[1] for m in pm[:-1]]
    r=[rk(c) for c in cuts]
    if any(x<1 for x in r): return no('cuthub')
    if MODE!='anycuts' and r:
        i=0
        while i+1<len(r) and r[i+1]>r[i]: i+=1
        if i+1<len(r) and r[i+1]==r[i]: i+=1
        while i+1<len(r) and r[i+1]<r[i]: i+=1
        if i!=len(r)-1: return no('cutrank')
    if MODE=='adjacent':
        if not all(mtest(a,b) for a,b in zip(ms,ms[1:])): return no('merge')
    elif MODE=='partsonly':
        a=pm[0]
        for b in pm[1:]:
            if not mtest(a,b): return no('merge')
            a=mrg(a,b)
    else:
        a=ms[0]
        for b in ms[1:]:
            if not mtest(a,b): return no('merge')
            a=mrg(a,b)
    return True
class Bad(Exception): pass
NT=[0]
def close(n):
    if n[0]=='c': return n
    cs=[close(c) for c in n[2]]; ms=[c[2] for c in cs]
    NT[0]+=1
    if len(ms)==2:
        if not mtest(*ms): raise Bad('tuple2')
        return ('c',n[1],mrg(*ms))
    a,b,c=ms
    if not(mtest(a,b) and mtest(mrg(a,b),c)): raise Bad('tuple3L')
    if not(mtest(b,c) and mtest(a,mrg(b,c))): raise Bad('tuple3R')
    assert mrg(mrg(a,b),c)==mrg(a,mrg(b,c))
    return ('c',n[1],mrg(mrg(a,b),c))
def hang(n,B,side):
    if n[1]==B[1]+1: ch=n[2]+[B] if side else [B]+n[2]
    else:
        i=len(n[2])-1 if side else 0
        r=hang(n[2][i],B,side); ch=n[2][:i]+r+n[2][i+1:]
    if len(ch)==4: return [('o',n[1],ch[:2]),('o',n[1],ch[2:])]
    return [('o',n[1],ch)]
def tidy(T):
    if T[1]==0: return T
    def sp(n,side):
        if n[1]==0: return n
        i=0 if side==0 else len(n[2])-1
        return ('o',n[1],[sp(c,side) if j==i else close(c) for j,c in enumerate(n[2])])
    c=T[2]; return ('o',T[1],[sp(c[0],0)]+[close(x) for x in c[1:-1]]+[sp(c[-1],1)])
def join(A,B):
    if A[1]==B[1]: r=[A,B]
    elif A[1]>B[1]: r=hang(A,B,1)
    else: r=hang(B,A,0)
    T=r[0] if len(r)==1 else ('o',r[0][1]+1,r)
    if T[1]>=LAM: close(T); return 'pass'
    return tidy(T)
ends=lambda P:(shown(P)[0][2][0],shown(P)[-1][2][1])
ST={'drop':0,'nodrop':0,'pass':0,'tiesame_in':0,'tiesame_out':0,'nocut':0,'s=t':0,'loopm':0,'hid':0}
def Comp(L,R):
    if L=='pass' or R=='pass': return 'pass'
    mL=merged([x[2] for P in L for x in shown(P)]); mR=merged([x[2] for P in R for x in shown(P)])
    ks=[k for k in range(1,K+1) if mL[3][k-1] is not None and mL[3][k-1]==mR[2][k-1]]
    if ks:
        h=mL[3][(min(ks) if MODE=='lowest' else max(ks))-1]
        cl=[i for i,P in enumerate(L[:-1]) if ends(P)[1]==h]; cr=[i for i,P in enumerate(R[:-1]) if ends(P)[1]==h]
        if not cl or not cr: raise Bad('nocutnamed')
        row=L[:cl[-1]+1]+R[cr[0]+1:]; ST['drop']+=1
    else: row=L+R; ST['nodrop']+=1
    J=[ends(P)[1] for P in row[:-1]]
    keep=set()
    for k in range(1,K+1):
        c=[i for i,p in enumerate(J) if rk(p)>=k]
        if c:
            if MODE=='byname': keep|={i for i,p in enumerate(J) if p in(J[c[0]],J[c[-1]])}
            else: keep|={c[0],c[-1]}
    groups=[[]]
    for i,P in enumerate(row):
        groups[-1].append(P)
        if i in keep: groups.append([])
    out=[]
    for g in groups:
        if not g: raise Bad('emptygroup')
        g=list(g)
        while len(g)>1:
            i=random.randrange(len(g)-1); x=join(g[i],g[i+1])
            if x=='pass': ST['pass']+=1; return 'pass'
            g[i:i+2]=[x]
        out.append(g[0])
    return out
def rshape(l):
    if l==0: return ('c',0,None)
    def sp(i,side):
        if i==0: return ('c',0,None)
        o=[('c',i-1,None)]*random.choice((1,1,2)); s=sp(i-1,side)
        return ('o',i,[s]+o if side==0 else o+[s])
    return ('o',l,[sp(l-1,0)]+[('c',l-1,None)]*random.choice((0,0,1))+[sp(l-1,1)])
def fill(T,it):
    return ('c',T[1],next(it)) if T[0]=='c' else ('o',T[1],[fill(c,it) for c in T[2]])
def rmsg(a,b,top):
    pts=[h for h in ALLH if rk(h)<=top]
    if SK and pts and random.random()<.35:
        for _ in range(25):
            inner=[random.choice(pts) for _ in range(random.choice((0,1,2,3)))]
            ph,om=map(list,prof([a]+inner+[b])); o=[None,None,None]+pts
            for _ in range(random.choice((1,2))): random.choice((ph,om))[random.randrange(top)]=random.choice(o)
            ph,om=tuple(ph),tuple(om)
            if wf(a,b,ph,om,skip=SK) and not wf(a,b,ph,om): return (a,b,ph,om)
    inner=[random.choice(pts) for _ in range(random.choice((0,0,0,1,1,2,2,3,4)))] if pts else []
    return (a,b)+prof([a]+inner+[b])
def rpart(p,q):
    lo,hi=sorted((rk(p),rk(q)))
    for _ in range(300):
        T=rshape(random.choice([0,0,1,1]+list(range(LAM)))); n=len(shown(T))
        top=K if MODE=='nopart' and random.random()<.5 else (hi if random.random()<.5 else lo)
        pts=V*2+[h for h in ALLH if rk(h)<=top]
        js=[p]+[random.choice(pts) for _ in range(n-1)]+[q]
        ms=[rmsg(a,b,top) for a,b in zip(js,js[1:])]
        m=merged(ms)
        if MODE!='nopart' and (m[2],m[3])!=prof([p,q]): continue
        if MODE not in('adjacent','partsonly'):
            a=ms[0];ok=True
            for b in ms[1:]:
                if not mtest(a,b): ok=False;break
                a=mrg(a,b)
            if not ok: continue
        return fill(T,iter(ms))
    return ('c',0,(p,q)+prof([p,q]))
def rsig(s,t):
    while True:
        if MODE=='anycuts': cuts=[random.choice(ALLH) for _ in range(random.randrange(2*K+4))]
        else:
            top=random.randrange(K+1); cuts=[]
            if top:
                up=[k for k in range(1,top) if random.random()<.5]; dn=[k for k in range(top-1,0,-1) if random.random()<.5]
                cuts=[random.choice(H[k]) for k in up+[top]*random.choice((1,2))+dn]
        js=[s]+cuts+[t]
        row=[rpart(a,b) for a,b in zip(js,js[1:])]
        if Vf(s,t,row) is True: return row
def tiesame(row):
    return any(ends(P)[0]==ends(P)[1] and rk(ends(P)[0])>0 for P in row)
def hid(row):
    for P in row:
        p,q=ends(P); lo=min(rk(p),rk(q))
        for x in shown(P):
            m=x[2]
            if any(e and rk(e)>lo and e not in(p,q) for e in m[2]+m[3]): return True
    return False
def show(row):
    f=lambda p:'-' if p is None else p[0]+str(p[1])
    return ' | '.join(' '.join('[%s>%s ph=%s om=%s]'%(f(m[2][0]),f(m[2][1]),','.join(map(f,m[2][2])),','.join(map(f,m[2][3]))) for m in shown(P)) for P in row)
if MODE=='enum':
    for KK,hs in((2,[('a',1),('b',1),('a',2),('b',2)]),(3,[('a',1),('b',1),('a',2),('b',2),('a',3)])):
        E=[('x',0)]+hs; o=[None]+E; n=d=w=0; W=[]
        for s in E:
            for t in E:
                for ph in itertools.product(o,repeat=KK):
                    for om in itertools.product(o,repeat=KK):
                        n+=1; a=wf(s,t,ph,om,K=KK); b=seqprof(s,t,ph,om,KK); d+=a!=b; w+=a
                        if a: W.append((s,t,ph,om))
        print('K',KK,'tested',n,'wf',w,'differ',d,flush=True)
        by={}
        for m in W: by.setdefault(m[0],[]).append(m)
        n=d=0
        for a in W:
            for b in by[a[1]]:
                n+=1; d+= not wf(*mrg(a,b),K=KK)
        print(' merges',n,'not wf',d,flush=True)
        if KK==3:
            random.seed(1); n=d=0
            while n<10**6:
                a=random.choice(W); b=random.choice(by[a[1]]); c=random.choice(by[b[1]]); n+=1
                d+=(mtest(a,b) and mtest(mrg(a,b),c))!=(mtest(b,c) and mtest(a,mrg(b,c)))
            print(' triples',n,'bracketing differs',d)
    sys.exit()
random.seed(7); n=f=0; pool={}; best=None; why={}
while n<COUNT:
    s,m,t=(random.choice(V) for _ in range(3))
    def get(a,b):
        p=pool.get((a,b))
        return random.choice(p) if p and random.random()<.4 else rsig(a,b)
    L,R=get(s,m),get(m,t); n+=1
    ST['tiesame_in']+=tiesame(L) or tiesame(R); ST['nocut']+=len(L)==1 and len(R)==1; ST['s=t']+=s==t; ST['loopm']+=s==m or m==t; ST['hid']+=hid(L) or hid(R)
    try:
        if max(len(L),len(R))>2*K+1: raise Bad('length')   # an accepted signature has at most 2K+1 parts
        O=Comp(L,R); v=Vf(s,t,O,True)
    except Bad as e: v=str(e); O=None
    if v is not True:
        f+=1; why[v]=why.get(v,0)+1; x=show(L)+'   ++   '+show(R)
        if best is None or len(x)<len(best): best=x
    elif O!='pass':
        ST['tiesame_out']+=tiesame(O); p=pool.setdefault((s,t),[]); p.append(O)
        if len(p)>200: p.pop(random.randrange(200))
print(MODE,'LAM',LAM,'comps',n,'fail',f,why,'nodes proved',NT[0],ST)
if best: print('  ex:',best)
