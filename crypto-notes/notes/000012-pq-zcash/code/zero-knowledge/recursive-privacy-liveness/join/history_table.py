# Fill the control rows of the history table (any function as hash; adders replaced by a function g, borrows by <) at several sizes.
import random,hashlib,collections
B=10;TOP=2**B-1
H=lambda *a:int.from_bytes(hashlib.sha256(repr(a).encode()).digest()[:8],'little')|1
def file(F):
    z=sorted(F);s=len(z);sp=s//3;Z=lambda i:0 if i==0 else (z[i-1] if i<=s else TOP)
    memo={}
    def inp(l,a): return tuple(Z(3*a+i) for i in range(4)) if l==0 else tuple(N(l-1,4*a+i) for i in range(4))
    def N(l,a):
        if a*4**l>sp: return 0
        if (l,a) not in memo: memo[l,a]=H('leaf' if l==0 else 'quad',inp(l,a))
        return memo[l,a]
    lam=0
    while not sp<4**(lam+1): lam+=1
    return Z,s,inp,N,lam
def line0(): return dict(D=[(0,0,0,0)]*15,sel=[0]*52,ex=[0]*14,u=[0]*3,e=[0]*4,live=0,ct=0,sa=0,id=[0]*8,st=[0]*8,en=[0]*8,key=0,g=0,zl=0,zh=0,tt=0,pv=0,nx=0,f=0,lo=0)
def O(L,l): return H('rec',L['pv'],L['f'],L['lo'],L['D'][14]) if l==14 else H(('leaf' if l==0 else 'quad') if L['live'] else 'dead',L['D'][l])
def rows(T,hist,ports):
    n=len(T);Zr=line0()
    for i,L in enumerate(T):
        X=T[i+1] if i+1<n else Zr
        for l in range(13):
            for a in range(4):
                if L['sel'][4*l+a] and O(L,l)!=L['D'][l+1][a]: return ('sel',i)
        for l in range(14):
            if L['ex'][l] and O(L,l)!=L['tt']: return ('ex',i)
            if (L['ex'][l]+sum(L['sel'][max(0,4*l-4):min(52,4*l+4)])+(L['live'] if l==0 else 0))%2: return ('parity',i)
        if L['ct'] and O(L,14)!=L['nx']: return ('chain',i)
        if L['sa'] and O(L,14)!=hist: return ('start',i)
        for j,(k,lo,on) in enumerate(ports):
            if L['id'][j] and (L['key']!=k or not L['live']): return ('key',i)
            if L['en'][j] and L['lo']!=lo: return ('end',i)
            if L['st'][j] and not(L['id'][j] and L['sa']): return ('first',i)
            if (L['id'][j]+L['en'][j]+X['id'][j]+X['st'][j])%2: return ('id',i)
        for a in range(3):
            if L['u'][a] and (L['zl'],L['zh'])!=(L['D'][0][a],L['D'][0][a+1]): return ('u',i)
        for a in range(4):
            if L['e'][a] and L['tt']!=L['D'][14][a]: return ('e',i)
        if any((x+L['live'])%2 for x in (sum(L['u']),sum(L['e']),L['ct']+L['sa'],L['zl']<L['g'],L['g']<L['zh'])): return ('live',i)
        if L['pv']!=X['nx']: return ('next',i)
        if L['g']!=(nf(L['key'],L['f']) if L['live'] else 0): return ('nf',i)
    for j,(k,lo,on) in enumerate(ports):
        if sum(L['st'][j] for L in T)%2!=on: return ('port',j)
    return 'ok'
nf=lambda k,f:H('nf',k,f)%2**B
r=random.Random(2);c=collections.Counter()
for t in range(4000):
    n=r.choice([4,8,16,32]);e=r.randint(0,12);Fs=[set(r.sample(range(2**B),r.choice([0,1,2,3,11,12,13,47,48,200])))|set(r.sample([0,TOP],r.randint(0,2))) for _ in range(e)]
    fl=[file(F) for F in Fs];rec=[];p=0
    for f,(Z,s,inp,N,lam) in enumerate(fl): p=H('rec',p,f,f,tuple(N(lam,a) for a in range(4)));rec.append(p)
    hist=rec[-1] if e else 0
    sp=[(r.choice([1,2,3,r.randrange(10**6)]),r.randint(0,e+1)) for _ in range(r.randint(0,4))]
    reads=sum(max(e-b,0) for k,b in sp)
    if any(nf(k,f) in Fs[f]|{0,TOP} for k,b in sp for f in range(b,e)): c['host refuses: no read']+=1;continue
    if reads>n: c['over']+=1;continue
    T=[];ports=[(0,0,0)]*8
    for j,(k,b) in enumerate(sp):
        if b>=e: continue
        ports[j]=(k,b,1)
        for f in range(e-1,b-1,-1):
            Z,s,inp,N,lam=fl[f];g=nf(k,f);i=max(i for i in range(s+1) if Z(i)<g);a=i//3
            L=line0();L.update(live=1,key=k,g=g,f=f,lo=f,pv=rec[f-1] if f else 0,zl=Z(i),zh=Z(i+1),sa=int(f==e-1),ct=int(f<e-1))
            for x in('id','st','en','u','e','sel','ex','D'): L[x]=list(L[x])
            L['id'][j]=1;L['st'][j]=int(f==e-1);L['en'][j]=int(f==b);L['u'][i%3]=1
            for l in range(lam+1):
                L['D'][l]=inp(l,a)
                if l<lam: L['sel'][4*l+a%4]=1;a//=4
            L['ex'][lam]=1;L['tt']=N(lam,a);L['e'][a]=1;L['D'][14]=tuple(N(lam,q) for q in range(4));T.append(L)
    T+=[line0() for _ in range(n-len(T))]
    for i in range(1,n): T[i]['nx']=T[i-1]['pv']
    c[('full ' if reads==n else 'under ')+str(rows(T,hist,ports)[0] if rows(T,hist,ports)!='ok' else 'ok')]+=1
print(dict(c))
