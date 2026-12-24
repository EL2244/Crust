# Plaintext toy of record lists on acyclic graphs (pre-order lists, any heights, arity <=3).
# Controls drop: o rising paths, k distinct ends, 2 agreement of records, 3 the known-place test, r its root case.
import random, itertools, hashlib
R=random.Random(11)
# tuple=(out,(ins)); record=(path,tuples); query=(hit,c); K maps a message to what hits and ends read
def up(q,K,t,ch):
    hit,c=q; o=[];ks=set()
    for r in ([((),(t,))] if hit(K(t[0])) else [])+[((j,)+p,(t,)+u) for j,s in enumerate(ch) for p,u in s]:
        k=K(r[1][-1][0])
        if k not in ks: ks.add(k); o.append(r)
    return tuple(o[:c])
def known(m,ss):
    d={((),m)}
    for s in ss:
        for p,u in s:
            for i,t in enumerate(u):
                for j,y in enumerate(t[1]): d.add((p[:i]+(j,),y))
    return d
def missing(K,m,qs,ss,root=1):
    kn=sorted(known(m,ss))
    for b,((hit,c),s) in enumerate(zip(qs,ss)):
        for x,y in kn:
            if (x or root) and hit(K(y)) and not(any(K(u[-1][0])==K(y) and p<=x for p,u in s) or (len(s)==c and all(p<x for p,u in s))): return b,x
def inv(C,K,m,qs,ss,dr=''):
    for (hit,c),s in zip(qs,ss):
        if len(s)>c: return 0
        for p,u in s:
            if len(u)!=len(p)+1 or u[0][0]!=m or not hit(K(u[-1][0])) or not all(map(C,u)): return 0
            if any(p[i]>=len(u[i][1]) or u[i][1][p[i]]!=u[i+1][0] for i in range(len(p))): return 0
        if 'o' not in dr and any(s[i][0]>=s[i+1][0] for i in range(len(s)-1)): return 0
        if 'k' not in dr and len({K(u[-1][0]) for p,u in s})<len(s): return 0
    if '2' not in dr:
        for (p,u),(p2,u2) in itertools.combinations([r for s in ss for r in s],2):
            for i in range(min(len(u),len(u2))):
                if u[i]!=u2[i]: return 0
                if i>=len(p) or i>=len(p2) or p[i]!=p2[i]: break
    return '3' in dr or missing(K,m,qs,ss,'r' not in dr) is None
def rnd(pick,C,K,m,qs,dr=''):
    for _ in range(30):
        ms=[{}]*2 if '2' not in dr else [{},{}]
        def rec(b,p=None):
            y=m;u=[];q=()
            while 1:
                if q not in ms[b]: ms[b][q]=pick(q,y)
                t=ms[b][q]; u.append(t)
                if p is None:
                    if not t[1] or R.random()<.25: return q,tuple(u)
                    j=R.randrange(len(t[1]))
                else:
                    if len(q)==len(p): return q,tuple(u)
                    j=p[len(q)]
                    if j>=len(t[1]): return None
                y=t[1][j]; q+=(j,)
        def norm(b,l):
            o=[];ks=set()
            for r in sorted(set(l)):
                k=K(r[1][-1][0])
                if qs[b][0](k) and ('k' in dr or k not in ks): ks.add(k); o.append(r)
            return tuple(o[:qs[b][1]])
        ss=[norm(b,[rec(b) for _ in range(R.choice((0,1,2,4,8)))]) for b in (0,1)]
        for _ in range(40):
            v=None if '3' in dr else missing(K,m,qs,ss,'r' not in dr)
            if v is None: break
            r=rec(*v)
            if r is None: break
            ss[v[0]]=norm(v[0],list(ss[v[0]])+[r])
        if 'o' in dr: ss=[tuple(R.sample(s,len(s))) for s in ss]
        if inv(C,K,m,qs,ss,dr): return ss
fb=lambda bad,t: next((j for j,y in enumerate(t[1]) if bad(y)),None)
canon=lambda bad,r: all(bad(t[0]) for t in r[1]) and all(fb(bad,r[1][i])==j for i,j in enumerate(r[0]))
stray=lambda bad,r: any(not bad(t[0]) and fb(bad,t) is not None for t in r[1])
def left(bad,r):
    for i,j in enumerate(r[0]):
        f=fb(bad,r[1][i])
        if not bad(r[1][i][0]) or f is None or j>f: return 0
        if j<f: return 1
    return 0
def count(bad,K,m,qs,ss,st,room):
    f=0
    for a,b in ((0,1),(1,0)):
        ca=[r for r in ss[a] if canon(bad,r)]; cb=[r for r in ss[b] if canon(bad,r)]
        A=[r for r in ca if fb(bad,r[1][-1]) is not None]; F=len(ca)-len(A); S=sum(not r[0] for r in ca)
        f|=F>1 or S!=bool(qs[a][0](K(m)))
        A1=sum(qs[b][0](K(r[1][-1][1][fb(bad,r[1][-1])])) for r in A); B1=sum(qs[a][0](K(r[1][-2][0])) for r in cb if r[0])
        lf=[r for r in ss[b] if left(bad,r)]; f|=any(not stray(bad,r) and bad(r[1][-1][0]) for r in lf)
        st['A>0']+=A1>0; st['F']+=F
        if A1>B1:
            if any(stray(bad,r) for r in ss[b]): st['stray']+=1
            elif room is not None and len(lf)>=room: st['over']+=1
            else: f=1
        st['strict<']+=A1<B1
    return f
def test(n,dr='',noh=False,one=False,short=False):
    cl=[0,0,0]; st={k:0 for k in('A>0','F','stray','over','strict<')}; lf=0
    for _ in range(n):
        w=R.randint(2,4); D=R.randint(2,4); r=R.choice((2,2,3)); M=[(h,z) for h in range(D+1) for z in range(w)]
        T={m:[(m,tuple(R.choice([x for x in M if x[0]<m[0]]) if R.random()<.3 else (m[0]-1,R.randrange(w)) for _ in range(R.randint(1,r)))) for _ in range(4)]+[(m,())]*(R.random()<.3) if m[0] else [(m,())] for m in M}
        C=lambda t:t in T[t[0]]; pick=lambda q,y:R.choice(T[y]); K=(lambda m:m[1]) if noh else (lambda m:m); k=R.randint(1,3); c=1 if one else 2 if short else D+k
        H=[{K(R.choice(M))} if one else {K(x) for x in M if R.random()<de} for de in (R.choice((.2,.5,.9)),)*2]; qs=[(x.__contains__,c) for x in H]
        m=(D,R.randrange(w)); t=R.choice(T[m]); ch=[rnd(pick,C,K,y,qs,dr) for y in t[1]]
        if None in ch: continue
        ss=[up(qs[b],K,t,[x[b] for x in ch]) for b in (0,1)]; cl[0]+=1; cl[1]+=not inv(C,K,m,qs,ss,dr); cl[2]+=bool(ss[0] and ss[1])
        for s in (ss,rnd(pick,C,K,m,qs,dr)):
            for _ in range(3):
                B={x for x in M if R.random()<.6}|{m}|(H[0]|H[1] if one else set())
                if R.random()<.5 and not one: Z={z for z in range(w) if R.random()<.6}|{m[1]}; B={x for x in M if x[1] in Z}
                if s: lf+=count(B.__contains__,K,m,qs,s,st,None if one else k)
    return cl,lf,st
print('invariant [tests, closure fails, both nonempty], count fails, cases'); print(' full test',test(2500)); print(' one aim, c=1',test(1500,one=True))
print(' short lists c=2 (closure only)',test(1500,short=True)[0])
for d in ('o','k','2','3','r'): print(' control drop',d,test(700,d)[:2],' c=2:',test(500,d,short=True)[0])
print(' control: ends read without height',test(900,noh=True)[:2])
Hs=lambda *a: hashlib.sha256(repr(a).encode()).hexdigest()[:14]
def digests(n,dig=True,faults=True,kk=6):
    st={k:0 for k in('A>0','F','stray','over','strict<')}; o=dict(runs=0,bad=0,fail=0,invf=0,leftNotCl=0,notFault=0,found=0,exp=0.,arb=0)
    for _ in range(n):
        kind=R.choice(('perm','exp','fib','big','loop')); w=R.randint(2,6); D=R.randint(3,10); P=[R.sample(range(w),w) for _ in range(D+1)]; E=[[(R.randrange(w),R.randrange(w)) for _ in range(w)] for _ in range(D+1)]
        # name (i,x): src(a) or None, al1, al2, val
        if kind=='perm': al1=lambda a:(a[0]-1,a[1]); al2=lambda a,b:(a[0]-1,P[a[0]][b%w]); V=lambda a,x,y:y; nv=w
        if kind=='exp': al1=lambda a:(a[0]-1,E[a[0]][a[1]][0]); al2=lambda a,b:(a[0]-1,E[a[0]][a[1]][1]); V=lambda a,x,y:(x*y+a[1])%3; nv=3
        if kind=='fib': al1=lambda a:(a[0]-1,a[1]); al2=lambda a,b:(max(0,a[0]-2),a[1]); V=lambda a,x,y:x*y%101; nv=101
        if kind=='big': al1=lambda a:(a[0]-1,E[a[0]][a[1]%w][0]); al2=lambda a,b:(a[0]-1,b); V=lambda a,x,y:(x+y+a[0])%w; nv=10**6
        if kind=='loop': al1=lambda a:(a[0]-1,a[1]); al2=lambda a,b:(max(0,a[0]-1-b%3),b%w); V=lambda a,x,y:(x+2*y+1)%7; nv=7   # depth of the second call depends on the value
        S=lambda a:(a[1]+2)%nv; tr=lambda a,b,i:((a,b),1+max(x[1] for x in i),Hs(*i) if dig else '') if i else ((a,b),0,Hs() if dig else '')
        cm={}
        def can(a):
            if a not in cm:
                if a[0]==0: cm[a]=tr(a,S(a),())
                else: x=can(al1(a)); y=can(al2(a,x[0][1])); cm[a]=tr(a,V(a,x[0][1],y[0][1]),(x,y))
            return cm[a]
        top=(D,R.randrange(w)); can(top); Cl=set(cm.values()); f=lambda a:can(a)[0][1]; pr=R.choice((.02,.1,.25)); nvar=R.choice((1,2,3)); rep=R.choice((0,.4)); mm={}
        def mk(a):      # node=(message (h,triple), children); h free above the children
            v=(a,R.randrange(nvar))
            if v not in mm:
                ch=()
                if a[0]: x=mk(al1(a)); ch=(x,mk(al2(a,x[0][1][0][1])))
                b=V(a,*[c[0][1][0][1] for c in ch]) if ch else S(a)
                if faults and R.random()<pr: b=R.randrange(nv)
                elif b!=f(a) and R.random()<rep: b=f(a)
                mm[v]=((max([c[0][0]+1 for c in ch]+[0])+R.randint(0,1),tr(a,b,tuple(c[0][1] for c in ch))),ch)
            return mm[v]
        root=mk(top); o['runs']+=1; bad=lambda m:m[1] not in Cl; K=lambda m:m[1]
        if root[0][1][0][1]==f(top): continue
        o['bad']+=1; tu=lambda u:(u[0],tuple(c[0] for c in u[1])); k=kk; de=min(1,2/len(Cl))
        def pick(q,y):
            u=root
            for j in q: u=u[1][j]
            return tu(u)
        for _ in range(6):
            qs=[((lambda x,s=R.random():int(Hs(s,x),16)%10**6<de*10**6),D+k) for b in (0,1)]; ss=[]
            for q in qs:
                me={}
                def go(u):
                    if id(u) not in me: me[id(u)]=up(q,K,tu(u),[go(c) for c in u[1]])
                    return me[id(u)]
                ss.append(go(root))
            o['invf']+=not inv(lambda t:1,K,root[0],qs,ss); o['exp']+=de
            for z,s in enumerate((ss,rnd(pick,lambda t:1,K,root[0],qs))):
                if not s: continue
                o['arb']+=z; o['fail']+=count(bad,K,root[0],qs,s,st,k)
                o['leftNotCl']+=sum(left(bad,r) and bad(r[1][-1][0]) for l in s for r in l)
                for b,l in enumerate(s):
                    for r in l:
                        if canon(bad,r) and fb(bad,r[1][-1]) is None:
                            g=lambda m:m[1][0][1]==f(m[1][0][0]); t=r[1][-1]; o['notFault']+=g(t[0]) or not all(map(g,t[1])); o['found']+=(z==0 and b==0)
    o['exp']=round(o['exp']); return o,st
print('digests, memoised recursion',digests(500)); print(' control no digest',digests(300,False)); print(' tight room k=2',digests(250,kk=2)); print(' no faults: bad tops',digests(100,True,False)[0]['bad'])
