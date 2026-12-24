# toy model: trie paths and steps, and the fused filing rules under reorganisations; hashes are free terms (interned)
import random,copy
ND=3 # full octal digits; last digit has one bit -> keys of 10 bits
W=3*ND+1
def dig(k,i): return (k>>(W-3*(i+1)))&7 if i<ND else k&1
tab={}
def H(*a): return tab.setdefault(a,('h',len(tab)))
def leaf(L): return H('lf',*(list(L)+[0,0,0])[:3])
def R(i,L):
    if len(L)<=3: return leaf(L)
    assert i<ND
    y=[R(i+1,[k for k in L if dig(k,i)==j]) for j in range(8)]+[0]
    return H('top',i,*[H(p,i,*y[3*p:3*p+3]) for p in range(3)])
Z=leaf([])
def path(c,L,k):
    s=[];i=c
    while len(L)>3:
        y=[R(i+1,[x for x in L if dig(x,i)==j]) for j in range(8)]+[0]
        P=[H(p,i,*y[3*p:3*p+3]) for p in range(3)]; j=dig(k,i);p=j//3
        a=y[3*p:3*p+3];del a[j%3];b=P[:];del b[p];s.append((a,b))
        L=[x for x in L if dig(x,i)==j];i+=1
    return ((list(L)+[0,0,0])[:3],s)
def climb(c,k,y,s):
    for n in range(len(s)-1,-1,-1):
        i=c+n;j=dig(k,i);a=list(s[n][0]);a.insert(j%3,y);z=H(j//3,i,*a);b=list(s[n][1]);b.insert(j//3,z);y=H('top',i,*b)
    return y
def X(c,rt,k,p): return len(p[1])<=ND-c and k not in p[0] and climb(c,k,H('lf',*p[0]),p[1])==rt
def step(c,rt,k,p):
    if not X(c,rt,k,p): return None
    t=list(p[0]);l=c+len(p[1])
    if 0 in t: t[t.index(0)]=k;y=H('lf',*t)
    else:
        if any(dig(x,i)!=dig(k,i) for x in t for i in range(l)): return None
        y=R(l,t+[k])
    return climb(c,k,y,p[1])
rnd=random.Random(1);c=1
def key(): # clustered keys, 2 shards, shard 0 included
    s=rnd.choice([0,5]);k=(s<<7)|(rnd.choice([0,3,7])<<4)|rnd.randrange(16) if rnd.random()<.7 else (s<<7)|rnd.randrange(128)
    return k or 1
# absence and insertion
n=bad=f=0
for _ in range(400):
    L=[]
    for _ in range(40):
        k=(key()&127) or 1
        rt=R(c,L);p=path(c,L,k);n+=1
        if k in L:
            assert not X(c,rt,k,p)
            for o in range(1,128,7): # foreign and truncated paths
                q=path(c,L,o)
                for cut in range(len(q[1])+1):
                    f+=1;bad+=X(c,rt,k,(q[0],q[1][:cut]))
        else:
            assert step(c,rt,k,p)==R(c,L+[k]);L.append(k)
print('steps',n,'forged tried',f,'passed',bad)
G,LIFE,MIN=2,6,2  # grid, life, least age
def anchors(t): return [h for h in range(max(0,t-LIFE),t-MIN+1) if h%G==0]
def fused(mut,walks=300,T=40):
    dbl=blocked=tests=filed=fl=wrong=off=0
    for w in range(walks):
        st={s:dict(rt=Z,Q=[],J=[],log=[],F=0) for s in (0,5)};on=rnd.randrange(0,12)
        chain=[(0,copy.deepcopy(st))];uid=1;pool=[] # pool: every true fact ever seen, on any fork
        pend=[]
        for _ in range(T):
            if len(chain)>3 and rnd.random()<.15: del chain[-rnd.randint(1,min(5,len(chain)-1)):]
            t=len(chain);st=copy.deepcopy(chain[-1][1]);live=t>=on
            for S in st.values(): S['J']=[e for e in S['J'] if e[0]>t-LIFE-(0 if mut!='shortJ' else -2)]
            def accept(k,h,u,up):
                S=st[k>>7];res=[]
                for i in range(len(S['J'])+1):
                    if i and S['J'][-i][0]<=h: break
                    r=S['rt'] if i==0 else S['J'][-i][2]
                    P=([e[1] for e in S['J'][len(S['J'])-i:]] if mut!='noJ' else [])+(S['Q'] if mut!='noQ' else [])
                    if r==u and k not in P: res.append(P if mut!='nolock' else [])
                return res
            A=[h for h in anchors(t) if not live or h>=on]
            for _ in range(rnd.randint(0,5)):
                if not A: break
                # completeness of pending facts
                if live:
                    for (k,h,hid,u,up,g,gid) in pend:
                        if h in A and k not in st[k>>7]['log'] and g<t and chain[g][0]==gid:
                            ok=bool(accept(k,h,u,up))
                            if chain[h][0]==hid: tests+=1;blocked+=not ok
                            else: off+=not ok
                    for (k,u,up) in pool:
                        if k in st[k>>7]['log'] and any(accept(k,h,u,up) for h in A): dbl+=1
                k=key();S=st[k>>7];h=rnd.choice(A)
                if not live:
                    if k not in S['Q']: S['Q'].append(k);S['log'].append(k)
                    continue
                g=rnd.randint(h,t-1);O=chain[g][1][k>>7];L=O['log'][:O['F']];up=step(c,O['rt'],k,path(c,L,k))
                if up is None: continue
                pool.append((k,O['rt'],up))
                g0=g
                while g0>0 and chain[g0-1][1][k>>7]['rt']==O['rt']: g0-=1
                pend.append((k,h,chain[h][0],O['rt'],up,g0,chain[g0][0]))
                if rnd.random()<.4: continue
                r=accept(k,h,O['rt'],up)
                if not r: continue
                if k in S['log']: dbl+=1;continue
                S['log'].append(k);filed+=1
                if r[0]: S['Q'].append(k)
                else: S['J'].append((t,k,S['rt']));S['rt']=up;S['F']+=1
            if live:
                for S in st.values():
                    while S['Q'] and rnd.random()<.6:
                        k=S['Q'][0];up=step(c,S['rt'],k,path(c,S['log'][:S['F']],k))
                        if up is None: wrong+=1;break
                        S['Q'].pop(0);S['J'].append((t,k,S['rt']));S['rt']=up;S['F']+=1;fl+=1
            for S in st.values(): wrong+= S['rt']!=R(c,S['log'][:S['F']]) or S['Q']!=S['log'][S['F']:]
            chain.append((uid,st));uid+=1;pend=pend[-30:];pool=pool[-60:]
    print('fused',mut,dict(filed=filed,flush=fl,double=dbl,wrong=wrong,tests=tests,blocked=blocked,fail_without_block_h=off))
for m in (None,'noJ','noQ','nolock','shortJ'): fused(m)
