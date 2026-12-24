# Macro-level toy of the ranked compiler (ideal cells, ideal hash, table as verifier).
# Optional control argument: noG (the leaf scans wire g only), noll (inputs only need a smaller height).
import random,sys
L=5; HD,TY,NU,SEC,PI,A1,AO,PAD=range(8); T=8
U0=[HD];U2=[TY,NU,SEC];U1=[PI,A1,AO,PAD]; OPS={SEC:(HD,TY,NU),A1:(HD,PI),AO:(A1,)}
CTRL=sys.argv[1] if len(sys.argv)>1 else ''
if CTRL not in ('','noG','noll'): sys.exit('usage: python3 compiler_macro.py [noG|noll]')
tab={}; roots={}; Vok=set(); Cok=set(); n=[0]; HDS=[]
def rk(t): return L+1 if t==0 else (t&-t).bit_length()
def mn(t): return t&(t-1)
def sub(s,t): return s&~t==0
def ll(s,t): return sub(s>>(rk(t)-1)<<(rk(t)-1),mn(t))
def pack(i,x):
    d=x[2]; x=(x[0],x[1],d if d is not None and d[0]>i else None)  # cut: only higher-rank cells fit
    n[0]+=1; c=(i,n[0]); tab[c]=x; return c
def dec(k,r,c):
    assert r<k; return tab.get(c,(None,None,None)) if c and c[0]==r else (None,None,None)
def HT(D): n[0]+=1; roots[n[0]]=D; return n[0]
def ok(hd): return isinstance(hd,tuple) and len(hd)==3
def th(hd): return hd[1][0][0] if hd[0] else 0     # hd=(b,phi,h), phi=(y,[y_j]), y=(t,good)
def opens(hd,p,pa,d): return ok(hd) and pa==hd[2] and roots[hd[2]][p]==d and d[0]==rk(th(hd))
def Bad(y): return y[0]>=1 and not y[1]
def Bads(hd): return Bad(hd[1][0]) if hd[0] else (not hd[1][0][1] and all(z[1] for z in hd[1][1]))
def N(g): return {g,TY,HD}|set(OPS.get(g,()))
def acc(hd,pi): return ok(hd) and ((hd[1][0],hd[2],pi) in Vok if hd[0] else (hd,pi) in Cok)
def rule(k,y,g,a):
    if g==SEC: return a[SEC]==1 and Sec(k,y,a[HD],a[TY],a[NU])
    if g==A1: return a[A1]==acc(a[HD],a[PI])
    if g==AO: return a[AO]==a[A1]==1
    return True
def Con(k,y,g,X):
    if not rule(k,y,g,{p:X[p][0] for p in X}): return False
    return X[TY][0]=='R' or all(opens(X[HD][0],p,X[p][1],X[p][2]) for p in {g}|set(OPS.get(g,())))
def Viol(k,hd,nu):
    if not ok(hd) or not isinstance(nu,tuple) or len(nu)!=2: return False
    i=rk(th(hd)); g,pr=nu; pr=dict(pr)
    if i>L or i>=k or set(pr)!=N(g) or not all(opens(hd,p,*pr[p]) for p in pr): return False
    return not Con(i,hd[1][0],g,{p:dec(k,i,pr[p][1]) for p in pr})
def Sec(k,y,hd,ty,nu):
    if not ok(hd) or not Bads(hd): return False
    return rk(th(hd))<rk(y[0]) and Viol(k,hd,nu) if ty=='R' else sub(th(hd),mn(y[0]))
def stages(i,Y0):
    Y=[Y0]
    for s in range(i):
        hd=Y[s][HD][0]; r=rk(th(hd)) if ok(hd) else L+1
        Y.append({p:dec(i,r,Y[s][p][2]) if r<i else (None,None,None) for p in range(T)})
    return Y
def leaf(i,Y,g):
    o=[]
    for s in range(i):
        hd=Y[s][HD][0]; nu=None
        if ok(hd) and rk(th(hd))<i:
            for g2 in ([g] if CTRL=='noG' else [g]+U0+U2):
                if not Con(rk(th(hd)),hd[1][0],g2,{p:Y[s+1][p] for p in N(g2)}): nu=(g2,tuple((p,Y[s][p][1:]) for p in sorted(N(g2)))); break
        o.append(nu)
    return o
def jn(i,Y,a,b): return [x if Viol(i,Y[s][HD][0],x) else z for s,(x,z) in enumerate(zip(a,b))]
ST={}
def out(i,y,Y,nus):
    for s in range(i):
        hd=Y[s][HD][0]
        if not ok(hd) or rk(th(hd))>=i: src,ty,nu,c=Y[s],'N',None,'nest'
        elif Viol(i,hd,nus[s]): src,ty,nu,c=Y[s],'R',nus[s],'rec'
        elif Y[s+1][TY][0]=='R': src,ty,nu,c=Y[s+1],'R',Y[s+1][NU][0],'carry'
        else: continue
        ST[c,s]=ST.get((c,s),0)+1; o=dict(src)
        for p,v in ((TY,ty),(NU,nu),(SEC,int(Sec(i,y,src[HD][0],ty,nu)))): o[p]=(v,)+src[p][1:]
        return o
    return {p:(None,None,None) for p in range(T)}
def Y0of(o): hd,pi=o; W={HD:hd,PI:pi,A1:True,AO:1}; return {p:(W.get(p),hd[2],roots[hd[2]][p]) for p in range(T)}
def reg(y,D): h=HT(D); n[0]+=1; Vok.add((y,h,n[0])); hd=(1,(y,()),h); HDS.append((hd,n[0])); return hd,n[0]
NUS=[None]
def step(y,ch,hostile):
    phi=(y,tuple(c[0][1][0] for c in ch)); so=((0,phi,HT([(L+1,random.random()) for _ in range(T)])),0); Cok.add(so)
    J=next((c for c in ch if not c[0][1][0][1]),so); i=rk(y[0]); Y=stages(i,Y0of(J)); lv=[leaf(i,Y,g) for g in range(T)]
    NUS.extend(x for l in lv for x in l if x); bad=0
    if Bad(y):
        for g in range(T):     # local consistency under arbitrary siblings
            for _ in range(hostile):
                a=lv[g]
                for _ in range(3):
                    sb=[random.choice(NUS) for _ in range(i)]; a=jn(i,Y,a,sb) if random.random()<.5 else jn(i,Y,sb,a)
                o=out(i,y,Y,a); X={p:tab[pack(i,o[p])] for p in N(g)}; ST['loc']=ST.get('loc',0)+1; bad+=not Con(i,y,g,X)
    while len(lv)>1: lv=[jn(i,Y,lv[2*j],lv[2*j+1]) for j in range(len(lv)//2)]
    o=out(i,y,Y,lv[0]); return reg(y,[pack(i,o[p]) for p in range(T)]),bad
FORG=set()
def forge(y):  # accepted by the table, array = mutated wrap of existing objects
    i=rk(y[0]); o=Y0of(random.choice(HDS)) if HDS else {p:(None,None,None) for p in range(T)}
    for p,v in ((TY,random.choice('NNR')),(NU,random.choice(NUS)),(SEC,1)): o[p]=(v,)+o[p][1:]
    for _ in range(random.randrange(2)): p=random.randrange(T); o[p]=random.choice([(0,)+o[p][1:],(o[p][0],None,None)])
    r=reg(y,[pack(i,o[p]) for p in range(T)]); FORG.add(r[0][2]); return r
def ext(o):
    hd=o[0]
    while True:
        i=rk(th(hd)); X={p:dec(L+1,i,roots[hd[2]][p]) for p in range(T)}
        if not all(Con(i,hd[1][0],g,{p:X[p] for p in N(g)}) for g in range(T)): return 'break',hd
        h2=X[HD][0]
        if X[TY][0]=='R': return 'break',h2
        if not h2[0]: return 'fault',h2
        hd=h2
random.seed(2); fails=0; res={}
for run in range(150):
    HDS.clear(); del NUS[1:]; P=[]
    for it in range(120):
        t=random.randrange(1,1<<L); y=(t,random.random()<.15)
        if random.random()<.12: P.append(forge(y)); continue
        c=[o for o in P if (ll(o[0][1][0][0],t) if CTRL!='noll' else o[0][1][0][0]<t)]; ch=random.sample(c,min(len(c),2))
        o,b=step(y,ch,2); fails+=b; P.append(o)
        if Bad(y):
            k,h=ext(o); good=(k=='fault' and Bads(h) and (h,0) in Cok) or (k=='break' and h[2] in FORG); res[k,good]=res.get((k,good),0)+1
print(CTRL or 'none','local fails',fails,'ext',res,ST)
