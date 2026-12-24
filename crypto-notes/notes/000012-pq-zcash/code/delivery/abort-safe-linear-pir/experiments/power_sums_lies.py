# power sums with self-checking rows and a witness, on unpacked LWE at small size: true sessions, lies, and mutants that drop one rule each
import numpy as np, hashlib, random, collections
p=61441; D=(1<<37)-(1<<12); q=p*D+1; n=256; a=200; Q=4; G=11; b=8*G; rng=np.random.default_rng(1); random.seed(1)
H=lambda *x:hashlib.blake2s(b'|'.join(x),digest_size=16).digest()
data=[rng.bytes(40) for _ in range(a)]; lv=[[H(b'L',i.to_bytes(2,'big'),data[i]) if i<a else H(b'E') for i in range(256)]]
while len(lv[-1])>1: lv.append([H(b'N',lv[-1][2*i],lv[-1][2*i+1]) for i in range(len(lv[-1])//2)])
root=lv[-1][0]
def grp(v): return [(v//p**k)%p for k in range(8)]
def enc(i):
    s=data[i]+b''.join(lv[l][(i>>l)^1] for l in range(8)); v=int.from_bytes(s,'little'); return [ (v>>(127*g))&((1<<127)-1) for g in range(G)]
pad=rng.integers(0,p,(a,b)); X=(np.array([sum((grp(v) for v in enc(i)),[]) for i in range(a)])+pad)%p
def Ver(i,y,mut):
    y=[int(t) for t in (y-pad[i])%p]
    if mut=='unread': y[-1]=0
    v=0; ok=True
    for g in range(G):
        w=sum(y[8*g+k]*p**k for k in range(8))
        if w>>127:
            if mut=='slack': w&=(1<<127)-1
            else: ok=False; w=0
        v|=w<<(127*g)
    if v>>1344: ok=False; v&=(1<<1344)-1
    s=v.to_bytes(168,'little'); h=H(b'L',i.to_bytes(2,'big'),s[:40])
    for l in range(8):
        t=s[40+16*l:56+16*l]; h=H(b'N',t,h) if (i>>l)&1 else H(b'N',h,t)
    return ok and h==root, s[:40]
al=np.arange(1,a+Q+1); pw=lambda e:np.array([pow(int(x),e,p) for x in al]); PW=np.array([pw(e) for e in range(Q+20)])
cen=lambda M:(M+p//2)%p-p//2
def tau(Xm,u,m): return np.array([((PW[j,:a]*u%p)@Xm)%p for j in range(m)])
A=np.array([[random.randrange(q) for _ in range(n)] for _ in range(a)],dtype=np.int64); Al=A&((1<<27)-1); Ah=A>>27
def mulA(M): return ((M@Ah).astype(object)*(1<<27)+(M@Al).astype(object))%q
ex=lambda Xm:cen(np.concatenate([(Xm.T*PW[j,:a])%p for j in range(Q)]))
M0=ex(X); H0=mulA(M0)
def inv(V):
    m=len(V); W=[list(map(int,V[i]))+[int(i==j) for j in range(m)] for i in range(m)]
    for c in range(m):
        r=next(r for r in range(c,m) if W[r][c]); W[c],W[r]=W[r],W[c]; t=pow(W[c][c],-1,p); W[c]=[x*t%p for x in W[c]]
        for r in range(m):
            if r!=c and W[r][c]: t=W[r][c]; W[r]=[(x-t*y)%p for x,y in zip(W[r],W[c])]
    return np.array([w[m:] for w in W])
NAMED=7; Dv=rng.integers(1,p,b); X2=X.copy(); X2[NAMED]=(X2[NAMED]+Dv)%p; M2=ex(X2); H2=mulA(M2); mx=[0]
def ses(needs,J=5,lie=None,mut=None,nw=1):
    rows=sorted(set(needs)); s=np.rint(rng.normal(0,6.4,n)).astype(np.int64); e=np.rint(rng.normal(0,6.4,a)).astype(np.int64)
    v=((Ah@s).astype(object)*(1<<27)+(Al@s).astype(object)+e.astype(object))%q
    r=np.array([(-(x//D))%p for x in v]); lo=np.array([(((x%D)<<26)//D*2+1)*D>>27 for x in v],dtype=np.int64)
    rp=[rng.integers(1,p,a) for _ in range(nw)]; mu=[rng.integers(0,p,J) for _ in range(nw)]
    M,Hm=(M2,H2) if lie in('t0r','t0all','t0two','t0rd') else (M0,H0)
    w=(M@lo).astype(object)%q; z=None
    if lie in('named','early'):
        z=np.zeros(a,dtype=np.int64)
        if lie=='named': z[NAMED]=1
        else:
            S=[NAMED]+list(range(a-J,a))
            for i in S:
                d=1
                for k in S:
                    if k!=i: d=d*(int(al[i])-int(al[k]))%p
                z[i]=pow(d*int(rp[0][i] if mut=='early' else rng.integers(1,p)),-1,p)
        zc=cen(z); Hm=Hm.copy(); Hm[0]=(Hm[0]+mulA(zc[None,:])[0])%q; w[0]=(w[0]+int(zc@lo))%q
    if lie and lie[:3]=='off': w[3]=(w[3]+int(float(lie[3:])*D))%q
    if lie=='masks': Hm=Hm.copy(); Hm[5]=np.array([random.randrange(q) for _ in range(n)],dtype=object)
    Hr=((Hm+(1<<23))>>24).astype(np.int64); t=np.array([(x//D)%p for x in w]); l2=[(x%D)*4//D for x in w]
    f=np.zeros(a,dtype=np.int64); f[rows]=1; vs=[(m@PW[:J,:a]%p)*x%p if J else 0*x for m,x in zip(mu,rp)]
    dl=(f-r-sum(vs))%p
    gm=(t.reshape(Q,b)+tau(X2 if lie in('t0all','t0two','t0rd') else X,dl,Q))%p
    Rp=[tau(X2 if (lie=='t0all' or (lie=='t0two' and k==1)) else X,rp[k],Q+J-1) for k in range(nw)]
    if z is not None: gm[0,0]=(gm[0,0]-(int(z[NAMED])-int(z@dl)))%p
    if lie=='late': gm[1,2]=(gm[1,2]+1)%p
    if lie=='lateR': Rp[0][2,2]=(Rp[0][2,2]+1)%p
    if lie=='swap': gm=(gm+np.outer(PW[:Q,NAMED],(X[9]-X[NAMED])%p))%p
    if lie=='last': gm[:,b-1]=(gm[:,b-1]+PW[:Q,NAMED])%p
    if lie=='code2':
        g=G2; d=np.zeros(b,dtype=np.int64); d[8*g:8*g+8]=np.array(grp(enc(NAMED)[g]+(1<<127)))-np.array(grp(enc(NAMED)[g])); gm=(gm+np.outer(PW[:Q,NAMED],d%p))%p
    if lie=='pad': gm=(gm+np.outer(PW[:Q,a+1],Dv))%p
    x=[((2*l+1)*D//8-(int(h)<<24))%q for l,h in zip(l2,Hr@s)]; o=np.array([((y+D//2)//D)%p for y in x])
    if lie is None: mx[0]=max(mx[0],max(abs((y+D//2)%D-D//2) for y in x)/D)
    R=(gm+o.reshape(Q,b))%p; ok=True
    for k in range(nw):
        if J and not (mut=='W' or (mut=='W2' and k==1)): ok&=H(Rp[k].tobytes())==H(tau(X,rp[k],Q+J-1).tobytes())
        for j in range(Q):
            for e2 in range(J): R[j]=(R[j]+int(mu[k][e2])*Rp[k][j+e2])%p
    pos=rows+list(range(a,a+Q-len(rows))); Y=inv(PW[:Q][:,pos])@R%p; out=[]
    for k,i in enumerate(pos):
        if i<a: u,d=Ver(i,Y[k],mut); ok&=u; out.append(d==data[i])
        elif mut!='pads': ok&=not Y[k].any()
    return 'alarm' if not ok else ('true' if all(out) else 'FALSE')
G2=next(g for g in range(G) if enc(NAMED)[g]+(1<<127)<p**8)
C=collections.Counter; oth=lambda k:random.sample(range(10,a-20),k)
print('true',C(ses(oth(k%5)+(oth(1)*2 if k%5<3 and k%2 else []),J) for J in (1,5,16) for k in range(40)),'two witnesses',C(ses(oth(3),5,nw=2) for _ in range(20)),'residual',round(mx[0],3))
pair=lambda N=20,**k:(dict(C(ses([NAMED]+oth(2),**k) for _ in range(N))),dict(C(ses(oth(3),**k) for _ in range(N))))
tot=C()
for l in ('t0r','t0rd','t0all','named','early','late','lateR','swap','last','code2','pad','masks','off.3','off.45','off.5','off1'):
    x=pair(lie=l); tot.update(x[0]); tot.update(x[1]); print('lie',l,'asked / not',x)
print('total',tot)
print('MUT J=0 named',pair(lie='named',J=0)); print('MUT last symbol unread',pair(lie='last',mut='unread')); print('MUT slack',pair(lie='code2',mut='slack'))
print('MUT pads, 2 / 3 needs',C(ses(oth(2),lie='pad',mut='pads') for _ in range(20)),C(ses(oth(3),lie='pad',mut='pads') for _ in range(20)))
print('MUT lying W',pair(lie='t0all',mut='W')); print('MUT r early',pair(lie='early',mut='early'))
print('one of two lying: R2 false',pair(lie='t0two',mut='W2',nw=2),'r_1 early, r_2 late',pair(lie='early',mut='early',nw=2)); print('both lying',pair(lie='t0all',mut='W',nw=2))
