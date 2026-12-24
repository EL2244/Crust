# Scaled model of a node proof, every message from the front to the end check, for the four shapes.
from field import *
def run(kind,seed,edge,brk=None):
    R.seed(seed);EDGE[0]=edge
    pool=kind=='pool';wide=kind in('big','mid');jb=6
    b,k0b,Rr,lev,k,r,mu,mp={'pool':(6,4,13,[3],28,5,4,6),'seal':(4,4,13,[2],12,3,4,5),'big':(6,5,27,[2,2],6,3,2,4),'mid':(6,5,27,[2],20,4,4,5)}[kind]
    m0=b+jb-k0b;k0=k<<sum(lev);lo=jb-k0b;zone=32 if pool else 0;us=zone;J=len(lev)
    ok=lambda u,j:(j>>lo)<Rr and (u<<lo|j&((1<<lo)-1))<k0
    ng=128 if wide else 1024
    # bit rows: gate g: out bit = (xor)(xor); words 0..7 free, 8..15 outputs
    A=[[] for _ in range(ng)];Bm=[[] for _ in range(ng)];C=[[] for _ in range(ng)]
    gs=[g for g in range(ng) if not wide or (g>>3&7)<6];R.shuffle(gs)
    for n,g in enumerate(gs[:90]):
        A[g]=[(R.randrange(16),R.randrange(8)) for _ in range(2)];Bm[g]=[(R.randrange(16),R.randrange(8)) for _ in range(2)];C[g]=[(n%16,8+n//16),(R.randrange(16),R.randrange(8))]
    W=[[rK() if ok(u,j) else 0 for j in range(64)] for u in range(1<<b)]
    bit=lambda u,l:xs(W[u][j]>>i&1 for i,j in l) if u>=zone else 0
    for u in range(zone,1<<b):
        for g in gs[:90]:
            if bit(u,A[g])&bit(u,Bm[g])^bit(u,C[g]):i,j=C[g][0];W[u][j]^=1<<i
    W[us][40]=1;x=W[us][40:48];G=[rF() for _ in range(k0)]+[0]*((1<<m0)-k0)
    nr=1<<b;Ms={};w={}
    for s in [0,1,2,3,8]+list(range(16,32)):
        Ms[s]=[[((R.randrange(zone,1<<b),R.randrange(64)),rF()) for _ in range(2)] for _ in range(nr)];w[s]=[xs(m(c,W[u][j]) for (u,j),c in row) for row in Ms[s]]
    for s,t in((2,[m(a,c) for a,c in zip(w[0],w[1])]),(3,[0]*nr),(8,[xs(m(w[16+i][q],w[24+i][q]) for i in range(8)) for q in range(nr)])):
        for q in range(nr):Ms[s][q].append(((us,40),w[s][q]^t[q]));w[s][q]=t[q]
    if brk=='bit':i,j=C[gs[0]][0];W[us+1][j]^=1<<i
    if brk=='pub':x[3]^=1
    rr=[m(fr(2,e),inv(1^fr(2,e))) for e in range(6)];vp=[inv(t) for t in eq(rr[3:6])]
    rho=coin();rr+=[fr(rho,e) for e in range(b)];eta=fr(rho,b);e2=m(eta,eta)
    Gf=[0]*(1<<m0);nx=[60]
    def pad(val,fac,sc=1):
        if not pool:return val
        p=nx[0];nx[0]+=1;Gf[p]^=fac;return val^m(sc,G[p])
    def eqr(T,rs,c):
        ys=[]
        for e,re in enumerate(rs):
            E=eq(rs[e+1:]);h0=h2=hv=0
            for wt,a,bb,cc in T:
                s0=s1=s2=0
                for q,t in enumerate(E):
                    s0^=m(t,m(a[2*q],bb[2*q])^cc[2*q]);s1^=m(t,m(a[2*q+1],bb[2*q+1])^cc[2*q+1]);s2^=m(t,m(a[2*q]^a[2*q+1],bb[2*q]^bb[2*q+1]))
                h0^=m(wt,s0);hv^=m(wt,s1);h2^=m(wt,s2)
            y=coin();f1,f2=re^y,re^m(y,y);c^=m(f1,pad(h0^hv^h2,f1))^m(f2,pad(h2,f2));ys.append(y)
            T=[(wt,fb(a,0,y),fb(bb,0,y),fb(cc,0,y)) for wt,a,bb,cc in T]
        return T,ys,c
    def sr(ps,bt,c,bar=lambda c:False,pd=False):
        h0,h2=sumh(ps,bt);y=coin(bar)
        if pd:
            Gf[:]=[m(y,t) for t in Gf];h0=pad(h0,1);h2=pad(h2,y^m(y,y))
        return [(fb(a,bt,y),fb(bb,bt,y)) for a,bb in ps],y,h0^m(y,c^h2)^m(m(y,y),h2)
    sh=0 if wide else 3;N_=1<<(b+3+sh)
    l1=(eta,)+tuple([w[s][y>>(3+sh)] for y in range(N_)] for s in(0,1,2))
    l2=(e2,[m(vp[y>>sh&7],w[16+(y>>sh&7)][y>>(3+sh)]) for y in range(N_)],[w[24+(y>>sh&7)][y>>(3+sh)] for y in range(N_)],[0 if y>>sh&7 else m(vp[0],w[8][y>>(3+sh)]) for y in range(N_)])
    bt=[[[bit(u,X[g]) for g in range(ng)] for u in range(1<<b)] for X in(A,Bm,C)]
    if not wide:
        E=eq(rr);l0=lambda L:[[xs(L[i] for i in range(16) if t[y>>6][64*i+(y&63)]) for y in range(N_)] for t in bt]
        pts=[om(16+i) for i in range(15)];vals=[]
        for p in pts:
            a,bb,cc=l0(Lp(4,p));vals.append(m(inv(sg(4,p)),xs(m(E[y],m(a[y],bb[y])^cc[y]) for y in range(N_))))
        Rc=mono(vals,pts);z=coin(lambda c:sg(4,c)==0);c=0
        for i in range(15):f=m(sg(4,z),pw(z,i));c^=m(f,pad(Rc[i],f))
        T,ys,c=eqr([(1,*l0(Lg(4,z))),l1,l2],rr,c);lam1=0
        if pool:
            g=G[nx[0]+2:nx[0]+8];h1=xs(m(T[l][0],m(T[l][1][0],g[2*l+1])^m(T[l][2][0],g[2*l])) for l in range(3));h2=xs(m(T[l][0],m(g[2*l],g[2*l+1])) for l in range(3))
            lam1=coin();c^=m(lam1,pad(h1,lam1))^m(pw(lam1,2),pad(h2,pw(lam1,2)))
        al=coin();ap=[pw(al,e) for e in(1,2,3,4,6,7)];sv=[pad(T[n//2][1+n%2][0],m(lam1,ap[n]),lam1) for n in range(6)]
        c^=xs(m(T[l][0],m(sv[2*l],sv[2*l+1])) for l in range(3))^ip(ap,sv);ep=1
        L=Lg(4,z);ej=eq(ys[:6]);rv=[m(L[g>>6],ej[g&63]) for g in range(ng)];bu=[t if u>=zone else 0 for u,t in enumerate(eq(ys[6:]))]
    else:
        rt8=next(t for t in range(2,65536) if pw(t,8)^pw(t,4)^pw(t,3)^t^1==0);em=lambda v:xs(pw(rt8,i) for i in range(8) if v>>i&1)
        ph=[em(v) for v in(2,16,77,94)];ps_=[em(v) for v in(147,138,218,126)]
        th=coin();ka=[coin(K=True) for _ in range(8)];ti=[fr(th,i) for i in range(7)];e0=eq(ti[:3]);en=eq(ti[3:5]);ed=eq(ti[5:7]);ek=[eq([fr(q,i) for i in range(4)]) for q in ka]
        def Om(d,e,g):  # e=(u0,u5); g: 0-1 power,2,3-5 n,6
            n=g>>3&7
            if n>=6:return 0
            zz=(g>>2&1)|(e&1)<<1|(g>>6)<<2|(e>>1)<<3;f=lambda n:m(e0[n],ek[n][zz])
            return m(m(pw(2,g&3),ed[d]),f(n)^f(6)^m(pw(2,5-n),f(7)))
        T,ys,cp=eqr([l1,l2],rr[3:],0);ys=ys[:3]+ys
        uu=lambda d,n,e:(e&1)|(d&1)<<1|n<<2|(d>>1)<<4|(e>>1)<<5
        tb=[[[xs(ph[n] for n in range(4) if t[uu(d,n,q>>7)][q&127]) for q in range(512)] for d in range(4)] for t in bt]
        O=[[Om(d,q>>7,q&127) for q in range(512)] for d in range(4)];cj=[xs(m(ps_[n],fr(en[n],j)) for n in range(4)) for j in range(8)]
        vj=[m(cj[j],xs(m(fr(O[d][q],j),m(tb[0][d][q],tb[1][d][q])^tb[2][d][q]) for d in range(4) for q in range(512))) for j in range(7)]
        vj.append(xs(fr(vj[j],7-j) for j in range(7)));ga=coin()
        Og=[[xs(m(m(pw(ga,j),cj[j]),fr(t,j)) for j in range(8)) for t in row] for row in O]
        at=lambda L:[[ip(L,[t[d][q] for d in range(4)]) for q in range(512)] for t in tb+[Og]]
        ev=lambda t:xs(m(m(a,bb)^cc,o) for a,bb,cc,o in zip(*t))
        h=interX([ev(at(Lp(2,om(p)))) for p in range(16)]);assert not any(h[10:]);h[3]=xs(m(pw(ga,j),vj[j]) for j in range(8))
        z=coin(lambda c:sg(2,c)==0);c=hat(h,z);L=Lg(2,z);t=at(L);yp=[0]*9
        for v in range(8,-1,-1):
            h0,_,h2,h3=mono([ev([fb(q,v,p) for q in t]) for p in range(4)],[0,1,2,3]);y=coin();yp[v]=y;c=h0^m(y,c^h2^h3)^m(pw(y,2),h2)^m(pw(y,3),h3);t=[fb(q,v,y) for q in t]
        if m(m(t[0][0],t[1][0])^t[2][0],xs(m(L[d],ip(eq(yp),Og[d])) for d in range(4)))!=c:return 'front'
        al=coin();ep=pw(al,9);ap=[pw(al,e) for e in(1,2,3,4,6,7)];sv=[t[0][0],t[1][0],T[0][1][0],T[0][2][0],T[1][1][0],T[1][2][0]]
        c=t[2][0]^m(ep,cp^m(eta,m(sv[2],sv[3]))^m(e2,m(sv[4],sv[5])))^ip(ap,sv);rv=eq(yp[:7]);ee=eq(yp[7:]);bu=[0]*64
        for d in range(4):
            for n in range(4):
                for e in range(4):bu[uu(d,n,e)]=pr([ee[e],ph[n],L[d]])
    c^=m(pw(al,8),ip(eq(ys[:3]),x));N=[[0]*64 for _ in range(16)]
    for X,f in((A,al),(Bm,pw(al,2)),(C,1)):
        for g in range(ng):
            for i,j in X[g]:N[i][j]^=m(f,rv[g])
    ei=eq(ys[3:6]);ss={0:pw(al,3),1:pw(al,4),2:m(eta,ep),3:pw(al,5),8:pr([e2,ep,ei[0],vp[0]])}
    for i in range(8):ss[16+i]=pr([pw(al,6),ei[i],vp[i]]);ss[24+i]=m(pw(al,7),ei[i])
    Ga=[[0]*64 for _ in W]
    for s in Ms:
        for t,row in zip(eq(ys[6:]),Ms[s]):
            for (u,j),cf in row:Ga[u][j]^=pr([t,ss[s],cf])
    for i,t in enumerate(eq(ys[:3])):Ga[us][40+i]^=m(pw(al,8),t)
    ps=[(N[i],[xs(bu[u] for u in range(zone,1<<b) if W[u][j]>>i&1) for j in range(64)]) for i in range(16)];ll=[]
    for e in range(6):ps,y,c=sr(ps,0,c,pd=True);ll.append(y)
    el=eq(ll);tt=[[m(t,q) for q in el] for t in bu];G2=0
    if pool:
        mm=eq(ys[6:9]);h1=xs(m(ps[i][0][0],xs(m(mm[u-4],el[j]) for u in range(4,12) for j in range(64) if W[u][j]>>i&1)) for i in range(16))^W[12][40]
        G2=coin();c^=m(G2,pad(h1,G2))
        for u in range(4,12):tt[u]=[pr([G2,mm[u-4],q]) for q in el]
    sp=[xs(tt[u][j] for u in range(1<<b) for j in range(64) if W[u][j]>>i&1) for i in range(16)];s1,s2=coin(),coin();sn=[s1]*8+[s2]*8
    c^=xs(m(sp[i],ip(el,N[i])) for i in range(16))^xs(m(fr(sn[n],n),xs(m(1<<i,fr(sp[i],n)) for i in range(16))) for n in range(16))
    pl=pr(ll);sf=[fr(sn[n],n) for n in range(16)];Wt=[0]*(64<<b);f=[0]*(64<<b)
    for u in range(1<<b):
        for j in range(64):
            t=tt[u][j];a=0
            for n in range(16):a^=m(sf[n],t);t=m(t,t)
            q=(j>>lo)|(u<<lo|j&((1<<lo)-1))<<k0b;Wt[q]=a^m(pl,Ga[u][j])^(G2 if(u,j)==(12,40) else 0);f[q]=W[u][j]
    U=[f[i::1<<k0b] for i in range(1<<k0b)];ps=[(Wt,f)];vt=[];oo=[];AD=[]
    for e in range(k0b):ps,y,c=sr(ps,0,c,pd=True);vt.append(y)
    th0=vt[:]
    Wt,f=ps[0];l3=0
    if pool:
        h0,h2=ip(Gf,f),ip(Wt,G);l3=coin();c=h0^m(l3,c)^m(pw(l3,2),h2);f=[a^m(l3,g) for a,g in zip(f,G)];Wt=[m(l3,a)^g for a,g in zip(Wt,Gf)]
    z0=lambda c:c==0;pt=lambda t,d:[om(j<<d|R.choice([0,(1<<d)-1,R.randrange(1<<d)])) for j in range(t)]
    for l in range(J):
        ka=lev[l];U2=[f[i::1<<ka] for i in range(1<<ka)];add=[]
        if l+1<J:ze=coin();add.append((hat(f,ze),ze))
        else:
            rows=[[q>>16*e&M for q in t] for t in U2 for e in range(3)];xi=[coin(K=True) for _ in range(r+1)];aa=[coin(K=True) for _ in range(r+1)];wd=len(rows)
            zi=lambda i:[m(a,pw(q,i)) for a,q in zip(xi,aa)]
            g=interX([xs(m(hat(zi(i),om(p)),hat(rows[i],om(p))) for i in range(wd)) for p in range(1<<mp)])
            if any(g[k+r:]) or max(g)>M:return 'g'
        ga=coin()
        for p in pt(3,7):add.append((ip(eq(vt),[hat(t,p) for t in U])^(m(l3,hat(G,p)) if l==0 else 0),p))
        for n,(v,p) in enumerate(add):
            c^=m(pw(ga,n+1),v);AD.append((pw(ga,n+1),p,len(oo)));Wt=[a^m(pw(ga,n+1),q) for a,q in zip(Wt,Xv(len(Wt).bit_length()-1,p))]
        ps=[(Wt,f)];vt=[]
        for e in range(ka):ps,y,c=sr(ps,0,c,z0);vt.append(y)
        Wt,f=ps[0];U=U2;oo+=vt
    lm=mu.bit_length()-1;tp=[];fJ=f
    for e in range(lm):ps,y,c=sr(ps,0,c,lambda c:c<2);tp.append(y)
    Wt,h=ps[0];assert not any(h[k//mu:]);ze=coin(lambda c:c>>32==0);z2=m(ze,ze)
    def ee_(V,p):
        t=m(V,pr(inv(1^q)^sg(e,p) for e,q in enumerate(tp)));s=solve([[q>>16*e&M for q in(1,ze,z2)] for e in range(3)],[t>>16*e&M for e in range(3)]);Yj=sg(lm,p);return s[0]^m(s[1],Yj)^m(s[2],m(Yj,Yj))
    g2=interX([ee_(hat(fJ,om(p)),om(p)) for p in range(2<<mp)])
    if any(g2[k+3*mu-1:]) or max(g2)>M:return 'g2'
    g2=g2[:1<<mp]
    if m(pr(1^q for q in tp),hat(g2[mu-1::mu],ze))!=hat(h,ze):return 'coefficient'
    ga=coin();P_=pt(3,6);lw=(wd-1).bit_length();col=[[hat(t,p) for t in rows]+[0]*((1<<lw)-wd) for p in P_]
    for j,p in enumerate(P_):c^=pr([pw(ga,j+1),Y,ee_(ip(eq(vt),[col[j][3*i]|col[j][3*i+1]<<16|col[j][3*i+2]<<32 for i in range(wd//3)]),p)])
    ps=[([m(pw(ga,j+1),hat(zi(i),p)) for i in range(1<<lw)],col[j]) for j,p in enumerate(P_)];v1=[]
    for e in range(lw):ps,y,c=sr(ps,0,c,z0);v1.append(y)
    Pi=pr(v1);Cp=[m(a,ip(eq(v1),[pw(q,i) for i in range(1<<lw)])) for a,q in zip(xi,aa)]+[0]*(1<<mp);n2=1<<(mp-lm);ex=lambda t:t+[0]*(n2-len(t))
    inner=lambda j,p:[xs(m(X,m(Pi,g[q*mu+a]^m(Y,g2[q*mu+a]))^m(Cp[q*mu+a],ip(eq(v1),col[j]))) for a,X in enumerate(Xv(lm,p))) for q in range(n2)]
    ps=[([m(Pi,t) for t in ex(h)],ex(Wt))]+[([m(pw(ga,j+1),t) for t in Xv(mp-lm,sg(lm,p))],inner(j,p)) for j,p in enumerate(P_)];v2=[]
    for e in range(mp-lm):ps,y,c=sr(ps,0,c,z0);v2.append(y)
    oo+=tp+v2;Eo=eq(oo[:m0]);E0=eq(th0);wq=lambda u,j:m(E0[j>>lo],Eo[u<<lo|j&((1<<lo)-1)])
    hv2=xs(pr([t,ss[s],cf,wq(u,j)]) for s in Ms for t,row in zip(eq(ys[6:]),Ms[s]) for (u,j),cf in row)
    fw=xs(m(wq(u,j),xs(fr(m(sn[n],tt[u][j]),n) for n in range(16))) for u in range(1<<b) for j in range(64))^m(pl,hv2^xs(pr([pw(al,8),t,wq(us,40+i)]) for i,t in enumerate(eq(ys[:3]))))^m(G2,wq(12,40))
    if pool:fw=m(l3,fw)^ip(Eo,Gf)
    fw^=xs(m(la,pr(1^y^m(y,sg(e,p)) for e,y in enumerate(oo[st_:m0]))) for la,p,st_ in AD);fw=m(fw,pr(1^y for y in oo[m0:]))
    E=eq(v2);end=pr([Pi,ip(E,h),fw])^xs(pr([pw(ga,j+1),ip(E,Xv(mp-lm,sg(lm,p))),ip(E,inner(j,p))]) for j,p in enumerate(P_))
    return 'ok' if end==c else 'end'
for kd,st in(('seal',16),('pool',6),('big',6),('mid',6)):
    print(kd,'valid tables',dict(collections.Counter(run(kd,s,[0,.4,.9][s%3]) for s in range(6))),'; fails at: public word changed',run(kd,5,0,'pub'),', bit row broken',run(kd,9,0,'bit'),flush=True)
    forced(kd,lambda s:run(kd,s,0),st)
