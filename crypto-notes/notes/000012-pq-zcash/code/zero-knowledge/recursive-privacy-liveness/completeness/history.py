# Scaled model of the history proof, every message, and of the fold of claims.
from field import *
# scaled: word 16 bits, symbol 8 bits (3 low z bits), o lines bits, m in 4 bits, 4 calls, state 5x5x16, 2 layers, positions p<16 (8 over K, 8 bit rows)
def run(seed,edge,badmask=False,used=None,junk=0,d0=5,brk=0):
    R.seed(seed);EDGE[0]=edge;o=4;NL=2;nl=1<<o
    used=used or R.choice([1,2,4,5,8,16]);r_=max(t for t in range(3) if used<=nl>>t)
    Lm=[[[R.sample(range(400),3) for z in range(16)] for y in range(5)] for x in range(5)];RC=[rK() for _ in range(NL)]
    ix=lambda x,y,z:(x+5*y)*16+z
    def lin(S):return [[[xs(S[t] for t in Lm[x][y][z]) for z in range(16)] for y in range(5)] for x in range(5)]
    def rnd(S,l):
        b=lin(S);T=[0]*400
        for x in range(5):
            for y in range(5):
                for z in range(16):T[ix(x,y,z)]=b[x][y][z]^m(b[(x+1)%5][y][z]^1,b[(x+2)%5][y][z])^(RC[l]>>z&1 if x==y==0 else 0)
        return T
    lanes=[[0,1],[2,0],[1,2],[]];W=[[0]*16 for _ in range(nl)];S={};hist=rK()
    wd=lambda v,a:xs(m(1<<z,v[16*a+z]) for z in range(16))
    for i in range(nl):
        live=i<used-1
        if live:W[i][:4]=[rK() for _ in range(4)];W[i][9]=rK();W[i][7]=rK()
        if i:W[i][8]=W[i-1][7]
        if junk and i==nl-1:W[i][2]=rK()|1
        for c in range(4):
            s=[0]*400
            for a,w_ in enumerate(lanes[c]):s[16*a:16*a+16]=[W[i][w_]>>z&1 for z in range(16)]
            S[0,i,c]=s
            for l in range(NL):S[l+1,i,c]=rnd(S[l,i,c],l)
        if live:W[i][4]=wd(S[NL,i,0],0);W[i][5]=wd(S[NL,i,0],1);W[i][6]=wd(S[NL,i,1],0)^hist;W[i][11]=wd(S[NL,i,1],1);W[i][10]=W[i][0]&W[i][1]
    pub=xs(w[9] for w in W)^(brk==1);W[0][10]^=(brk==2);W[1][8]^=(brk==3)
    ze=coin(lambda c:c<2);n=o+4;r=[fr(ze,b) for b in range(n)];wj=[1,0,0,0,m(Y,fr(ze,n))];rz=[m(fr(2,e),inv(1^fr(2,e))) for e in range(4)];Ei=eq(r[:o])
    # forms on (z,p): dict word->'K' weight or bit; comps j=0 and j=4
    def forms(z,p):
        A={};Bf={};C={};C1={};C2={};k=0;Kw=lambda d,a,f:[d.__setitem__((a,t),d.get((a,t),0)^m(f,1<<t)) for t in range(16)]
        if p==0:A[3,0]=1;Kw(Bf,4,1);Kw(Bf,5,wj[4])
        if p==1:A[3,1]=1;A[3,2]=1;Kw(Bf,6,1);Kw(Bf,11,wj[4]);k=hist
        if p==3:Kw(C,7,wj[4]);Kw(C1,8,wj[4])
        if p==7:Kw(C2,9,1)
        if p==9:A[0,z]=1;Bf[1,z]=1;C[10,z]=1
        return A,Bf,C,C1,C2,k
    F=[forms(q&15,q>>4) for q in range(256)];ev=lambda d,i:xs(c for (a,t),c in d.items() if W[i][a]>>t&1)
    Oo=lambda i,p:wd(S[NL,i,p&3],0)^m(wj[4],wd(S[NL,i,p&3],1)) if p<4 else 0
    T=[[ev(F[q>>o][t],q%nl) for q in range(256*nl)] for t in range(5)]
    T[1]=[v^F[q>>o][5]^Oo(q%nl,q>>o+4) for q,v in enumerate(T[1])]
    t1=[m(Ei[i-1],inv(Ei[i])) if i else 0 for i in range(nl)];t2=[inv(t) for t in Ei];T+=[t1*256,t2*256]
    v=m(eq(r[o:])[7],pub)
    def eqrs(T,rs,fn,v):
        ys=[]
        for e,re in enumerate(rs):
            E=eq(rs[e+1:]);h=mono([ip(E,fn([fb(t,0,p) for t in T])) for p in(0,1,2)],[0,1,2]);y=coin();v^=m(y^re,h[1])^m(m(y,y)^re,h[2]);ys.append(y);T=[fb(t,0,y) for t in T]
        return T,ys,v
    T,ys,v=eqrs(T,r[:o]+rz+r[o:],lambda t:[m(a,b)^c^m(d,f)^m(e,g) for a,b,c,d,e,f,g in zip(*t)],v)
    a,b=T[0][0],T[1][0];ga=coin();g2=m(ga,ga);v^=m(a,b)^m(ga,a)^m(g2,b);u=[0]*256;E=eq(ys[o:]);yi=ys[:o]
    for q in range(256):
        for t,f in enumerate((ga,g2,1,ip(eq(yi),t1),ip(eq(yi),t2))):
            for (a_,z),c in F[q][t].items():u[16*a_+z]^=pr([E[q],f,c])
        v^=pr([E[q],g2,F[q][5]])
    f0=m(g2,eq(ys[o+6:])[0]);U=[m(f0,1<<z) for z in range(16)]+[pr([f0,wj[4],1<<z]) for z in range(16)]+[0]*368;pt=ys[o+4:o+6]+yi
    lam=[xs(u[q] for q in range(256) if W[i][q>>4]>>(q&15)&1) for i in range(nl)]
    for l in range(NL-1,-1,-1):
        T=[[S[l,q>>2,q&3][t] for q in range(4*nl)] for t in range(400)]+[[lam[q>>2] for q in range(4*nl)]]
        T,pt,v=eqrs(T,pt,lambda t:[ip(U,rnd(c[:400],l))^c[400] for c in zip(*t)],v)
        b=lin([t[0] for t in T[:400]]);fl=lambda g:[[g(x,q>>4,q&15) if q<80 else 0 for q in range(96)] for x in range(5)]
        bt=fl(lambda x,y,z:b[x][y][z]);Ut=fl(lambda x,y,z:U[ix(x,y,z)]);Rt=fl(lambda x,y,z:RC[l]>>z&1 if x==y==0 else 0);idx=[(q,1) for q in range(96)]
        val=lambda b_,U_,R_:xs(m(U_[x][q],b_[x][q]^m(b_[(x+1)%5][q]^1,b_[(x+2)%5][q])^R_[x][q]) for x in range(5) for q in range(len(b_[0])))
        for rd in range(6):
            nd,aw=([0,1,Y],[1,1,1]) if rd==5 else ([0,1],[1^Y,Y]);k=len(nd);ln=len(bt[0]);sp=(lambda q:(q&1,q>>1)) if rd<4 else (lambda q:(q//3,q%3)) if rd==4 else (lambda q:(q,0))
            Lj=lambda y:[pr(m(y^c,inv(a^c)) for c in nd if c!=a) for a in nd]
            def fo(t,L):
                o_=[0]*(ln//k)
                for q in range(ln):d,s=sp(q);o_[s]^=m(L[d],t[q])
                return o_
            def al(y):L=Lj(y);L2=[m(a,inv(c)) for a,c in zip(L,aw)];return [fo(t,L) for t in bt],[fo(t,L2) for t in Ut],[fo(t,L) for t in Rt]
            d=3*(k-1);h=mono([val(*al(p)) for p in range(d+1)],list(range(d+1)));y=coin()
            v^=xs(m(pw(y,e)^(Y if k==2 else 1^pw(Y,e)),h[e]) for e in range(1,d+1));L=Lj(y);idx=[(sp(q)[1],m(c,L[sp(q)[0]])) for q,c in idx];bt,Ut,Rt=al(y)
        ga=coin();v^=val(bt,Ut,Rt)^xs(m(pw(ga,x+1),bt[x][0]) for x in range(5));U=[0]*400
        for x in range(5):
            for q in range(80):
                for t in Lm[x][q>>4][q&15]:U[t]^=m(pw(ga,x+1),idx[q][1])
    for c,t in enumerate(eq(pt[:2])):
        for a,w_ in enumerate(lanes[c]):
            for z in range(16):u[16*w_+z]^=m(t,U[16*a+z])
    yi=pt[2:];Wt=[xs(t for i,t in enumerate(eq(yi)) if W[i][q>>4]>>(q&15)&1) for q in range(256)];xq=[0]*8
    for bt_ in range(7,-1,-1):
        h0,h2=sumh([(u,Wt)],bt_);y=coin();xq[bt_]=y;v=h0^m(y,v^h2)^m(m(y,y),h2);u=fb(u,bt_,y);Wt=fb(Wt,bt_,y)
    w=Wt[0]
    if v!=m(u[0],w):return 'sum'
    # variables low first: i3,i2,i0,m1,m2,m3 (index) ; z3,m0,i1 (polynomial)
    xi=[yi[3],yi[2],yi[0],xq[5],xq[6],xq[7],xq[3],xq[4],yi[1]]
    if 1 in xi:return 'barred'
    xb=[m(t,inv(1^t)) for t in xi];ec=ten([(1,B[1<<b]) for b in range(3)])
    def bits(J):g=lambda s:J>>s&1;return W[g(0)<<3|g(1)<<2|g(2)|g(8)<<1][g(7)|(J>>3&7)<<1]>>8*g(6)&255
    mo=ten([(1,t) for t in xb]);sc=[xs(mo[J] for J in range(512) if bits(J)>>c&1) for c in range(8)]
    if w!=m(pr(1^t for t in xi),ip(eq(xq[:3]),sc)):return 'w'
    sg_=coin();v=xs(m(fr(sg_,k),xs(m(ec[c],fr(sc[c],k)) for c in range(8))) for k in range(8))
    f=[xs(ec[c] for c in range(8) if bits(J)>>c&1) for J in range(512)];wt=[xs(fr(m(sg_,t),k) for k in range(8)) for t in mo];yb={};LP=[];d=d0
    mu=(4-(1<<r_) if not badmask else 0) if junk<2 else 3
    def cross(n,f,wt,v):
        for _ in range(n):
            h=len(f)//2;h0,h2=ip(f[:h],wt[h:]),ip(f[h:],wt[:h]);y=coin();yb[h.bit_length()-1]=y;v=h0^m(y,v)^m(m(y,y),h2);f=[a^m(y,b) for a,b in zip(f[:h],f[h:])];wt=[m(y,a)^b for a,b in zip(wt[:h],wt[h:])]
        return f,wt,v
    for l,n in enumerate((3,2,2)):
        k=len(f)>>n;po=[f[t*k:t*k+k] for t in range(1<<n)];f,wt,v=cross(n,f,wt,v);nb=k.bit_length()-1;my=ten([(1,yb[nb+t]) for t in range(n)]);add=[]
        if l<2:zp=coin();vz=hat(f,zp)
        ga=coin()
        if l<2:add.append((ga,zp,vz))
        for j in range(4):
            x=R.randrange(1<<d);col=[hat(t,om(j<<d|x&(mu+(1<<d)-4))) for t in po]
            if l==0:
                ws=[col[t]^m(B[8],col[t+1]) for t in range(0,8,2)];col=[]
                for t in ws:u1=t^fr(t,8);col+=[t^m(B[8],u1),u1]
            add.append((pw(ga,j+2),om(j<<d|x),ip(my,col)))
        for la,P_,vv in add:v^=m(la,vv);wt=[a^m(la,b) for a,b in zip(wt,Xv(nb,P_))];LP.append((la,P_,nb))
    ff=f;f,wt,v=cross(2,f,wt,v)
    end=m(ip(ff,ten([(1,yb[0]),(1,yb[1])])),xs(m(fr(sg_,e),pr(fr(xb[b],e)^yb[b] for b in range(9))) for e in range(8))^xs(m(la,pr(sg(b,P_)^yb[b] for b in range(nb))) for la,P_,nb in LP))
    return 'ok' if v==end else 'last'
def fold(seed,edge):
    R.seed(seed);EDGE[0]=edge;Mt=[rF() for _ in range(256)];cl=[]
    for i in range(6):
        fs=[[coin() for _ in range(1<<R.randrange(0,3))] if i%3 else eq([coin() for _ in range(R.randrange(0,3))]) for _ in range(4)]
        w=[pr((f+[0]*4)[q>>2*a&3] for a,f in enumerate(fs)) for q in range(256)];cl.append((fs,w,ip(w,Mt)))
    mu=coin();c=xs(m(pw(mu,i),t[2]) for i,t in enumerate(cl));w=[xs(m(pw(mu,i),t[1][q]) for i,t in enumerate(cl)) for q in range(256)];a=Mt;p=[]
    for e in range(8):h0,h2=sumh([(w,a)],0);y=coin();p.append(y);c=h0^m(y,c^h2)^m(m(y,y),h2);w=fb(w,0,y);a=fb(a,0,y)
    def tw(f,q):n=len(f).bit_length()-1;return m(ip(f,eq(q[:n])),pr(1^t for t in q[n:]))
    return m(xs(m(pw(mu,i),pr(tw(f,p[2*a_:2*a_+2]) for a_,f in enumerate(t[0]))) for i,t in enumerate(cl)),a[0])==c and a[0]==ip(eq(p),Mt)
print('fold',sum(fold(s,[0,.5,.9][s%3]) for s in range(60)),'/60',flush=True)
print('controls: mask 0 on a full valid table:',run(1,0,True,16),'; 5 lines, mask for 4:',run(2,0,True,5),flush=True)
print('valid tables',dict(collections.Counter(run(s,[0,.15,.5][s%3]) for s in range(55))),flush=True)
print('control: junk word on the last dead line, mask not covering it:',[run(s,0,False,2,1) for s in(1,2)],flush=True)
print('same table, mask from last nonzero line:',[run(s,0,False,2,2) for s in(1,2)],flush=True)
print('points past the symbol field (4 strata of 2^7 > 2^8):',[run(s,0,False,16,d0=7) for s in(1,2)],flush=True)
print('valid table, then three invalid ones:',[run(3,0,False,16,brk=k) for k in range(4)],flush=True)
forced('history',lambda s:run(s,0,False,16),30)
