# Usage: SEED RUNS. Toy of the switch in a cap: univariate rounds, padded messages, copied pointers, one inner product. GF(2^16); commitment ideal. The second count of a cheat is '-' where no control is run for it. A tuple is a batch, and a node row is a card.
import random,sys
E=[0]*131072;Lg=[0]*65536;x=1
for i in range(65535):
    E[i]=x;Lg[x]=i;x<<=1
    if x>>16:x^=0x1100B
for i in range(65535,131072):E[i]=E[i-65535]
mu=lambda a,b:E[Lg[a]+Lg[b]] if a and b else 0
iv=lambda a:E[65535-Lg[a]]
def S(it):
    s=0
    for v in it:s^=v
    return s
dot=lambda a,b:S(mu(p,q) for p,q in zip(a,b))
def pw(r,n):
    o=[1]
    for _ in range(n-1):o.append(mu(o[-1],r))
    return o
def lag(r,n):
    o=[]
    for k in range(n):
        a=b=1
        for j in range(n):
            if j!=k:a=mu(a,r^j);b=mu(b,k^j)
        o.append(mu(a,iv(b)))
    return o
def pm(a,b):
    o=[0]*(len(a)+len(b)-1)
    for i,p in enumerate(a):
        for j,q in enumerate(b):o[i+j]^=mu(p,q)
    return o
R=random.Random(int(sys.argv[1]));rk=lambda:R.randrange(1,65536)
DIM=[('free',4),('free',3),('free',4),('pow',5),('lag',5),('lag',4)]   # x5,x2,x1,tau,r2,r1
vec=lambda k,r:pw(r,DIM[k][1]) if DIM[k][0]!='lag' else lag(r,DIM[k][1])
form=lambda t=12:[(rk(),[R.randrange(n) for _,n in DIM]) for _ in range(t)]
def ev(F,X):
    s=0
    for c,ix in F:
        for k,i in enumerate(ix):c=mu(c,X[k][i])
        s^=c
    return s
NG,NN,J,SL=5,4,3,2      # groups, node rows, tuples, slots a node
KAP=[form(3) for _ in range(SL+2)]       # factors of a_c, omega, place bit: fixed by the type
def world():
    T=[[([1]+[rk() for _ in range(n-1)]) if t=='free' else vec(k,rk()) for k,(t,n) in enumerate(DIM)] for _ in range(J)]
    return dict(T=T,Fg=[form() for _ in range(NG)],Ft=[form() for _ in range(J)],lab=[rk() for _ in range(NG)])
def tree(W,shape):
    # shape: parent slot of each row (node,slot) or None for the top; tuple of each node; node 3 = top or dead pad
    par,tup,live=shape;a=[[rk() for _ in range(SL)] for _ in range(NN)];nm=[[rk() for _ in range(SL)] for _ in range(NN)]
    om=[rk() for _ in range(NN)];pl=[R.randrange(2) for _ in range(NN)];lab=W['lab']+[rk() for _ in range(NN)]
    w=dict(a=a,nm=nm,om=om,pl=pl,lab=lab,tup=tup,live=live,par=par,ac=[0]*(NG+NN),fc=[None]*(NG+NN))
    for i in range(NG+NN):
        if par[i] is None: continue
        v,c=par[i];a[v][c]=w['ac'][i]=ev(F(W,w,i),W['T'][tup[v]]);nm[v][c]=lab[i];w['fc'][i]=tup[v]
    return w
def F(W,w,i):
    if i<NG:return W['Fg'][i]
    v=i-NG;o=list(W['Ft'][w['tup'][v]])
    for f,s in zip(KAP,w['a'][v]+[w['om'][v],w['pl'][v]]):o+=[(mu(c,s),ix) for c,ix in f if s]
    return o
NP=sum(2*n-2 for _,n in DIM);D1,D2=4,4
def run(W,w,pads,coins,cheat=None,off=()):
    z,m,ch,rho,s1,s2,ra=coins;om=pw(z,NG+NN+1)[1:];view=[];pi=0
    v=dot(om,w['ac']);cj=[1]*J;cur=[list(t) for t in W['T']]     # v: the verifier's running value, pads stripped on committed cells
    for k,(t,n) in enumerate(DIM):
        P=[0]*(2*n-1)
        for j in range(J):
            g=[]
            for u in range(n):
                X=list(cur[j]);X[k]=[int(q==u) for q in range(n)]
                g.append(S(mu(om[i],ev(F(W,w,i),X)) for i in range(NG+NN) if w['fc'][i]==j))
            xj=W['T'][j][k]
            Q=[mu(dot(xj,lag(p,n)),dot(g,lag(p,n))) for p in range(2*n-1)] if t=='lag' else pm(xj[::-1],g)
            P=[p^mu(cj[j],q) for p,q in zip(P,Q)]
        d=0 if t=='lag' else n-1
        if cheat==('msg',k):P[(d+1)%len(P)]^=1
        if cheat=='steer' and k==5:
            g=ch if 'early' in off else rk();g=mu(g,mu(g,g));P=[p^g for p in P]      # a constant has sum 0 on an even grid
        sent=[p for i,p in enumerate(P) if i!=d];view+=[p^q for p,q in zip(sent,pads[pi:])];pi+=len(sent)
        P[d]=v^S(P[1:n]) if t=='lag' else v          # the left-out value comes from the claim
        nw=vec(k,rho[k]);v=dot(P,lag(rho[k],2*n-1) if t=='lag' else pw(rho[k],2*n-1))
        for j in range(J):
            xj=W['T'][j][k];cj[j]=mu(cj[j],dot(xj,nw) if t=='lag' else dot(xj[::-1],nw));cur[j][k]=nw
    C=cur[0];u=[ev(f,C) for f in W['Fg']];ut=[ev(f,C) for f in W['Ft']];ka=[ev(f,C) for f in KAP]     # V's folds
    Y=lambda i:cj[w['fc'][i]] if w['fc'][i] is not None else 0
    v^=S(mu(mu(om[i],u[i]),Y(i)) for i in range(NG))
    # fingerprints: a row's own words against the entry in its slot (entries hold label, place, omega, values of the child)
    mp=pw(m,10);ok=True
    def fp(nm,ent,a,t,l): return mu(mp[1],nm)*('lab' not in off)^mu(mp[2],a)*('a' not in off)^mu(mp[3],t)*('tup' not in off)^mu(mp[4],l)*('live' not in off)^dot(mp[5:],ent)*('ent' not in off)
    own=lambda i:[0]*4 if i<NG else w['a'][i-NG]+[w['om'][i-NG],w['pl'][i-NG]]
    def ip(A,B,v,D,ss,tag):
        nonlocal pi
        for n,s,o in ((D,ss[0],D),(D,ss[1],1)):
            P=[]
            for p in range(2*n-1):
                l=lag(p,n);P.append(S(mu(dot(l,A[y::o]),dot(l,B[y::o])) for y in range(o)))
            if cheat==(tag,o):P[2]^=1
            view.extend(p^q for p,q in zip(P[1:],pads[pi:]));pi+=2*n-2
            P[0]=v^S(P[1:n]);v=dot(P,lag(s,2*n-1));l=lag(s,n);A=[dot(l,A[y::o]) for y in range(o)];B=[dot(l,B[y::o]) for y in range(o)]
        return A[0],B[0],v
    rows=range(NG+NN-1)
    A=[S(mu(om[i],w['u'][i][a]&w['v'][i][b]) for i in rows) for a in range(4) for b in range(4)];B=[0]*16
    for x in range(NN):
        for c in range(SL):B[4*x+c]=fp(w['nm'][x][c],w['ent'][x][c],w['a'][x][c],w['tup'][x]+1,w['live'][x])
    A[2]^=pads[-1];B[3]^=pads[-2]
    c0=S(mu(om[i],fp(w['lab'][i],own(i),w['ac'][i],0 if w['fc'][i] is None else w['fc'][i]+1,S(w['u'][i]))) for i in rows)
    A1,B1,v1=ip(A,B,c0,4,s1,'lk')
    if cheat==('end',1):A1=mu(v1,iv(B1))
    ok&=v1==mu(A1,B1);la,lb=lag(s1[0],4),lag(s1[1],4)
    # anchors: rt_i = u^T T v
    Tb=W['rt'];P=[S(mu(om[i],mu(dot(w['au'][i],lag(p,3)),dot(lag(p,3),[dot(Tb[a],w['av'][i]) for a in range(3)]))) for i in range(NG)) for p in range(5)]
    view.extend(p^q for p,q in zip(P[1:],pads[pi:]));pi+=4
    P[0]=dot(om,w['rt'])^P[1]^P[2];va=dot(P,lag(ra,5));l3=lag(ra,3);tl=[dot(l3,[Tb[a][b] for a in range(3)]) for b in range(3)]
    A=[mu(om[NG+x],(ut[w['tup'][x]] if w['live'][x] else 0)^dot(ka,own(NG+x))) for x in range(NN-1)];B=[Y(NG+x) for x in range(NN-1)]
    A+=[mu(ch,mu(om[i],dot(w['u'][i],la))) for i in rows];B+=[dot(w['v'][i],lb) for i in rows]
    c2=mu(ch,ch);c3=mu(c2,ch);A+=[mu(c2,mu(om[i],dot(w['au'][i],l3))) for i in range(NG)];B+=[dot(w['av'][i],tl) for i in range(NG)]
    cw=[c3,mu(c3,ch)];A+=[mu(cw[c],w['a'][NN-1][c]) for c in range(SL)];B+=w['Jp']
    v^=mu(ch,A1^mu(mu(la[0],lb[2]),pads[-1]))^mu(c2,va)^dot(cw,w['Jc'])
    A+=[pads[-3],0];B+=[0,pads[-4]];A+=[0]*(25-len(A));B+=[0]*(25-len(B))
    A2,B2,v2=ip(A,B,v,5,s2,'ip');view+=[B2,A2,B1,A1]
    hot=lambda e:sum(e)<=1 or 'hot' in off
    rules=all(hot(w['u'][i]) and hot(w['v'][i]) and S(w['u'][i])==S(w['v'][i])==(w['fc'][i] is not None)==(i<NG or w['live'][i-NG]) for i in rows) and all(sum(w['au'][i])==sum(w['av'][i])==1 for i in range(NG))
    return ok and v2==mu(A2,B2) and rules,view
def fill(W,w):
    w['u']=[[int(p is not None and p[0]==a) for a in range(4)] for p in w['par']];w['v']=[[int(p is not None and p[1]==b) for b in range(4)] for p in w['par']]
    for i,p in enumerate(w['par']):
        if p:w['ent'][p[0]][p[1]]=[0]*4 if i<NG else w['a'][i-NG]+[w['om'][i-NG],w['pl'][i-NG]]
    w['Jc']=[mu(a,j) for a,j in zip(w['a'][NN-1],w['Jp'])]
def honest(W,sh):
    w=tree(W,sh);W.setdefault('rt',[[rk() for _ in range(3)] for _ in range(3)]);w['ent']=[[[rk() for _ in range(4)] for _ in range(SL)] for _ in range(NN)];w['Jp']=[rk() for _ in range(SL)]
    ab=[(R.randrange(3),R.randrange(3)) for _ in range(NG)];w['au']=[[int(a==x) for x in range(3)] for a,b in ab];w['av']=[[int(b==x) for x in range(3)] for a,b in ab];w['rt']=[W['rt'][a][b] for a,b in ab]
    fill(W,w);return w
SH=[([(0,0),(0,1),(1,0),(1,1),(3,1),(2,0),(2,1),(3,0),None],[0,0,1,2],[1,1,1,1]),
    ([(3,0),(2,1),(1,0),(0,1),(0,0),(1,1),(2,0),(3,1),None],[1,0,1,2],[1,1,1,1])]
rr=lambda:R.randrange(64,65536)
co=lambda:(rk(),rk(),rk(),[rr() for _ in DIM],(rr(),rr()),(rr(),rr()),rr())
pd=lambda:[rk() for _ in range(NP+12+4+16+4)]
N=int(sys.argv[2]);ok=0;res={}
for t in range(N):
    W=world();w=honest(W,SH[t&1]);ok+=run(W,w,pd(),co())[0]
    def tr(nm,f,cheat=None,ctl=None):
        import copy;x=copy.deepcopy(w);f(x);r=res.setdefault(nm,[0,0 if ctl else '-']);r[0]+=run(W,x,pd(),co(),cheat)[0]
        if ctl:r[1]+=run(W,x,pd(),co(),cheat,(ctl,))[0]
    def redo(x,i0):     # make every row above consistent again
        for i in range(i0,NG+NN):
            if x['par'][i]:v,c=x['par'][i];x['a'][v][c]=x['ac'][i]=ev(F(W,x,i),W['T'][x['fc'][i]])
        fill(W,x)
    def fa(x):v,c=x['par'][0];x['a'][v][c]^=1;x['ac'][0]^=1;redo(x,NG)
    def sa(x):v,c=x['par'][0];x['a'][v][c]^=1;redo(x,NG)
    def tp(x):x['fc'][1]=(x['fc'][1]+1)%J;redo(x,0)
    def lb(x):v,c=x['par'][2];x['nm'][v][c]^=1
    def dd(x):
        x['live'][0]=0;x['par'][NG]=x['fc'][NG]=None;x['ac'][NG]=0;x['lab'][NG]=0;fill(W,x)
    def en(x):v,c=x['par'][NG];x['ent'][v][c]=list(x['ent'][v][c]);x['ent'][v][c][2]^=1
    def an(x):x['rt'][1]^=1
    def jt(x):x['Jc'][0]^=1
    def sp2(x):x['v'][0]=[0,0,0,1];x['u'][0]=[1,0,0,0]
    def so(x):x['om'][0]^=1
    def sp(x):x['pl'][1]^=1
    tr('false value',fa);tr('slot value differs from copy',sa,ctl='a');tr('other tuple',tp,ctl='tup');tr('other label',lb,ctl='lab');tr('dead parent',dd);tr('omega moved',so);tr('place moved',sp);tr('entry differs',en,ctl='ent');tr('false root',an);tr('top product',jt);tr('error steered (control: chi drawn early)',jt,'steer','early');tr('pointer at a mask',sp2);tr('label hidden in end A',lb,('end',1))
    for k in range(6):tr('message',lambda x:0,('msg',k))
    for o in(5,1):tr('product round',lambda x:0,('ip',o))
    for o in(4,1):tr('lookup round',lambda x:0,('lk',o))
print('honest',ok,'of',N,'| cheats taken, [with test, test deleted]',res)
# hiding: for fixed coins the map pads -> view is a bijection (solve it for a random target, on both shapes)
hit=0
for t in range(20):
    W=world();c=co();n=len(pd());tg=[rk() for _ in range(n)]
    for sh in SH:
        w=honest(W,sh);p=[0]*n;v0=run(W,w,p,c)[1]
        for a,b in((-1,-1),(-2,-2),(-3,-3),(-4,-4)):
            q=list(p);q[a]=1;d=run(W,w,q,c)[1][b]^run(W,w,p,c)[1][b];p[a]=mu(tg[b]^run(W,w,p,c)[1][b],iv(d))
        v1=run(W,w,p,c)[1]
        for i in range(n-4):p[i]=tg[i]^v1[i]
        r=run(W,w,p,c);hit+=r[0] and r[1]==tg
print('any view is met by one pad vector on either shape:',hit,'of 40; elements',n)
