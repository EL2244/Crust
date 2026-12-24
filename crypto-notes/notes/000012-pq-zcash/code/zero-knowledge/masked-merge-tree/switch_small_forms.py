# Usage: SEED RUNS. Toy of the switch with clear ends (C) and with one side round (form S); lambda modelled; univariate rounds, padded messages, copied pointers, one inner product. GF(2^16); commitment ideal.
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
NG,NN,J,SL=5,4,3,3      # groups, node rows, tuples, slots a node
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
import copy
NP=sum(2*n-2 for _,n in DIM);rows=range(NG+NN-1)
own=lambda w,i:[0]*(SL+2) if i<NG else w['a'][i-NG]+[w['om'][i-NG],w['pl'][i-NG]]
def fpf(m,off): return lambda nm,ent,a,t,l,x: mu(m[-1],x[0])*('pi' not in off)^mu(m[-2],x[1])*('ht' not in off)^mu(m[-3],x[2])*('tag' not in off)^mu(m[0],nm)*('lab' not in off)^mu(m[1],a)*('a' not in off)^mu(m[2],t)*('tup' not in off)^mu(m[3],l)*('live' not in off)^dot(m[4:],ent)*('ent' not in off)
def ci(w,fp,i): return fp(w['lab'][i],own(w,i),w['ac'][i],0 if w['fc'][i] is None else w['fc'][i]+1,S(w['u'][i]),(w['pc'][i],w['hc'][i],int(i>=NG)*S(w['u'][i])))
def zs(w,fp,x,c): return fp(w['nm'][x][c],w['ent'][x][c],w['a'][x][c],(w['tup'][x]+1)*w['live'][x],w['live'][x],(w['PI'][w['tup'][x]][c]*w['live'][x],w['HT'][w['tup'][x]]*w['live'][x],w['tg'][x][c]))
def rules(w,off):
    hot=lambda e:sum(e)<=1 or 'hot' in off
    lv=[x for x in range(NN-1) if w['live'][x]];up=lambda s:s+-(-s//32);key=[(w['tup'][x],w['pl'][x]) for x in lv]
    if 'size' not in off and not(all(w['pc'][i]==8 for i in range(NG)) and all(w['pc'][NG+x]>=up(sum(w['PI'][w['tup'][x]])) for x in lv)):return False
    if 'fall' not in off and not all(w['HT'][w['tup'][x]]<w['hc'][NG+x] for x in lv):return False
    if 'ord' not in off and not all(a<b for a,b in zip(key,key[1:])):return False
    return all(hot(w['u'][i]) and hot(w['v'][i]) and S(w['u'][i])==S(w['v'][i])==(w['fc'][i] is not None)==(i<NG or w['live'][i-NG]) for i in rows) and all(sum(w['au'][i])==sum(w['av'][i])==1 for i in range(NG))
def rnd1(A,B,v,n,o,s,view,pads,pi,add=0,flip=0):
    P=[]
    for p in range(2*n-1):
        l=lag(p,n);P.append(S(mu(dot(l,A[y::o]),dot(l,B[y::o])) for y in range(o))^add)
    P[2]^=flip;view.extend(p^q for p,q in zip(P[1:],pads[pi:]))
    P[0]=v^S(P[1:n]);l=lag(s,n);return [dot(l,A[y::o]) for y in range(o)],[dot(l,B[y::o]) for y in range(o)],dot(P,lag(s,2*n-1)),pi+2*n-2
def runC(W,w,pads,co,cheat=None,off=()):
    om,m,ch,lam=co['om'],co['m'],co['ch'],co['lam'];rho=co['rho'];view=[];pi=0;g=lambda x,k:x if k in off else rk()
    fp=fpf(m,off);A=[S(mu(om[i],w['u'][i][a]&w['v'][i][b]) for i in rows) for a in range(4) for b in range(4)];B=[0]*16
    for x in range(NN):
        for c in range(SL):B[4*x+c]=zs(w,fp,x,c)
    B[3]^=pads[-1];v1=S(mu(om[i],ci(w,fp,i)) for i in rows)
    for o,s in zip((4,1),co['s1']):A,B,v1,pi=rnd1(A,B,v1,4,o,s,view,pads,pi,flip=int(cheat==('lk',o)),add=mu(g(ch[2],'early'),iv(g(ch[0],'early'))) if cheat=='steer lk' and o==1 else 0)
    At,Bt=A[0],B[0];Bp=mu(v1,iv(At)) if cheat=="B' fits" else 0 if cheat=="B' zero" else Bt
    la,lb=lag(co['s1'][0],4),lag(co['s1'][1],4)
    v=dot(om,w['ac']);cj=[1]*J;cur=[list(t) for t in W['T']]
    for k,(t,n) in enumerate(DIM):
        P=[0]*(2*n-1)
        for j in range(J):
            gg=[]
            for u in range(n):
                X=list(cur[j]);X[k]=[int(q==u) for q in range(n)];gg.append(S(mu(om[i],ev(F(W,w,i),X)) for i in rows if w['fc'][i]==j))
            xj=W['T'][j][k];Q=[mu(dot(xj,lag(p,n)),dot(gg,lag(p,n))) for p in range(2*n-1)] if t=='lag' else pm(xj[::-1],gg);P=[p^mu(cj[j],q) for p,q in zip(P,Q)]
        d=0 if t=='lag' else n-1
        if cheat==('msg',k):P[(d+1)%len(P)]^=1
        if k==5 and cheat=='steer top':c_=g(ch[2],'early');P=[p^c_ for p in P]
        if k==5 and cheat=="steer by B'":c_=mu(g(ch[0],'early'),v1^mu(At,Bp));P=[p^c_ for p in P]      # B', v' are known by now; chi is not
        sent=[p for i,p in enumerate(P) if i!=d];view+=[p^q for p,q in zip(sent,pads[pi:])];pi+=len(sent)
        P[d]=v^S(P[1:n]) if t=='lag' else v;nw=vec(k,rho[k]);v=dot(P,lag(rho[k],2*n-1) if t=='lag' else pw(rho[k],2*n-1))
        for j in range(J):xj=W['T'][j][k];cj[j]=mu(cj[j],dot(xj,nw) if t=='lag' else dot(xj[::-1],nw));cur[j][k]=nw
    C=cur[0];u=[ev(f,C) for f in W['Fg']];ut=[ev(f,C) for f in W['Ft']];ka=[ev(f,C) for f in KAP];Y=lambda i:cj[w['fc'][i]] if w['fc'][i] is not None else 0
    v^=S(mu(mu(om[i],u[i]),Y(i)) for i in range(NG));ml=m[-4]*('l' not in off);Tb=[[mu(m[0],W['rt'][a][b])^mu(ml,W['lo']+4*a+b) for b in range(4)] for a in range(4)];ra=rho[5]      # anchors ride the last switch coin
    P=[S(mu(om[i],mu(dot(w['au'][i],lag(p,4)),dot(lag(p,4),[dot(Tb[a],w['av'][i]) for a in range(4)]))) for i in range(NG)) for p in range(7)]
    view.extend(p^q for p,q in zip(P[1:],pads[pi:]));pi+=6;P[0]=dot(om,[mu(m[0],r)^mu(ml,l) for r,l in zip(w['rt'],w['l'])])^S(P[1:4]);va=dot(P,lag(ra,7));l3=lag(ra,4);tl=[dot(l3,[Tb[a][b] for a in range(4)]) for b in range(4)]
    A=[mu(om[NG+x],(ut[w['tup'][x]] if w['live'][x] else 0)^dot(ka,own(w,NG+x))) for x in range(NN-1)];B=[Y(NG+x) for x in range(NN-1)]
    A+=[mu(mu(ch[0],Bp),mu(om[i],dot(w['u'][i],la))) for i in rows];B+=[dot(w['v'][i],lb) for i in rows]
    A+=[mu(ch[1],mu(om[i],dot(w['au'][i],l3))) for i in range(NG)];B+=[dot(w['av'][i],tl) for i in range(NG)]
    A+=[mu(ch[2+c],w['a'][NN-1][c]) for c in range(SL)];B+=w['Jp'];v^=mu(ch[0],v1)^mu(ch[1],va)^dot(ch[2:],w['Jc'])
    A+=[pads[-2]];B+=[0];A+=[0]*(36-len(A));B+=[0]*(36-len(B));err=v^dot(A,B)
    for o,s in zip((6,1),co['s2']):A,B,v,pi=rnd1(A,B,v,6,o,s,view,pads,pi,flip=int(cheat==('ip',o)),add=err if cheat==('const',o) else 0)
    Ap=A[0]
    if cheat=='A fits':Ap=mu(v,iv(B[0]))
    if cheat=='A by lambda':l1,l2=g(lam[1],'late'),g(lam[2],'late');Ap=mu(mu(l1,A[0])^mu(l2,v),iv(l1^mu(l2,B[0])))
    e=[(Bp^Bt)*("B'" not in off),(Ap^A[0])*('A' not in off),v^mu(Ap,B[0])];view+=[Ap,Bp]
    return dot(lam,e)==0 and rules(w,off),view
def cells(W,w):
    w['g']=[[[int(w['live'][x] and w['tup'][x]==a and w['fc'][NG+x]==b) for b in range(J)] for a in range(J)] for x in range(NN-1)]
    w['h']=[[[s*(w['fc'][NG+x]==b) for s in own(w,NG+x)] for b in range(J)] for x in range(NN-1)]
def runS(W,w,pads,co,cheat=None,off=()):
    om,m,lam=co['om'],co['m'],co['lam'];ch=list(co['ch']);view=[];g=lambda x,k:x if k in off else rk();fp=fpf(m,off);T=W['T']
    if 'clash' in off:ch[2]=mu(om[2],m[0])
    x=dict(w);cells(W,x);st=('and' in off) or (x['g']==w['g'] and x['h']==w['h'])
    e=[w['ac'][i]^(ev(W['Fg'][i],T[w['fc'][i]]) if w['fc'][i] is not None else 0) for i in range(NG)]
    e+=[w['ac'][NG+x]^S(mu(w['g'][x][a][b],ev(W['Ft'][a],T[b])) for a in range(J) for b in range(J))^S(dot(w['h'][x][b],[ev(f,T[b]) for f in KAP]) for b in range(J)) for x in range(NN-1)]
    if 'val' in off:e=[0]*len(e)
    st=st and all(w['rt'][i]==dot(w['au'][i],[dot(r,w['av'][i]) for r in W['rt']]) for i in range(NG)) and all(w['v'][i][3]==0 for i in rows) and ('l' in off or all(w['l'][i]==dot(w['au'][i],[W['lo4']+4*a for a in range(4)])^dot(w['av'][i],range(4)) for i in range(NG)))
    A=[S(mu(om[i],w['u'][i][a]&w['v'][i][c]) for i in rows) for a in range(NN) for c in range(SL)]+[mu(ch[2+c],w['Jp'][c]) for c in range(SL)]+[0]
    B=[zs(w,fp,a,c) for a in range(NN) for c in range(SL)]+w['a'][NN-1]+[pads[-1]];v=S(mu(om[i],ci(w,fp,i)) for i in rows)^dot(ch[2:],w['Jc']);err=v^dot(A,B)
    A,B,v,_=rnd1(A,B,v,16,1,co['rho'][0],view,pads,0,flip=int(cheat=='msg'),add=err if cheat=='const' else mu(err,lag(g(co['rho'][0],'rho'),31)[0]) if cheat=='knows rho' else 0)
    Bp=B[0]
    if cheat=='B fits':Bp=mu(v,iv(A[0]))
    if cheat=='B by lambda':l1,l2=g(lam[0],'late'),g(lam[1],'late');Bp=mu(mu(l1,B[0])^mu(l2,v),iv(l1^mu(l2,A[0])))
    if cheat=='B hides a value':l1,l2,l3=g(lam[0],'late'),g(lam[1],'late'),g(lam[2],'late');Bp^=mu(mu(l3,e[0]),iv(l1^mu(l2,A[0])))
    view.append(Bp);return dot(lam,[(Bp^B[0])*('B' not in off),v^mu(Bp,A[0])]+e)==0 and st and rules(w,off),view
def fill(W,w):
    w['u']=[[int(p is not None and p[0]==a) for a in range(4)] for p in w['par']];w['v']=[[int(p is not None and p[1]==b) for b in range(4)] for p in w['par']]
    for i,p in enumerate(w['par']):
        w['pc'][i],w['hc'][i]=(w['PI'][w['tup'][p[0]]][p[1]],w['HT'][w['tup'][p[0]]]) if p else (0,0)
        if p:w['ent'][p[0]][p[1]]=own(w,i);w['tg'][p[0]][p[1]]=int(i>=NG)
    w['Jc']=[mu(a,j) for a,j in zip(w['a'][NN-1],w['Jp'])];cells(W,w)
def honest(W,sh):
    w=tree(W,copy.deepcopy(sh));W.setdefault('rt',[[rk() for _ in range(4)] for _ in range(4)]);w['ent']=[[[rk() for _ in range(SL+2)] for _ in range(SL)] for _ in range(NN)];w['Jp']=[rk() for _ in range(SL)]
    W.setdefault('lb',[rk() for _ in range(J)]);W.setdefault('lo',R.randrange(1,4000));W['lo4']=W['lo']&~3;w.update(PI=[[8,8,8],[25,25,8],[60,8,8]],HT=[1,2,3],pc=[0]*(NG+NN),hc=[0]*(NG+NN),tg=[[R.randrange(2) for _ in range(SL)] for _ in range(NN)])
    if w['live'][1]:w['pl'][:2]=[0,1]
    for i in range(NG,NG+NN):
        w['lab'][i]=W['lb'][w['tup'][i-NG]];p=w['par'][i]
        if p:w['nm'][p[0]][p[1]]=w['lab'][i];w['a'][p[0]][p[1]]=w['ac'][i]=ev(F(W,w,i),W['T'][w['fc'][i]])
    for x in range(NN):
        if not w['live'][x]:w['a'][x]=[0]*SL;w['om'][x]=w['pl'][x]=w['lab'][NG+x]=0
    ab=[(R.randrange(4),R.randrange(4)) for _ in range(NG)];w['au']=[[int(a==x) for x in range(4)] for a,b in ab];w['av']=[[int(b==x) for x in range(4)] for a,b in ab];w['rt']=[W['rt'][a][b] for a,b in ab];w['l']=[W['lo4' if FS else 'lo']+4*a+b for a,b in ab];LIN[0]+=NG;LIN[1]+=sum(W['lo4']+4*a+b!=W['lo4']^4*a^b for a,b in ab)
    fill(W,w);return w
SH=[([(0,0),(0,1),(1,0),(1,1),(3,1),(2,0),(2,1),(3,0),None],[0,0,1,2],[1,1,1,1]),
    ([(0,1),(0,0),(2,2),(3,2),(3,1),(2,1),None,(3,0),None],[0,1,1,2],[1,0,1,1])]
rr=lambda:R.randrange(64,65536)
def co():
    a,b=[rk() for _ in range(3)],[rk() for _ in range(3)]
    return dict(om=[mu(p,q) for p in a for q in b],m=[rk() for _ in range(8+SL+2)],ch=[rk() for _ in range(2+SL)],lam=[rk() for _ in range(12)],rho=[rr() for _ in DIM],s1=(rr(),rr()),s2=(rr(),rr()))
N=int(sys.argv[2]);LIN=[0,0]
for nm,run,n,ends in (('clear ends',runC,12+NP+6+20+2,2),('form S',runS,31,1)):
  pd=lambda:[rk() for _ in range(n)];ok=0;res={};FS=run is runS
  for t in range(N):
    W=world();w=honest(W,SH[t&1]);ok+=run(W,w,pd(),co())[0]
    def tr(k,f,cheat=None,ctl=None):
        x=copy.deepcopy(w);f(x);r=res.setdefault(k,[0,'-']);r[0]+=run(W,x,pd(),co(),cheat)[0]
        if ctl:r[1]=(0 if r[1]=='-' else r[1])+run(W,x,pd(),co(),cheat,(ctl,))[0]
    def redo(x,i0):
        for i in range(i0,NG+NN):
            if x['par'][i]:v,c=x['par'][i];x['a'][v][c]=x['ac'][i]=ev(F(W,x,i),W['T'][x['fc'][i]])
        fill(W,x)
    def fa(x):v,c=x['par'][0];x['a'][v][c]^=1;x['ac'][0]^=1;redo(x,NG)
    def sa(x):v,c=x['par'][0];x['a'][v][c]^=1;redo(x,NG)
    def tp(x):x['fc'][1]=(x['fc'][1]+1)%J;redo(x,0)
    def lb(x):v,c=x['par'][2];x['nm'][v][c]^=1
    def dd(x):x['live'][0]=0;x['par'][NG]=x['fc'][NG]=None;x['ac'][NG]=0;x['lab'][NG]=0;fill(W,x)
    def en(x):v,c=x['par'][NG];x['ent'][v][c][2]^=1
    def an(x):x['rt'][1]^=1
    def jt(x):x['Jc'][0]^=1
    def both(x):jt(x);lb(x)
    def mk(x):x['v'][0]=[0,0,0,1];x['u'][0]=[1,0,0,0]
    def so(x):x['om'][0]^=1
    def sp(x):x['pl'][0]^=1
    def fr(x):      # a lane's value is false, the product cells absorb it
        v,c=x['par'][NG];k=ev(KAP[0],W['T'][x['fc'][NG]]);x['a'][v][c]^=k;x['ac'][NG]^=k;redo(x,NG+1);x['h'][0][x['fc'][NG]][0]^=1
    def h3(x):      # content 0 is in no slot: three entries of node 0 add up to its words
        c0,c1=x['par'][0][1],x['par'][1][1];r=rk();x['nm'][0][c0]^=r;x['nm'][0][2]=x['nm'][0][c1]^r;x['a'][0][2]=x['a'][0][c1];redo(x,NG);x['ent'][0][2]=[0]*(SL+2);x['tg'][0][2]=0;x['v'][0]=[1,1,1,0]
    def thin(x):x['PI'][1][x['par'][NG][1]]=16;fill(W,x)
    def thc(x):thin(x);x['pc'][NG]=25
    def big(x):x['PI'][0][x['par'][0][1]]=9;x['PI'][1][:2]=[26,26];x['PI'][2][0]=62;fill(W,x)
    def flat(x):x['HT'][0]=2;fill(W,x)
    def flc(x):flat(x);x['hc'][NG]=x['hc'][NG+1]=3*x['live'][1] or 0;x['hc'][NG]=3
    def two(x):x['pl'][1]=0;redo(x,NG)
    def tag(x):v,c=x['par'][1];x['tg'][v][c]=1
    def tag2(x):v,c=x['par'][NG];x['tg'][v][c]=0
    def fl(x):x['l'][2]^=16
    tr('lane over its slot',thin,ctl='size');tr("pi' copied false",thc,ctl='pi');tr('content in a lane slot',big,ctl='size');tr('height level',flat,ctl='fall');tr("ht' copied false",flc,ctl='ht');tr('tag on content',tag,ctl='tag');tr('tag on lane',tag2,ctl='tag');tr('false l',fl,ctl='l')
    if w['live'][1]:tr('one lane twice (half the runs)',two,ctl='ord')
    no=lambda x:0;S_=FS
    tr('false value',fa,ctl='val' if S_ else None);tr('slot value',sa,ctl='a');tr('tuple',tp,ctl='tup');tr('label',lb,ctl='lab');tr('dead parent',dd);tr('omega',so);tr('place',sp);tr('entry',en,ctl='ent');tr('root',an);tr('top product',jt);tr('mask place',mk);tr('three-hot',h3,ctl='hot')
    if S_:
        tr('product cells',fr,ctl='and');tr('message',no,'msg');tr('constant',lb,'const');tr('knows rho',lb,'knows rho','rho');tr('chi = om mu',both,ctl='clash');tr('B fits',lb,'B fits','B');tr('B after lambda',lb,'B by lambda','late');tr('B hides a static fault',fa,'B hides a value','late')
    else:
        for k in range(6):tr('message x6',no,('msg',k))
        for o in(6,1):tr('product round x2',no,('ip',o));tr('constant x2',jt,('const',o))
        for o in(4,1):tr('lookup round x2',no,('lk',o))
        tr('steer top, chi early',jt,'steer top','early');tr("steer by B', chi early",lb,"steer by B'",'early');tr('steer in lookup, chi early',jt,'steer lk','early');tr("B' fits",lb,"B' fits","B'");tr("B' zero",lb,"B' zero");tr('A fits',jt,'A fits','A');tr('A after lambda',jt,'A by lambda','late')
  print(nm,'honest',ok,'of',N,'| taken [with test, control]',res,flush=True);hit=0
  for t in range(20):
    W=world();c=co();tg=[rk() for _ in range(n)]
    for sh in SH:
        w=honest(W,sh);p=[0]*n
        for a in range(-1,-ends-1,-1):q=list(p);q[a]=1;b=run(W,w,p,c)[1][a];p[a]=mu(tg[a]^b,iv(run(W,w,q,c)[1][a]^b))
        v1=run(W,w,p,c)[1]
        for i in range(n-ends):p[i]=tg[i]^v1[i]
        r=run(W,w,p,c);hit+=r[0] and r[1]==tg
  print(' any view met by one pad vector on either shape:',hit,'of 40; words',n,flush=True)
print('lo + 4a + b differs from its xor form (4 | lo only):',LIN[1],'of',LIN[0])
