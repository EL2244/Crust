# The application relations as checkers on free terms, with slots and ranks; witnesses for assembling a form and for closing a set.
import random,itertools
sn=lambda a,b:('sn',a,b); ls=lambda a,b:('ls',a,b); it=lambda y,a:('it',y,a); ok=lambda n,m,msg,au:('ok',n,frozenset(m),msg,au)
P={5,6,7,11,10,19};PP=P|{8,9};SL={8:[],9:[{8,9}],5:[],7:[P],11:[PP],6:[PP,PP],65:[{11,7}]};RK={8:0,9:0,5:1,7:2,11:2,6:2,65:3}
E,L=8,3; ep=lambda l:max(l-1-L,0)//E
N=[0]
def node(i,ch,out):
    N[0]+=1; assert len(ch)==len(SL[i]) and all(c[0] in s and (RK[c[0]]<RK[i] if i==65 else RK[c[0]]<=RK[i]) for c,s in zip(ch,SL[i])); return (i,out)
def opn(c,a):
    t,y,a0=c[1]; assert t=='it' and (a0==a or a0==0 or (a0[1]<a[1] and ep(a0[1])>=ep(a[1])-1)); return y
def pick(x,u,d): return x==u or (d>0 and type(u)==tuple and u[0] in('sn','ls') and (pick(x,u[1],d-1) or pick(x,u[2],d-1)))
def join(ws,bits=None):
    ws=list(ws);k=0
    while len(ws)>1:
        nx=[]
        for i in range(0,len(ws)-1,2):
            nx.append(ws[i] if bits and bits[k] else sn(ws[i],ws[i+1]));k+=1
        if len(ws)%2:nx.append(ws[-1])
        ws=nx
    return ws[0]
def bits16(c):
    b=[];n=16;step=1
    while n>1:
        for i in range(0,n,2): b.append((i+1)*step>=c)
        n//=2;step*=2
    return b
def rows(x,cont,au,msg,rs,nm=None):
    # rs: (active,key,m,sig,place); sig verifies iff sig==('sig',key,m); au=('pol',t,keys)
    if cont: n,m=nm; assert x==ok(n,m,msg,au); m=set(m)
    else: assert au[0]=='pol' and au[1]>=1; n,m=au[1],set()
    for act,key,mm,sig,p in rs:
        assert sig==('sig',key,mm)
        if act: assert au[0]=='pol' and 0<=p<16 and au[2][p]==key and p not in m and mm==msg and n>=1; n-=1;m.add(p)
    return n,m
def null(au,msg,rs): assert len(rs)==2; n,m=rows(0,False,au,msg,rs); return node(8,[],it(ok(n,m,msg,au),0)),(n,m)
def sgx(c,nm,au,msg,r): x=c[1][1]; n,m=rows(x,True,au,msg,[r],nm); return node(9,[c],it(ok(n,m,msg,au),0)),(n,m)
def mg(c,d,a): return node(6,[c,d],it(sn(opn(c,a),opn(d,a)),a))
def rl(c,a,x,cont,nm,au,msg,r,u,us,bits,cells,on):
    y=opn(c,a); assert pick(x,y,5) and pick(u,y,5) and len(us)==len(cells)==16 and join(us,bits)==u and len({s[2] for s in cells})==1
    n,m=rows(x,cont,au,msg,[r],nm); nw=[]
    for w,s,o in zip(us,cells,on):
        if o: assert n==0 and s[1]==au and s[2]==msg
        nw.append(sn(w,s[0]) if o else w)
    return node(11,[c],it(join(nw,bits),a))
def tree(os,a):
    os=list(os)
    while len(os)>1: os=[mg(os[i],os[i+1],a) for i in range(0,len(os)-1,2)]+([os[-1]] if len(os)%2 else [])
    return os[0]
def idle(c,a,au,msg,r,cell):  # rl, no cell on
    y=c[1][1]; return rl(c,a,y,False,None,au,msg,(False,)+r[1:],y,[y]*16,[True]*15,[cell]*16,[False]*16)
def assemble(tx,c,thr,mem,a,rnd):
    keys=tuple(('k',i) for i in range(mem))+(0,)*(16-mem);au=('pol',thr,keys);msg=('msg',tx)
    R=[(True,keys[p],msg,('sig',keys[p],msg),p) for p in rnd.sample(range(mem),thr)]
    D=[('D',tx,j) for j in range(c)];S=[(('f',tx,j),au,msg) for j in range(c)];cnt=None
    if thr>1:
        cnt,nm=null(au,msg,[R[0],R[1] if thr>2 else (False,)+R[0][1:]])
        for r in R[2:-1]: cnt,nm=sgx(cnt,nm,au,msg,r)
    G=[]
    for g in range(0,c,16):
        d=D[g:g+16];o=tree([node(5,[],it(w,a)) for w in d],a);u=o[1][1];k=len(d)
        if cnt: o=mg(o,cnt,a)
        G.append(rl(o,a,cnt[1][1] if cnt else u,bool(cnt),nm if cnt else None,au,msg,R[-1],u,d+[d[0]]*(16-k),bits16(k),S[g:g+16]+[S[g]]*(16-k),[True]*k+[False]*(16-k)))
    o=tree(G,a)
    if o[0]!=11:o=idle(o,a,au,msg,R[-1],S[0])
    root=it(join([w for j in range(c) for w in(D[j],S[j][0])]),a); return o,root
r=random.Random(1);n=bad=0
for c in list(range(1,70))+[127,128,129,255,256,257,1023]:
    for thr,mem in [(1,1),(2,2),(2,3),(3,5),(4,4),(15,16),(16,16)]:
        o,root=assemble('t',c,thr,mem,('an',5),r);n+=1;bad+=not(o[0]==11 and o[1]==root)
print('assembly',n,'bad',bad)
def refused(f,*a):
    try: f(*a)
    except AssertionError: return True
ks=tuple(('k',i) for i in range(16)); assert refused(null,('pol',2,ks),'m',[(True,ks[15],'m',('sig',ks[15],'m'),p) for p in(15,-1)])   # one key at two places
# base of Sim and the closer's fresh rl on a lone form, from one filler signature
fkey=('k','fill');fau=('pol',1,(fkey,)+(0,)*15);fm=('msg','fill');fr=(False,fkey,fm,('sig',fkey,fm),0);fc=(('f','fill'),fau,fm)
b,_=null(fau,fm,[fr,fr]);print('base',idle(b,('an',9),fau,fm,fr,fc)[0])
def chain(ws,y=0):
    for w in ws:y=ls(y,w)
    return y
def mv(c,a,picks,zero,on,steps,yp,W):
    y=opn(c,a);assert len(picks)==18 and all(pick(x,y,5) for x in picks) and len(steps)==W
    A=picks[0];B=chain([w for w,o in zip(picks[2:],on) if o],0 if zero else picks[1]);y0=yp
    for ta,tb,kp in steps:
        vs=[]
        if ta: assert A[0]=='ls';vs.append(A[2]);A=A[1]
        if tb: assert B[0]=='ls';vs.append(B[2]);B=B[1]
        assert len(set(vs))<=1
        if kp: assert ta+tb==1 and yp[0]=='ls' and yp[2]==vs[0];yp=yp[1]
    assert yp in(A,B,0);return node(7,[c],it(y0,a))
def close(objs,kept,a,W):
    acc=None;no=[(0,0,0)]*W
    for v in kept:
        o,l=r.choice([(o,l) for o,l in objs if v in l]);d=len(l)-1-l.index(v)
        while d>0:
            t=min(d,W);y=o[1][1];z=y
            for _ in range(t):z=z[1]
            o=mv(o,a,[y]*18,True,[0]*16,[(1,0,0)]*t+no[t:],z,W);d-=t
        y=o[1][1];o=mv(o,a,[v]+[y]*17,True,[0]*16,no,v,W)
        if len(kept)==1:acc=idle(o,a,fau,fm,fr,fc)
        elif acc is None:acc=mv(o,a,[v]*18,True,[1]+[0]*15,no,ls(0,v),W)
        else:
            l0=acc[1][1];j=mg(acc,o,a);y=j[1][1];acc=mv(j,a,[y,l0,v]+[y]*15,False,[1]+[0]*15,no,ls(l0,v),W)
    assert acc[0]==(11 if len(kept)==1 else 7);return node(65,[acc],acc[1])
n=bad=lone=0
for _ in range(20000):
    h=r.randint(0,50);y=h//E;held=[l for l in range(h+1) if ep(l)>=y-1];a=r.choice(held);ws=[sn(('D',i),('f',i)) for i in range(12)];objs=[]
    for _ in range(r.randint(1,4)):
        l=sorted(r.sample(ws,r.choice([1,1,2,5,12])));an=('an',r.choice([x for x in held if x<=a]));objs.append(((11,it(l[0],an)) if len(l)==1 else (7,it(chain(l),an)),l))
    al=sorted({w for o,l in objs for w in l});kept=sorted(r.sample(al,r.randint(1,len(al))));s=close(objs,kept,('an',a),3)
    n+=1;lone+=len(kept)==1;bad+=s[1]!=it(kept[0] if len(kept)==1 else chain(kept),('an',a))
print('closings',n,'lone',lone,'bad',bad)
# GF(2^64): Cantor basis, unpacking of first columns, and the coefficient identity of the last level (over K in place of F)
def mul(a,b):
    x=0
    while b:
        if b&1:x^=a
        b>>=1;a<<=1
        if a>>64:a^=(1<<64)|0x1b
    return x
def fr2(a,k):
    for _ in range(k):a=mul(a,a)
    return a
def inv(a):
    x=1
    for k in range(1,64):x=mul(x,fr2(a,k))
    return x
def solve(t):
    rowsb={}
    for i in range(1,64):
        v=mul(1<<i,1<<i)^(1<<i);c=1<<i
        while v:
            h=v.bit_length()
            if h in rowsb:v^=rowsb[h][0];c^=rowsb[h][1]
            else:rowsb[h]=(v,c);break
    c=0
    while t:h=t.bit_length();c^=rowsb[h][1];t^=rowsb[h][0]
    return c
be=[1]
for i in range(1,33):be.append(solve(be[-1]))
print('beta_i in GF(2^32), i<32:',all(fr2(x,32)==x for x in be[:32]),' beta32+beta32^(2^32)=',be[32]^fr2(be[32],32))
def pm(f,g):
    o=[0]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        if a:
            for j,c in enumerate(g):
                if c:o[i+j]^=mul(a,c)
    return o
def pa(f,g):
    if len(f)<len(g):f,g=g,f
    return [a^(g[i] if i<len(g) else 0) for i,a in enumerate(f)]
sg=[[0,1]]
for j in range(7):sg.append(pa(pm(sg[-1],sg[-1]),sg[-1]))
def X(p):
    o=[1]
    for j in range(8):
        if p>>j&1:o=pm(o,sg[j])
    return o
XS=[X(p) for p in range(64)]
def coef(f):
    f=list(f);c=[0]*len(f)
    for d in range(len(f)-1,-1,-1):
        if f[d]:
            c[d]=f[d];f=pa(f,[mul(c[d],t) for t in XS[d]])
    return c
bad=n=0
for lm in(4,5):
    mu=1<<lm
    for _ in range(3):
        th=[r.getrandbits(64) for _ in range(lm)];av=[inv(1^t) for t in th];pr=[1]
        for e in range(lm):pr=pm(pr,pa([av[e]],sg[e]))
        for p in range(mu):
            c=coef(pm(XS[p],pr));w=1
            for e in range(lm):w=mul(w,mul(av[e],th[e] if p>>e&1 else 1^th[e]))
            n+=1;bad+=not(c[mu-1]==w and all(c[q]==0 for q in range(2*mu-1,len(c),mu)))
print('coefficient identity',n,'bad',bad)
