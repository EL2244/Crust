# payment_rows.py vectors.json : explicit tables for the verifier of format 69 in rows of 25 lanes: cells, equations, strips, census, checker.
import sys,json,random;from collections import Counter
from verify import *
random.seed(1);GID,KEY,SID,KC,RND,LEAF,NODE,ROOT,ABS,COIN=range(10)
RC=[0x8000808b,0x800000000000008b,0x8000000000008089,0x8000000000008003,0x8000000000008002,0x8000000000000080,0x800a,0x800000008000000a,0x8000000080008081,0x8000000000008080,0x80000001,0x8000000080008008]
RO=[0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14];ro=lambda x,n:(x<<n|x>>64-n)&M
def kec(s):   # Keccak-p[1600, 12]
    for r in range(12):
        c=[s[x]^s[x+5]^s[x+10]^s[x+15]^s[x+20] for x in range(5)];s=[v^c[(j+4)%5]^ro(c[(j+1)%5],1) for j,v in enumerate(s)];b=[0]*25
        for x in range(5):
            for y in range(5):b[y+5*((2*x+3*y)%5)]=ro(s[x+5*y],RO[x+5*y])
        s=[b[j]^(~b[j//5*5+(j+1)%5]&b[j//5*5+(j+2)%5]&M) for j in range(25)];s[0]^=RC[r]
    return s
def tw(x,j):   # phi^-j
    for s in range(6):
        if j>>s&1:x=rt(x,s)
    return x
win=lambda r,j:(r[2*j],r[2*j+1])
# symbols (read one row only)
sP=lambda r,j:lm(win(r,2*j),win(r,2*j+1))
sT=lambda r,j,st:la(*[lm(win(r,i),tw(win(r,8+j),st*i)) for i in range(8)])
sO=lambda r,j:la(lm(win(r,0),tw(win(r,2+j),7)),lm(win(r,1),win(r,2+j)))
sA=lambda r,q:ls(la(win(r,2*q),ls(win(r,2*q+1),r[17])),r[16])
def sX(r,j):
    x=1
    for b in range(4):
        if j>>b&1:x=km(x,r[18+b])
    return x
def sH(r,e):
    t=0
    for i in range(9):t^=km(r[i],r[9+e+i])
    return t
sD=lambda r:la(*[ls(win(r,i),r[16+i]) for i in range(8)])
Z=(0,0)
def ap(v,ops):
    for o,c in ops:
        v=lm(v,c) if o=='m' else tw(v,c) if o=='t' else fr(v,c) if o=='f' else (v[c],0) if o=='w' else (span(c[2],v[0]>>c[0]&(1<<c[1])-1),0)
    return v
class T:  # linear form: constant + terms (ref, ops)
    def __init__(s,t=(),c=Z):s.t,s.c=list(t),c
    def __add__(s,o):return T(s.t+o.t,la(s.c,o.c))
    def op(s,o,c):return T([(r,p+((o,c),)) for r,p in s.t],ap(s.c,((o,c),)))
    def __mul__(s,c):return s.op('m',c if type(c) is tuple else(c,0))
K=lambda c:T([],c if type(c) is tuple else(c,0));sm=lambda v:sum(v,T());jn=lambda a,b:a+b*(0,1);lo=lambda a:a.op('w',0);hi=lambda a:a.op('w',1);pr2=lambda w:[jn(a,b) for a,b in zip(w[::2],w[1::2])]
SY={'P':sP,'T1':lambda r,j:sT(r,j,1),'T8':lambda r,j:sT(r,j,8),'O':sO,'A':sA,'X':lambda r,j:(sX(r,j),0),'H':lambda r,j:(sH(r,j),0),'D':lambda r,j:sD(r),'S':lambda r,j:lm(win(r,3*j),win(r,3*j+1)),'MX':lambda r,j:((r[5+j]^r[9+j])*(r[25]&1),0)}
class B:
    def __init__(s,ext):s.R=[];s.g=[];s.kind=[];s.E=[];s.ext=ext;s.out={};s.G=0;s.open={};s.used=[];s.chk=[];s.sc=None
    def ref(s,r):
        if r[0]=='c':x=s.R[r[1]];return (x[r[2]],x[r[2]+1] if r[3]>1 else 0)
        if r[0]=='x':return (s.ext[r[1]],0)
        if r[0]=='o':
            k=tuple(s.R[r[1]][:25])
            if k not in s.out:s.out[k]=kec(k)
            return (s.out[k][r[2]],0)
        return SY[r[0]](s.R[r[1]],r[2])
    def ev(s,t):return la(t.c,*[ap(s.ref(r),p) for r,p in t.t])
    def grp(s):s.G+=1;s.sc=None
    def new(s,k):s.R.append([0]*26);s.g.append(s.G);s.kind.append(k);s.used.append(0);return len(s.R)-1
    def put(s,r,l,w,t,fam):
        loc=all(x[0]!='x' and s.g[x[1]]==s.g[r] for x,_ in t.t)
        if not loc:
            assert all(x[0]=='x' or x[0]=='c' and s.kind[x[1]]!='call' for x,_ in t.t),(fam,'cross reads a symbol')
            if s.kind[r]=='call':t=s.cp(t,w,fam+'+');loc=1
        v=s.ev(t);s.R[r][l]=v[0]
        if w>1:s.R[r][l+1]=v[1]
        else:assert v[1]==0
        s.E.append((('c',r,l,w),t,fam,loc));return T([(('c',r,l,w),())])
    def cp(s,t,w,fam):
        r=s.open.get(s.G)
        if r is None or s.used[r]+w>25:r=s.open[s.G]=s.new('copy')
        l=s.used[r];s.used[r]+=w;return s.put(r,l,w,t,fam)
    def row(s,k,L,Kk=()):
        r=s.new(k);o=[s.put(r,2*i,2,x,k) for i,x in enumerate(L)]+[s.put(r,2*len(L)+i,1,x,k) for i,x in enumerate(Kk)];s.used[r]=2*len(L)+len(Kk);return r,o
    def sp(s,tag,e,f,key,data,no=4,cut=9):
        w=[K(14<<54|tag<<48|e<<40|69<<24)+f]+key+data+[K(0x21)];w+=[T()]*(-len(w)%17);w[-1]=w[-1]+K(1<<63);st=[T()]*25;o=[];n=0
        while w or len(o)<no:
            if n and n%cut==0:st=[s.cp(x,1,'st') for x in st];s.grp();st=[s.cp(x,1,'st') for x in st]
            bl=[s.cp(x,1,'in+') if any(y[0]=='x' or s.g[y[1]]!=s.G for y,_ in x.t) else x for x in w[:17]]+[T()]*25;w=w[17:];r=s.new('call')
            for q in range(25):s.put(r,q,1,st[q]+bl[q],'in%d'%tag)
            s.used[r]=25;st=[T([(('o',r,q),())]) for q in range(25)];n+=1
            if not w:o+=st[:17]
        return o[:no]
    def call(s,tag,e,i,f,key,blk):return s.sp(tag,e,f,key,blk)
    def ch(s,tag,e,f,st,w):return s.sp(tag,e,f,st,w)
    def mul(s,*p):
        o=[]
        for a,b in p:
            if s.sc is None or s.used[s.sc]==24:s.sc=s.new('S')
            r=s.sc;j=s.used[r]//6;s.put(r,6*j,2,a,'S');s.put(r,6*j+2,2,b,'S');s.used[r]+=6;o.append(s.put(r,6*j+4,2,T([(('S',r,j),())]),'Sout'))
        return o if len(p)>1 else o[0]
sy=lambda k,r,j:T([((k,r,j),())])
def build(net,pk,m,sig,kk):
    N,ht,k,l,eta,nz=864,5,8,27,6,5;d=k+l-1;sw=words(sig);st=list(kk)+[0]*12+[0x9f<<56]+[0]*8;strm=[];s0=st
    while len(strm)<len(sw):st=kec(st);strm+=st[:17]
    ext={('ct',i):a^b for i,(a,b) in enumerate(zip(sw,strm))};ext.update({('k',i):x for i,x in enumerate(kk)});ext.update({('pk',i):x for i,x in enumerate(words(pk))});ext.update({('m',i):x for i,x in enumerate(words(m))})
    b=B(ext);X_=lambda n,i:T([(('x',(n,i)),())]);W=[];cur=[X_('k',i) for i in range(4)]+[K(x) for x in s0[4:]]
    for c in range(-(-len(sw)//17)):
        if c and c%10==0:cur=[W[-17+j] if j<17 else b.cp(cur[j],1,'cap') for j in range(25)];b.grp()
        r=b.new('call');[b.put(r,j,1,cur[j],'st') for j in range(25)];b.used[r]=25;cur=[T([(('o',r,j),())]) for j in range(25)];W+=[b.cp(x,1,'strm') for x in cur[:17]]
    W=[w+X_('ct',i) for i,w in enumerate(W[:len(sw)])];S={'p':0,'e':0}
    def rd(n):S['p']+=n;return W[S['p']-n:S['p']]
    gid=[K(x) for x in kec([14<<54|69<<24]+words(net)+[5,1,N|k<<16|l<<32|eta<<48,l*ht<<32|nz<<48,ht,1,0x21,0,0,0,0,1<<63]+[0]*8)[:4]];pub=[X_('pk',i) for i in range(4)];mm=[X_('m',i) for i in range(4)]
    b.grp();sid=[b.cp(x,1,'sid') for x in b.ch(SID,0,T(),gid,pub+mm)]
    def rnd(n,nc,msg=None):
        if S['e'] in(1,2,9,14,18):S['st']=[b.cp(x,1,'st') for x in S['st']];b.grp()
        w=msg or rd(n);o=b.sp(COIN,S['e'],T(),S['st'],w,4+nc);c=o[4:]
        S['st']=o[:4];S['e']+=1;return w,[b.cp(x,1,'coin') for x in c[:nc]]
    def rl(n,nc=1):w,c=rnd(2*n,2*nc);return pr2(w),pr2(c)
    root=S['st']=rd(4);_,G=rnd(0,16+1+eta,gid+pub+mm);R,tau=rnd(eta*(d+1),14);tau=pr2(tau);ms,(r,)=rl(3);cc=[]
    for i in range(nz):q,(c,)=rl(2);ms+=q;cc.append(c)
    (cp,),(chi,)=rl(1);q,co=rl(5);eps=q[:4];os_=[q[4]];de=[co[0]]
    for s in range(1,6):
        (o,),co=rl(1,6 if s==2 else 1);os_.append(o);de.append(co[0])
        if s==2:th=co[1:]
    gs=[rl(2) for s in range(3)];Vv,cj=rnd(2*d+2,3);Vv=pr2(Vv);b.grp();mul=b.mul
    def eq2(c,e):
        for y in c:t=mul(*[(a,y) for a in e]) if e[0].t else y;t=t if len(e)>1 else[t];e=[b.cp(a+u,2,'eq') if len(a.t)>1 else a+u for a,u in zip(e,t)]+t
        return e
    p0=r.op('f',2)+r;r2=r.op('f',1);a,a2,r3=mul((p0,r),(p0,r2),(r,r2));pw=[p0,a,a2]+[x for i in range(nz) for x in(tau[i]+cc[i],tau[i]+cc[i].op('f',1))]
    cw=mul(*[(chi,a) for a in pw]);y=cp+sm(mul(*zip(cw,ms)))+sm(mul(*zip(de,os_)))+sm(o.op('f',1<<s) for s,o in enumerate(os_))+sm(mul(*zip(th,eps)));ce=eq2(tau[nz:],[chi])
    def dp(s0):
        D=[K(1)]
        for s in range(s0,s0+3):D+=[mul((de[s],a.op('t',1<<s))) if a.t else de[s] for a in D]
        return D
    D=dp(0);E2=dp(3);ka=[mul(*[(D[i],(eps[t]*D2[i]+ce[t]*D1[i]).op('t',i)) for i in range(8)]) for t in range(4)];kb=[mul((D[7],ce[t].op('t',7)),(th[t],ce[t])) for t in range(4)]
    for (g0,gg),(x,) in gs:y=g0+sm(mul((x,y+gg),(x.op('f',1),gg)))
    E=[b.cp(x,2,'eq') for x in eq2([g[1][0] for g in gs],[K(1)])];pe=E[4]+sm(mul(*[(E[j],pub[j]) for j in range(4)]));b.grp()
    lam=eq2(cc,[r3+r2*pt(i)+r*km(pt(i),pt(i))+K(int(i==0)) for i in range(4)]);n=[];om=[]
    for t in range(4):
        lt=lam[:min(128,480-128*t)];b.grp()
        for i in range(0,len(lt),4):r_,_=b.row('T1',ka[t]+lt[i:i+4]);n+=[b.cp(sy('T1',r_,j),2,'n') for j in range(4)]
        b.grp()
        for i in range(0,len(lt),10):x=lt[i:i+10];r_,_=b.row('O',kb[t]+x);om+=[b.cp(sy('O',r_,j),2,'om') for j in range(len(x))]
    gw=n+[T() for _ in range(56)]
    for f,w in list(zip(X,om))+[(LIN[i],th[4]*((0,1<<i-8) if i>7 else(1<<i,0))) for i in range(16)]:
        for v,c in f.items():gw[v]=gw[v]+(w*IO[c] if c>1 else w)
    pad=th[:4]+de+cw
    def dot(v,o=0):
        p=list(zip(v,E[o:]));t=T()
        for i in range(0,len(p),6):q=p[i:i+6];r_,_=b.row('P',[x for a in q for x in a]);t+=sm(sy('P',r_,j) for j in range(len(q)))
        return b.cp(t,2,'dot')
    b.grp();at=[]
    for a in(dot(pad[:7],1),dot(pad[7:14],1),dot(pad[14:22]),sm(E[j]*pt(j) for j in range(8))):at+=[a,a*(0,1)]
    vs=dot(Vv[l:])
    for w0 in list(range(0,56,8))+[56,62]:
        b.grp();aw=[]
        for w in range(w0,min(w0+8,62) if w0<62 else 67):
            t=T()
            for h_ in(0,4):
                if 8*w+h_<532:r_,_=b.row('T8',E2+gw[8*w+h_:8*w+h_+4]);t+=sm(sy('T8',r_,j)*DUAL[h_+j] for j in range(4))
            aw.append(t)
        at.append(dot(aw+([pad[22],pad[22]*(0,1)] if w0==56 else[])))
    b.chk.append(y+mul((at[16],pe))+vs);Po=[pr2([x for p in zip(R[2*e*35:(2*e+1)*35],R[(2*e+1)*35:(2*e+2)*35]) for x in p]) for e in range(3)]+[Vv]
    cols=[rd(16) for i in range(l)];sib=[[rd(4) for i in range(l)] for s in range(ht)];tops=[]
    for i in range(l):
        b.grp();jw=b.cp(cj[i//12],1,'J');sh=5*(i%12);bits=lambda u,Bs:jw.op('b',(sh+u,5-u,Bs));Wb=[bits(u,CB)+K(pt(i<<5>>u)) for u in range(5)];p2=[1<<u for u in range(5)];ev=[T()]*4
        for j in range(16):
            r_,_=b.row('A',[Po[q][2*j+u]+(Po[q][32+2*j+u]*pt(i) if 2*j+u<3 else T()) for q in range(4) for u in(0,1)],[sy('X',r0,j) if j else K(1),Wb[0]]+([] if j else Wb[1:]))
            if not j:r0=r_
            ev=[ev[q]+sy('A',r_,q) for q in range(4)]
        w=[];M0=ev[3]
        for u in(0,1):r_,o=b.row('D',at[8*u:8*u+8],cols[i][8*u:8*u+8]);w+=o[8:];M0+=sy('D',r_,0)
        M0=b.cp(M0,2,'M0');w+=[lo(M0),hi(M0)];H=[b.row('H',[],w[9*u:9*u+9]+G[9*u:9*u+14])[0] for u in(0,1)]
        w+=[ev[e//2].op('w',e%2)+sy('H',H[0],e)+sy('H',H[1],e) for e in range(eta)];sd=[b.cp(x,1,'sid') for x in sid];c=b.ch(LEAF,0,bits(0,p2)+K(i<<5),sd,w)
        for s in range(ht):
            sb=[b.cp(x,1,'sib') for x in sib[s][i]];bit=jw.op('b',(sh+s,1,[1]));sw_=b.ev(bit)[0];o=b.call(NODE,s+1,0,bits(s+1,p2)+K(i<<5>>s+1),sd,sb+c if sw_ else c+sb);r_=len(b.R)-1;b.put(r_,25,1,bit,'sel')
            for u in range(8):e=next(z for z in range(len(b.E)-1,0,-1) if b.E[z][0]==('c',r_,5+u,1));b.E[e]=(b.E[e][0],(c+sb)[u]+sy('MX',r_,u%4),'swap',1)
            c=o[:4]
        tops+=[b.cp(x,1,'top') for x in c]
    b.grp();o=b.ch(ROOT,0,T(),sid,tops);b.chk+=[b.cp(x,1,'root')+u for x,u in zip(o,root)];assert S['p']==len(sw);return b
bad=lambda b,E:sum(b.ref(c)!=b.ev(t) for c,t,_,_ in E)
shape=lambda b:hash(str([(c,sorted(map(str,t.t)),t.c) for c,t,_,_ in b.E]))
sh=set()
for fn,v in enumerate(json.load(open(sys.argv[1]))[:2]):
    g=lambda n:bytes.fromhex(v[n]);kk=[random.getrandbits(64) for _ in range(4)];b=build(g('net'),g('pk'),g('m'),g('sig'),kk);sh.add(shape(b))
    print('vector',fn,'equations false',bad(b,b.E),'tests false',sum(b.ev(t)!=Z for t in b.chk),flush=True)
    t=bytearray(g('sig'));t[random.randrange(len(t))]^=4;b2=build(g('net'),g('pk'),g('m'),bytes(t),kk);sh.add(shape(b2));print(' flipped: equations false',bad(b2,b2.E),'tests false',sum(b2.ev(t)!=Z for t in b2.chk))
print('one shape a network',len(sh)==2);cov=Counter((c[1],c[2]+u) for c,_,_,_ in b.E for u in range(c[3]));print('lanes defined twice',sum(x>1 for x in cov.values()),'used lanes undefined',sum((r,u) not in cov for r in range(len(b.R)) for u in range(b.used[r])),'unused lanes (zero ties)',sum(25-u for u in b.used))
pos={};ok=1
for z,(c,t,f,_) in enumerate(b.E):
    for u in range(c[3]):pos[c[1],c[2]+u]=z
RD={'S':lambda j:range(6*j,6*j+4),'X':lambda j:range(18,22)}
for z,(c,t,f,_) in enumerate(b.E):
    for x,_ in t.t:
        if x[0]=='c':ok&=pos[x[1],x[2]]<z
        elif x[0] not in('x','MX'):ok&=all(pos.get((x[1],u),-1)<z for u in RD.get(x[0],lambda j:range(25))(x[2]))
print('triangular (swaps apart)',ok,Counter(b.kind));sz=Counter()
for g_,k_ in zip(b.g,b.kind):sz[g_]+=4 if k_=='call' else 1
print('rows',sum(sz.values()),'places',sum(sz.values())/4,'largest group',max(sz.values())/4)
for P_ in range(12,33):
    bins=[]
    for x in sorted(sz.values(),reverse=1):
        j=next((i for i,u in enumerate(bins) if u+x<=4*P_),None)
        if j is None:bins.append(x)
        else:bins[j]+=x
    if max(bins)<=4*P_:print('places a strip',P_,'strips',len(bins),'+ rest',-(-224//P_))
cr=[e for e in b.E if not e[3]];print('equations',len(b.E),'cross',len(cr),'cross terms',sum(len(e[1].t)+1 for e in cr),'local terms',sum(len(e[1].t)+1 for e in b.E if e[3]),'twisted terms',sum(any(o in'tf' for o,_ in p) for e in b.E for _,p in e[1].t),Counter(e[2] for e in cr).most_common(9))
by={}
for e in b.E:
    for r in{e[0][1]}|{x[1] for x,_ in e[1].t if x[0]!='x'}:by.setdefault(r,[]).append(e)
n=0
for _ in range(300):
    r,u=random.choice(list(cov));x=1<<random.randrange(64 if u<25 else 1);b.R[r][u]^=x;n+=bad(b,[e for e in by[r] if len(e[1].t)<40])>0;b.R[r][u]^=x
print('cells changed alone, refused',n,'of 300')
for r in range(len(b.R)):
    for u in range(b.used[r],25):b.R[r][u]=random.getrandbits(64)
print('unused lanes randomised: equations false',bad(b,b.E),'tests false',sum(b.ev(t)!=Z for t in b.chk))
F={}
for c,t,f,_ in cr:F.setdefault(f,Counter())[str(t.t),len(t.t)]+=1
print('family: equations, distinct sources, their terms, used once',{f:(sum(v.values()),len(v),sum(k[1] for k in v),sum(x==1 for x in v.values())) for f,v in F.items()})
print('terms if repeated sources fold by tensor',sum(k[1]+1 for v in F.values() for k in v))
