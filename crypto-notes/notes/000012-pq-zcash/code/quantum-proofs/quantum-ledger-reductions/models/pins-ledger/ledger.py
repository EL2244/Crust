#!/usr/bin/env python3
# Executable ledger with pins: relation, Scan, Val and Ref on SHAKE256 for h and BLAKE2b for G (ideal proof, signature, KEM boxes); each attack with its check on / deleted
# usage: ledger.py | ledger.py RUNS rule|mutant..
import hashlib,random,copy
OM=57;E,LAG,LA,DN,DT,DF,ROOM=4,1,3,5,3,4,8;PID=b'p'*31;Z=bytes(64);MX=2**256-1
def h(t,a,b=b'',w=0): return hashlib.shake_256(a.ljust(64,b'\0')+b.ljust(64,b'\0')+w.to_bytes(7,'little')+t.encode()).digest(64)
G=lambda *a:hashlib.blake2b(repr(a).encode(),digest_size=32).digest()
def X(*a):
    r=a[0]
    for y in a[1:]: r=bytes(i^j for i,j in zip(r,y))
    return r
def name(y): return (int.from_bytes(h('nm',y)[:32],'little')&(2**255-1))|1
n8=lambda *v:b''.join(i.to_bytes(8,'little',signed=True) for i in v)
R=random.Random(1).randbytes; M=set(); SIG={}
def on(s): return s not in M
from functools import lru_cache
def hl(t,d,w=0,n=64): return hashlib.shake_256(d+w.to_bytes(7,'little')+t.encode()).digest(n)
def gm(a,b):
    r=0
    while b:
        if b&1:r^=a
        b>>=1;a<<=1
        if a>>64:a^=(1<<64)|0x1b
    return r
MU=[int.from_bytes(hashlib.blake2b(b'mx'+PID+bytes([i])).digest()[:8],'little') for i in range(16)]
@lru_cache(None)
def pin(t,r):
    o=hl(t,(r+PID).ljust(128,b'\0'),0,136);L=[int.from_bytes(o[8*i:8*i+8],'little') for i in range(17)];y=b''
    for i in range(9):
        z=L[i]
        for j in range(8): z^=gm(MU[i-j+7],L[9+j])
        y+=z.to_bytes(8,'little')
    return y,o[72:104],o[104:]
pkf=lambda kd,b,nk:h('ak',b,kd)+pin('nk',nk)[0]
owf=lambda rc,ad:pin('ow',rc)[0]+X(ad,hl('ow',pin('ow',rc)[1].ljust(128,b'\0'),1,136))
rvf=lambda rc:pin('ow',rc)[2]
pad=lambda rv:int.from_bytes(pin('cv',rv)[1],'little')%2**51
opf=lambda ow,rv,v:(ow,pin('cv',rv)[0],(v+pad(rv))%2**51)
class Acct:
    def __init__(s): ACC.append(s);s.vk=R(32);s.uw=bytes(64);s.vr=R(32);s.kd=h('kd',h('vk',s.vk),s.uw);s.log=[];s.ok=G(s.vr,'ok');s.hk=G(s.vr,'hk')      # uw: the upgrade word, 0
    def ad(s,u): b=G(s.vr,'bl',u);nk=G(s.vr,'nk',u);return b,nk,pkf(s.kd,b,nk),G(s.vr,'dk',u)     # ek = dk: ideal KEM
    def to(s,u): return s.ad(u)[2:]
    def sign(s,m): g=h('sg',s.vk,m);SIG[(s.vk,m)]=g;s.log.append(m);return g
def enc(ek,v,rc,kem): p=h('K',ek,kem);c=X(n8(v)+rc,p);return kem,c+h('T',p,c)[:16]
def dec(dk,e):
    p=h('K',dk,e[0]);c=e[1][:40]
    if e[1][40:]==h('T',p,c)[:16]: y=X(c,p);return int.from_bytes(y[:8],'little'),y[8:]
cmp=lambda op,a,j:hl('cm',op[0]+op[1]+a.to_bytes(32,'little')+bytes([j if on('j') else 0])+PID,op[2])[:OM]
cmf=lambda o,a,j,v:cmp(opf(o[0],o[1],v),a,j)
ow_=lambda rc,ad:(owf(rc,ad),rvf(rc))
cf=lambda cm:cm+bytes(6)+b'\1'
leaf=lambda cm,b:cm+(b if on('leafb') else 0).to_bytes(6,'little')+b'\1'
def kxf(nk,rc,c): return X(h('k1',pin('nk',nk)[1],c)[:32],h('k2',pin('ow',rc)[1],c)[:32])
def yf(i,f):
    if not i['re']: return h('dm',i['s']+PID,b'',f) if on('dmtag') else h('nf',i['s']+PID,i.get('c',Z),f)
    c=i['c']
    return h('nf',kxf(i['nk'],i['rc'],c)+PID,c,f)
def tree(t,l,d,pad,l0=0):
    L=[l[:2**d]+[pad]*(2**d-len(l))]
    for k in range(d): L.append([h(t,L[-1][i],L[-1][i+1],l0+k) for i in range(0,len(L[-1]),2)])
    return L
def path(L,i): return [((i>>k)&1,L[k][(i>>k)^1]) for k in range(len(L)-1)]
def climb(t,x,p):
    for k,(b,s) in enumerate(p): x=h(t,s,x,k) if b else h(t,x,s,k)
    return x
lf=lambda q:h('lf',b''.join(v.to_bytes(32,'little') for v in q[:2]),b''.join(v.to_bytes(32,'little') for v in q[2:]))
FC={}
def filef(S):
    k=tuple(sorted(S))
    if k not in FC: z=[0,*k]+[MX]*3;Q=[z[i:i+4] for i in range(0,len(k)//3*3+1,3)];FC[k]=Q,tree('fn',[lf(q) for q in Q],DF,lf([MX]*4))
    return FC[k]
ix=lambda l:max(l-LAG,0)//E
pb=lambda l:(l+LA-1)//E>ix(l)
def strm(k,n): return b''.join(hl('D',k.ljust(128,b'\0'),i+1,128) for i in range((n+1)//2))[:64*n]
def Bf(w):
    t,k,q=pin('B',w['th']);n=len(w['in'])
    return t+X(n8(w['w'],w['cap'],w['lmax']),q)+X(b''.join(i['c'] if i['re'] else Z for i in w['in']),strm(k,n))
def af(B,o0,idw,n): return (int.from_bytes(hl('pn',B+(o0[0] if on('Bow') else b'')+(o0[1] if on('Btv') else b'')+n8(idw if on('id') else 0),n,32),'little')&(2**255-1))|1
def rdB(th,B):
    t,k,q=pin('B',th)
    if B[:72]!=t: return None
    y=X(B[72:96],q);n=(len(B)-96)//64;c=X(B[96:],strm(k,n))
    return [int.from_bytes(y[8*i:8*i+8],'little') for i in range(3)],[c[64*i:64*i+64] for i in range(n)]
def mf(b): return hashlib.shake_256(repr((b['vbal'],b['id'],b['cm'],b['memo'],b['a'] if on('ma') else 0)).encode()).digest(32)
def wrf(w,i,j,nu): return X(w['k'],h('w1',kxf(i['nk'],i['rc'],i['c']),nu,j)[:32],h('w2',i['bl'],nu,j)[:32])
def eta(b): return h('en',b['cm'][0]) if not on('etacm') else h('en',b['memo'][0][0][1 if on('etak') else 0])
TC={}
class Ch:
    def __init__(s): CHS.append(s);s.t=0;s.lv={};s.F={};s.pool=0;s.ids=set();s.sn=[{}];s.fs=[];s.all=[]
    def nt(s,l):
        er=[]
        for b in range(2**DT):
            k=(b,on('leafb'),tuple(s.sn[l].get(b,())))
            if k not in TC: TC[k]=tree('nd',[leaf(c,b) for c in k[2]],DN,Z)
            er.append(TC[k])
        return er,tree('nd',[e[-1][0] for e in er],DT,Z,DN)
    def where(s,cm,l=None): return [(b,i) for b,v in (s.lv if l is None else s.sn[l]).items() for i,c in enumerate(v) if c==cm]
    def blk(s,txs):
        o=copy.deepcopy(s.__dict__);y=s.t//E
        ok=not on('room') or sum(len(b['nf']) for b,_,_ in txs)<=ROOM
        for b,pt,w in txs:
            l=b['l'];x=ix(l);m=mf(b)
            ok=ok and l<=s.t<l+LA and (b['fee']>0 or not on('fee0')) and (b['vbal']>=0 or b['id']!=0) and rel(s,b,pt,w)
            if b['id']: ok=ok and b['id'] not in s.ids and (b['id'],m) in SIG;s.ids.add(b['id'])
            for nf in b['nf']:
                ok=ok and len(nf)==1+pb(l) and all(v not in s.F.get(x+d,()) for d,v in enumerate(nf))
                if ok: s.F.setdefault(y,set()).add(nf[y-x])
            s.lv.setdefault(y,[]).extend([b['cF']]+b['cm']);s.pool-=b['vbal']+b['fee'];s.fs.append(b);s.all.append((s.t,b,pt,w))
        if not ok: s.__dict__=o;return False
        s.sn.append(copy.deepcopy(s.lv));s.t+=1;return True
    def idle(s,n):
        for _ in range(n): s.blk([])
    def dup(s): v=[c for l in s.lv.values() for c in l];m=[mf(b) for b in s.fs];return len(set(v))<len(v) or len(set(m))<len(m)
by=lambda x,n:type(x) is bytes and len(x)==n
num=lambda *v:all(type(x) is int for x in v)
def shape(b,pt,w):  # counts, widths, types and ranges of a form and its witness
    n=len(w['in']);re=[i for i in w['in'] if i['re']];es=b['memo'][0]
    return ((2<=n==len(w['ow'])<=16 or not on('ncl')) and (len(b['nf'])==n or not on('nnf')) and (len(pt['y'])==len(pt['wr'])==len(b['nf']) or not on('npt')) and (len(pt['op'])==len(w['ow'])==1+len(w['vo']) or not on('nvo')) and (len(es)==len(b['cm']) or not on('nme'))
        and (all(len(e)==2 and by(e[0],16) and by(e[1],56) for e in es) and by(b['memo'][1],7) or not on('mew')) and (by(w['vk'],32) or not on('vkw')) and (by(w['k'],32) or not on('kw'))
        and (num(b['vbal'],b['fee'],w['w'],*w['vo'],*[i['v'] for i in w['in']]) or not on('int')) and abs(b['vbal'])<2**51
        and num(b['id'],b['l'],b['a'],w['cap'],w['lmax']) and b['l']>=0 and by(w['th'],32) and by(w['uw'],64) and all(by(o[0],208) and by(o[1],72) and num(o[2]) and o[2]>=0 for o in pt['op']) and all(by(k[1],32) for k in w['ow'])
        and (0<=b['a']<=MX and all(abs(v)<2**63 for v in (b['id'],w['w'],w['cap'],w['lmax'])) and all(num(i['a'],i['j'],i['b']) and 0<=i['a']<=MX and 0<=i['j']<256 and 0<=i['b']<2**48 for i in re) or not on('fit'))
        and all(by(i['s'],32) for i in w['in'] if not i['re']) and all(by(i['nk'],32) and by(i['rc'],32) and by(i['bl'],32) and len(i['path'])==DN+DT and all(by(x,64) for _,x in i['path']) for i in re)
        and all(len(q)==4 and num(g,*q) and 0<=g<3 and len(p)==DF and all(by(x,64) for _,x in p) for i in re for q,g,p in i['rd'].values()))
def rel(s,b,pt,w):
    if not shape(b,pt,w): return False
    l=b['l'];x=ix(l);kd=h('kd',h('vk',w['vk']),w['uw']);rt=s.nt(l)[1][-1][0]
    ok=True
    for j,i in enumerate(w['in']):
        ys=[yf(i,x+d) for d in range(1+pb(l))];ok&=pt['y'][j][:len(ys)]==ys and b['nf'][j]==[name(y) for y in ys]
        if not i['re']: ok&=i['v']==0;continue
        cm=cmf(ow_(i['rc'],pkf(kd if on('kd') else i['kd'],i['bl'],i['nk'])),i['a'],i['j'],i['v'])
        ok&=(0<=i['v']<2**51 or not on('vin')) and i['c']==cf(cm) and climb('nd',leaf(cm,i['b']),i['path'])==rt
        for f in range(i['b'],x):
            q,g,p=i['rd'].get(f,([0]*4,0,[]));ok&=q[g]<name(yf(i,f))<q[g+1] and climb('fn',lf(q),p)==filef(s.F.get(f,()))[1][-1][0]
        if j==0 or on('wr2'): ok&=pt['wr'][j]==wrf(w,i,j,pt['nu'])
    a=b['a'] if on('a') else w.get('a',b['a']);vo=[w['w']-b['fee']]+w['vo']
    ok&=[b['cF']]+b['cm']==[cmp(o,a,j) for j,o in enumerate(pt['op'])] and all((0<=v<2**51 or not on('vout')) and (o[1],o[2]%2**51)==opf(o[0],k[1],v)[1:] and (o[2]<2**51 or not on('vxr')) for o,k,v in zip(pt['op'],w['ow'],vo)) and 0<=b['fee']<=w['cap']<=w['w']<2**51 and (l<=w['lmax'] or not on('lmax'))
    ok&=sum(i['v'] for i in w['in'])==sum(w['vo'])+w['w']+b['vbal'] and (pt['B']==Bf(w) or not on('Bfree')) and b['a']==af(pt['B'],pt['op'][0],b['id'],len(w['in']))
    return ok and SIG.get((w['vk'],mf(b)))==w['sig'] and pt['ct']==X(w['sig'],h('st',w['k']))
def hist(s,l):
    L={};F={}
    for t,b,pt,w in s.all:
        if t<l:
            for cm,o in zip([b['cF']]+b['cm'],pt['op']): L.setdefault(cm,[]).append((t//E,o))
            for nf in b['nf']: F.setdefault(t//E,set()).add(nf[t//E-ix(b['l'])])
    return L,F
def val(s,b,pt,om):
    l=b['l'];x=ix(l);L,F=hist(s,l)
    if any(len(v)>1 for v in L.values()): return True
    r=rdB(om[0],pt['B'])
    if not r: return False
    (w,cap,lm),C=r;tot=0
    for j,c in enumerate(C):
        if c==Z: continue
        if c!=cf(c[:OM]) or c[:OM] not in L: return False
        be,(ow,tv,vx)=L[c[:OM]][0];nk,rc=om[1][j];t,k,rv=pin('ow',rc);ad=X(ow[72:],hl('ow',k.ljust(128,b'\0'),1,136))
        if ow[:72]!=t or ad[64:]!=pin('nk',nk)[0] or tv!=pin('cv',rv)[0]: return False
        tot+=(vx-pad(rv))%2**51;y=lambda f:h('nf',kxf(nk,rc,c)+PID,c,f)
        if any(pt['y'][j][d]!=y(x+d) for d in range(1+pb(l))) or any(name(y(f)) in F.get(f,()) for f in range(be,x)): return False
    if any(o[1]!=pin('cv',rv)[0] for o,rv in zip(pt['op'],om[2])): return False
    vo=[(o[2]-pad(rv))%2**51 for o,rv in zip(pt['op'],om[2])]
    return vo[0]==w-b['fee'] and b['fee']<=cap<=w<2**51 and l<=lm and tot==sum(vo[1:])+w+b['vbal']
omega=lambda w:(w['th'],[(i.get('nk',Z[:32]),i.get('rc',Z[:32])) for i in w['in']],[k[1] for k in w['ow']])
def ref(s,b,pt,i,d,f,o,th,A):
    l=b['l'];x=ix(l);L,F=hist(s,l);y=lambda f:h('nf',kxf(o['nk'],o['rc'],o['c'])+PID,o['c'],f);r=''
    if pt['y'][i][d]!=y(f): return ''
    if f!=x+d or any(pt['y'][i][q]!=y(x+q) for q in range(1+pb(l))): r+='1'
    q=L.get(o['c'][:OM])
    if not q or any(name(y(g)) in F.get(g,()) for g in range(max(z[0] for z in q),x)): r+='2'
    if th and rdB(th,pt['B']) and rdB(th,pt['B'])[1][i:i+1]!=[o['c']]: r+='3'
    if A and o['kd']==A.kd:
        k=X(pt['wr'][i],h('w1',kxf(o['nk'],o['rc'],o['c']),pt['nu'],i)[:32],h('w2',o['bl'],pt['nu'],i)[:32])
        if SIG.get((A.vk,mf(b)))!=X(pt['ct'],h('st',k)): r+='4'
    return r
TH={};CHS=[];ACC=[]
def tally(s,As):
    "forms whose witness's Omega fails Val; charges with Ref, over all notes that the accounts scan"
    bad=sum(not val(s,b,pt,omega(w)) for t,b,pt,w in s.all);fl=set()
    for A in As:
        for o in scan(s,A):
            N={name(h('nf',kxf(o['nk'],o['rc'],o['c'])+PID,o['c'],f)):f for f in range(8)}
            for t,b,pt,w in s.all:
                for i,nf in enumerate(b['nf']):
                    for d,v in enumerate(nf):
                        if v in N: fl|=set(ref(s,b,pt,i,d,N[v],o,TH.get(mf(b)),A))
    return bad,''.join(sorted(fl))
def note(A,u,rc,v,a,j,bl=None,nk=None):
    b,k=A.ad(u)[:2];b=bl or b;k=nk or k
    return dict(re=1,bl=b,nk=k,rc=rc,v=v,a=a,j=j,kd=A.kd,c=cf(cmf(ow_(rc,pkf(A.kd,b,k)),a,j,v)))
def scan(s,A):      # from the seed's keys and the chain only; one item a credited leaf
    o=[]
    for b in s.fs:
        a=b['a']
        for j,e in enumerate(b['memo'][0]):
            for u in (1,2):
                y=dec(A.ad(u)[3],e)
                if y and (y[0]<2**51 or not on('scanr')):
                    n=note(A,u,y[1],y[0],a,j+1)
                    if n['c'][:OM]==b['cm'][j]: o.append(n)
        v=int.from_bytes(X(b['memo'][1],h('pd',A.ok,a.to_bytes(32,'little'))),'little')-b['fee']
        if 0<=v<2**51:
            n=note(A,0,h('ch',A.ok,eta(b))[:32],v,a,0)
            if n['c'][:OM]==b['cF']: o.append(n)
    return o
def live(s,n):
    p=s.where(n['c'][:OM])
    return bool(p) and all(name(yf(n,f)) not in s.F.get(f,()) for f in range(p[0][0],8))
def seal(A,b,w):    # a, cm', pad, m, signature from the rest
    b['a']=af(Bf(w),opf(*w['ow'][0],0),b['id'],len(w['in']));a=w.get('a',b['a']);b['cm']=[cmf(k,a,j+1,v) for j,(k,v) in enumerate(zip(w['ow'][1:],w['vo']))]
    b['memo']=(b['memo'][0],X(n8(w['w'])[:7],h('pd',A.ok,b['a'].to_bytes(32,'little'))));w.update(B0=Bf(w),vk=A.vk,uw=A.uw,sig=A.sign(mf(b)),hk=A.hk)
    TH.setdefault(mf(b),w['th'])
    if b['id']: SIG[(b['id'],mf(b))]=1
    return b,w
def plan(A,ins,outs,cap=2,vbal=0,idw=0,lmax=99,n=2,kem=None):     # outs: (address, v, rcm or None)
    ins=ins+[dict(re=0,v=0) for _ in range(n-len(ins))];es=[];ow=[];vo=[]
    for (pk,ek),v,rc in outs: rc=rc or R(32);es.append(enc(ek,v,rc,kem or R(16)));ow.append(ow_(rc,pk));vo.append(v)
    while len(es)<n-1: es.append((R(16),R(56)));ow.append((R(208),R(32)));vo.append(0)
    w=dict(th=R(32),vo=vo,cap=cap,lmax=lmax,w=sum(i['v'] for i in ins)-sum(vo)-vbal);w['in']=ins
    b=dict(vbal=vbal,id=idw,memo=(es,0),cm=[cmf(ow[0],0,1,vo[0])]);w['ow']=[ow_(h('ch',A.ok,eta(b))[:32],A.ad(0)[2])]+ow
    return seal(A,b,w)
def form(s,P,fee=1,l=None,last=False):
    b,w=copy.deepcopy(P);l=s.t if l is None else l;x=ix(l);er,top=s.nt(l);w['k']=R(32);nu=R(32);m=mf(b)
    for j,i in enumerate(w['in']):
        if not i['re']:
            if 's' in i: continue
            for t in range(99):
                i['s']=G(w['hk'],w['th'] if on('sth') else 0,m,j,t) if on('sfix') else R(32)
                if all(name(yf(i,x+d)) not in s.F.get(x+d,()) for d in (0,1)): break
            continue
        p=s.where(i['c'][:OM],l) or [(0,0)];p=p[-1 if last else 0];i.setdefault('b',p[0]);i['path']=path(er[p[0]],p[1])+path(top,p[0]);i['rd']={}
        for f in range(i['b'],x):
            Q,T=filef(s.F.get(f,()));v=name(yf(i,f))
            for a,q in enumerate(Q[:2**DF]):
                for g in range(3):
                    if q[g]<v<q[g+1]: i['rd'][f]=(q,g,path(T,a))
    ys=[[yf(i,x+d) for d in range(1+(pb(l) or not on('y1')))] for i in w['in']];B=Bf(w) if on('Bfree') else w['B0']
    b.update(l=l,fee=fee,nf=[[name(y) for y in r[:1+pb(l)]] for r in ys],a=af(B,opf(*w['ow'][0],0),b['id'],len(w['in'])));op=[opf(*k,v) for k,v in zip(w['ow'],[w['w']-fee]+w['vo'])];b['cF']=cmp(op[0],w.get('a',b['a']),0)
    return b,dict(y=ys,B=B,op=op,nu=nu,wr=[wrf(w,i,j,nu) if i['re'] else R(32) for j,i in enumerate(w['in'])],ct=X(w['sig'],h('st',w['k']))),w
IDS=[0]
def gift(A,v=10,u=1,**k): IDS[0]+=1;return plan(Acct(),[],[(A.to(u),v,None)],vbal=-v-2,idw=IDS[0],**k)
def setup(k=1):
    s=Ch();A=Acct();assert s.blk([form(s,gift(A)) for _ in range(k)]);return s,A,scan(s,A)
W=Acct()
pay=lambda A,N,v=5,**k:plan(A,N,[(W.to(1),v,None)],**k)
def lose(s,A):      # two credited leaves, one spend: is the other stuck?
    N=scan(s,A)
    return len(N)==2 and s.blk([form(s,pay(A,N[:1]))]) and not s.blk([form(s,pay(A,N[1:]),last=True)])
def noid():         # one plan with no real input, sealed under two ids
    s=Ch();A=Acct();T=Acct();P=plan(T,[],[(A.to(1),10,None)],vbal=-12,idw=901);b,w=copy.deepcopy(P);b['id']=902;Q=seal(T,b,w)
    s.blk([form(s,P)]);s.blk([form(s,Q)]);return s.dup() and lose(s,A)
def noj():          # two equal outputs in one form
    s=Ch();A=Acct();r=R(32);s.blk([form(s,plan(Acct(),[],[(A.to(1),10,r)]*2,vbal=-22,idw=903,n=3))]);return s.dup() and lose(s,A)
def noa():          # a twin in a later era under the first maker's a: the victim's approval runs twice
    s=Ch();A=Acct();T=Acct();r=R(32);P=plan(T,[],[(A.to(1),10,r)],vbal=-12,idw=904);s.blk([form(s,P)]);V=pay(A,scan(s,A));s.blk([form(s,V)]);s.idle(9)
    b,w=plan(T,[],[(A.to(1),10,r)],vbal=-12,idw=905);w['a']=P[0]['a'];s.blk([form(s,seal(T,b,w))]);return s.blk([form(s,V,last=True)])
def etacm():        # nonce read from cm', which reads a, which reads the change: Scan misses it
    s,A,N=setup();s.blk([form(s,pay(A,N))]);return len(scan(s,A))<2
def etak():         # a payee key whose KEM part is constant
    s,A,N=setup(2);return pay(A,N[:1],kem=b'k'*16)[1]['ow'][0]==pay(A,N,kem=b'k'*16)[1]['ow'][0]
def freeb():
    s,A,N=setup();s.blk([form(s,pay(A,N))]);s.idle(9);return s.blk([form(s,pay(A,[dict(N[0],b=ix(s.t))]))])
def burn():
    s,A,N=setup();d=dict(re=0,v=0,s=kxf(N[0]['nk'],N[0]['rc'],N[0]['c']),c=N[0]['c']);s.blk([form(s,plan(Acct(),[d],[],vbal=-2,idw=7))]);return not s.blk([form(s,pay(A,N))])
def thief():
    s,A,N=setup();return s.blk([form(s,pay(Acct(),N,8))])
def unread():       # victim second, shadow note first: can the reduction read the signature?
    s,A,N=setup();bl,nk,r=R(32),R(32),R(32);P=plan(Acct(),[],[((pkf(A.kd,bl,nk),R(32)),1,r)],vbal=-3,idw=8);s.blk([form(s,P)])
    f=form(s,pay(A,[note(A,1,r,1,P[0]['a'],1,bl,nk),N[0]],9));f[1]['wr'][1]=R(32);return s.blk([f])
def zero():
    s=Ch();P=plan(Acct(),[],[],cap=0);s.blk([form(s,P,0)]);s.idle(9);return s.blk([form(s,P,0)])
def linkera():
    s,A,N=setup();s.idle(4);f=form(s,pay(A,N),l=5);assert not pb(5);s.idle(4);g=form(s,pay(A,N),l=9);return set(f[1]['y'][0])&set(g[1]['y'][0])
def bump():
    s,A,N=setup();P=pay(A,N);return form(s,P,1)[0]['nf'][1]!=form(s,P,2)[0]['nf'][1]
def chg():
    s,A,N=setup();P=pay(A,N);P[1]['ow'][0]=(R(208),P[1]['ow'][0][1]);return s.blk([form(s,P)])
def chv():          # the host keeps ow_0 and swaps the value pin of the change: a burn
    s,A,N=setup();P=pay(A,N);P[1]['ow'][0]=(P[1]['ow'][0][0],R(32));return s.blk([form(s,P)])
def wrapin():       # an input claimed at v + 2^51 has the same vx and cm
    s,A,N=setup();return s.blk([form(s,plan(A,[dict(N[0],v=N[0]['v']+2**51)],[],vbal=2**51-1))])
def wrapout():      # an output made at v' - 2^51 is credited at v'
    s,A,N=setup();b,w=plan(A,N,[(A.to(1),5,None)]);w['vo']=[5-2**51];b['vbal']=2**51-1;w['w']+=1;return s.blk([form(s,seal(A,b,w))])
def scanr():        # an entry that claims v + 2^51 beside a true cm
    s,A,N=setup();V=Acct();r=R(32);b,w=plan(A,N,[(V.to(1),5,r)]);b['memo']=([enc(V.to(1)[1],5+2**51,r,R(16))],0);s.blk([form(s,seal(A,b,w))]);return any(x['v']>5 for x in scan(s,V))
def vxr():          # rows tie 51 bits of vx: the host sets a higher bit of the change's port and burns it
    s,A,N=setup();b,pt,w=form(s,pay(A,N));o=pt['op'][0];pt['op'][0]=o[:2]+(o[2]+2**51,);b['cF']=cmp(pt['op'][0],b['a'],0);return s.blk([(b,pt,w)])
def relay():        # a relay copies the ports of an output it saw; without rv the payee credits nothing
    s,A,N=setup();V=Acct();P=plan(A,N,[(V.to(1),5,None)]);f=form(s,P);T=Acct();b,w=plan(T,[],[(V.to(1),5,None)],vbal=-7,idw=77);w['ow'][1]=(f[1]['op'][1][0],R(32));b['memo']=(P[0]['memo'][0],0)
    return s.blk([form(s,seal(T,b,w))]) and len(scan(s,V))==0
def refee():        # two fees: same a, ow_0, tv_0; vx differs by the fees
    s,A,N=setup();P=pay(A,N);f,g=form(s,P,1),form(s,P,2);return f[0]['a']==g[0]['a'] and f[1]['op'][0][:2]==g[1]['op'][0][:2] and (f[1]['op'][0][2]-g[1]['op'][0][2])%2**51==1
def capx():
    s,A,N=setup();P=pay(A,N);P[1]['cap']=5;return s.blk([form(s,P,5)])
def overdue():
    s,A,N=setup();P=pay(A,N,lmax=4);s.idle(12);return s.blk([form(s,P)])
def swap():
    s,A,N=setup(2);P=pay(A,N[:1]);P[1]['in'][0]=N[1];return s.blk([form(s,P)])
def remake():       # payees re-make a gift with another change; a is bound twice (m, cm')
    s=Ch();P=gift(W);T=Acct();P[1]['ow'][0]=(R(208),R(32));P[1].update(vk=T.vk,uw=T.uw,a=P[0]['a']);P[0]['a']=af(Bf(P[1]),opf(*P[1]['ow'][0],0),P[0]['id'],2);P[1]['sig']=T.sign(mf(P[0]));return s.blk([form(s,P)])
def race():         # a holder of the view root, not of the request, files the dummy of a release first
    s,A,N=setup();f=form(s,pay(A,N));s.blk([form(s,plan(Acct(),[dict(re=0,v=0,s=G(A.hk,0,mf(f[0]),1,0))],[],vbal=-2,idw=9))]);return not s.blk([f])
def flood():
    r=0
    for _ in range(12):
        s,A,N=setup();T=Acct()
        for q in range(3): s.blk([form(s,plan(T,[],[],vbal=-2,idw=2000+100*q+j)) for j in range(14)]) or s.idle(1)
        s.idle(6);r|=not s.blk([form(s,pay(A,N))])
    return r
def moved():        # the input is mined again at another place and era: same names, the approval runs, once
    s=Ch();A=Acct();g=gift(A);c=copy.deepcopy(s);s.blk([form(s,g)]);P=pay(A,scan(s,A));c.idle(5);c.blk([form(c,gift(W)),form(c,g)]);s.idle(5)
    return form(s,P)[0]['nf']==form(c,P)[0]['nf'] and c.blk([form(c,P)]) and not c.blk([form(c,P)]) and len(A.log)==1
def copyout():      # a prover who holds ow', rv', v' and copies the entry makes a gift, another leaf; both spend
    s,A,N=setup();P=pay(A,N);T=Acct();b,w=plan(T,[],[(W.to(1),5,None)],vbal=-7,idw=5);w['ow'][1]=P[1]['ow'][1];b['memo']=(P[0]['memo'][0],0)
    s.blk([form(s,seal(T,b,w))]);s.blk([form(s,P)]);N=scan(s,W);return len(N)==2 and not s.dup() and s.blk([form(s,plan(W,N,[],vbal=8))])
def redraw():       # a known dummy is filed by its holder; the plan runs on the next s, with no new approval
    s,A,N=setup();P=pay(A,N);f=form(s,P);s.blk([form(s,plan(Acct(),[dict(f[2]['in'][1])],[],vbal=-2,idw=6))]);return (not s.blk([f])) and s.blk([form(s,P)]) and len(A.log)==1
def hidden():       # a negative value with no output under it pays for a larger output
    s,A,N=setup();b,w=pay(A,N);w['vo']=[1005,-1000];return s.blk([form(s,seal(A,b,w))])
def extra():        # a deposit files one more name than it has inputs: the name shown by another's release
    s,A,N=setup();f=form(s,pay(A,N));g=form(s,plan(Acct(),[],[],vbal=-2,idw=10));g[0]['nf'].append(f[0]['nf'][0]);g[1]['y'].append(f[1]['y'][0]);g[1]['wr'].append(f[1]['wr'][0])
    s.blk([g]);return not s.blk([form(s,pay(A,N))])
def padkey():       # the thief signs under the victim's key followed by a zero byte, which h pads to the same input
    s,A,N=setup();T=Acct();T.vk=A.vk+b'\0';return s.blk([form(s,pay(T,N,8))])
def longkey():      # a one-time key of 64 bytes: the wrap shows only its first 32, so the reduction cannot read the signature
    s,A,N=setup();b,pt,w=form(s,pay(A,N));w['k']+=R(32);pt['ct']=X(w['sig'],h('st',w['k']));return s.blk([(b,pt,w)])
def spare():        # one more memo entry than outputs, for the victim: Scan finds no commitment to compare and stops
    s,A,N=setup();T=Acct();b,w=plan(T,[],[],vbal=-2,idw=11);b['memo'][0].append(enc(A.to(1)[1],1,R(32),R(16)));s.blk([form(s,seal(T,b,w))])
    try: scan(s,A)
    except IndexError: CHS.clear();return True      # the tally scans too
def outflood():     # a deposit with two inputs and 32 outputs fills the era's note tree: the next gift is credited and has no path
    s=Ch();A=Acct();T=Acct();b,w=plan(T,[],[],vbal=-2,idw=12)
    for _ in range(30): b['memo'][0].append((R(16),R(56)));w['ow'].append((R(208),R(32)));w['vo'].append(0)
    s.blk([form(s,seal(T,b,w))]);s.blk([form(s,gift(A))]);N=scan(s,A);return len(N)==1 and s.where(N[0]['c'][:OM])[0][1]>=2**DN
def shortentry():   # a memo entry with no second part: Scan stops
    s,A,N=setup();T=Acct();b,w=plan(T,[],[],vbal=-2,idw=13);b['memo'][0][0]=(R(16),);s.blk([form(s,seal(T,b,w))])
    try: scan(s,A)
    except IndexError: CHS.clear();return True
def fraction():     # a value of 9.9375 rounds to 10 under a large pad: the output is credited more than the deposit paid
    s=Ch();A=Acct();T=Acct();rc=next(r for r in iter(lambda:R(32),0) if 2**50<=pad(rvf(r))<2**51-99);b,w=plan(T,[],[(A.to(1),10,rc)],vbal=-12,idw=14)
    b['vbal']=-11.9375;f=form(s,seal(T,b,w));f[2]['vo']=[9.9375];return s.blk([f]) and sum(n['v'] for n in scan(s,A)+scan(s,T))>s.pool
def shortport():    # no wrapped keys among the ports: the validator stops
    s,A,N=setup();f=form(s,pay(A,N));f[1]['wr'].clear()
    try: return s.blk([f])
    except IndexError: return True
def prebirth():     # an input born in era -1: the validator stops
    s,A,N=setup();f=form(s,pay(A,N));f[2]['in'][0]['b']=-1
    try: return s.blk([f])
    except OverflowError: return True
def fuzz(runs,seed=5):      # one adversary with all keys: re-seals plans on other coins, names, places, births, forks; counts repeated leaves, txids, spends, deficits
    r=random.Random(seed);bad=acc=tr=0
    for _ in range(runs):
        A=Acct();CH=[Ch()];PL=[];sp={id(CH[0]):[]};rc=[R(32),R(32)];k=0;hit=0
        for st in range(60):
            s=r.choice(CH[-2:]);u=r.random()
            if s.t>26: continue
            if u<.2: k+=1;n=r.choice((2,3));PL.append(plan(A,[],[(A.to(1),10,r.choice(rc)) for _ in range(n-1)],vbal=-10*(n-1)-2,idw=k,n=n))
            elif u<.35:
                N=[x for x in scan(s,A) if x['v']>=3]
                if N: N=[r.choice(N) for _ in range(r.choice((1,2)))];v=sum(x['v'] for x in N);PL.append(plan(A,N,[(A.to(1),r.choice((0,v-2)),r.choice(rc))]))
            elif u<.5 and PL:
                b,w=copy.deepcopy(r.choice(PL));z=r.randrange(3)
                if z==0 and b['id']: k+=1;b['id']=k
                if z==1: w['a']=r.choice(PL)[0]['a']
                if z==2: w['th']=r.choice(PL)[1]['th']
                PL.append(seal(A,b,w))
            elif u<.85 and PL:
                P=copy.deepcopy(r.choice(PL[-6:]))
                for i in P[1]['in']:
                    if i['re'] and r.random()<.3: i['b']=r.randrange(7)
                f=form(s,P,r.choice((1,2)),r.randrange(max(0,s.t-LA+1),s.t+1),r.random()<.5);tr+=1
                if s.blk([f]):
                    acc+=1;q=sp[id(s)];q+=[i['c'] for i in f[2]['in'] if i['re']];N={x['c']:x for x in scan(s,A) if live(s,x)}
                    hit|=s.dup() or len(set(q))<len(q) or sum(x['v'] for x in N.values())>s.pool
            elif u<.95: s.idle(r.choice((1,3)))
            else: c=copy.deepcopy(s);sp[id(c)]=list(sp[id(s)]);CH.append(c)
        bad+=hit or (not M and any(tally(c,[A])!=(0,'') for c in CH))
    return runs,tr,acc,bad
def main():
    print('traces valid under the rule: moved',moved(),'copyout',copyout(),'redraw',redraw(),'relay',relay(),'refee',refee())
    for m in 'leafb dmtag kd wr2 vin vout Bfree lmax'.split(): M.clear();M.add(m);s,A,N=setup();s.blk([form(s,pay(A,N))]);print('honest form under mutant',m,len(s.all),tally(s,[A]))
    for f,m in ((noid,'id'),(noj,'j'),(noa,'a'),(etacm,'etacm'),(etak,'etak'),(freeb,'leafb'),(burn,'dmtag'),(thief,'kd'),(unread,'wr2'),(zero,'fee0'),(linkera,'y1'),(bump,'sfix'),(chg,'Bow'),(chv,'Btv'),(wrapin,'vin'),(wrapout,'vout'),(scanr,'scanr'),(vxr,'vxr'),(capx,'Bfree'),(overdue,'lmax'),(swap,'Bfree'),(remake,'ma'),(remake,'a'),(remake,'ma a'),(race,'sth'),(flood,'room'),(hidden,'nvo'),(extra,'nnf'),(padkey,'vkw'),(longkey,'kw'),(spare,'nme'),(outflood,'ncl'),(shortentry,'mew'),(fraction,'int'),(shortport,'npt'),(prebirth,'fit')):
        M.clear();CHS.clear();del ACC[1:];a=bool(f());u=[tally(c,ACC) for c in CHS];M.update(m.split());CHS.clear();del ACC[1:];b=bool(f());v=[tally(c,ACC) for c in CHS];print(f.__name__,m,'rule on: WINS' if a else 'on: refused',set(u),'| deleted: wins' if b else '| deleted: idle',set(v))
    M.clear();ok=re=n=rs=0;random.seed(3)
    for _ in range(40):     # honest walks: spend at every age and anchor, restore by Scan, respend at every later height, sweep
        s,A,N=setup(2);s.idle(random.randrange(0,14));l=random.randrange(max(1,s.t-LA+1),s.t+1);P=pay(A,N);fee=random.choice((1,2));n+=s.blk([form(s,P,fee,l)])
        for k in range(10):
            for l in range(max(1,s.t-LA+1),s.t+1): re+=bool(s.blk([form(s,P,1,l)]) or s.blk([form(s,pay(A,N[1:]),1,l)]))
            s.idle(1)
        c=[x for x in scan(s,A) if live(s,x)];rs+=[x['v'] for x in c]==[15-fee]
        ok+=s.blk([form(s,plan(A,c,[],vbal=13-fee))]) and s.pool==8 and not s.dup() and tally(s,[A,W])==(0,'')
    print('honest',n,'change restored',rs,'swept, pool right',ok,'respends',re)
if __name__=='__main__':
    import sys
    if len(sys.argv)<2: main()
    else:
        for m in sys.argv[2:]: M.clear();M.update(() if m=='rule' else (m,));print('fuzz',m,'runs, tries, mined, runs with a repeat or deficit',fuzz(int(sys.argv[1])),flush=True)
