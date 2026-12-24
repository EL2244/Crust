# prim.py: h, G, signer, delivery, words. OFF names rules left out in controls
import ctypes as C,os,struct,functools
from params import *
from Crypto.Hash import TurboSHAKE256
from Crypto.Cipher import ChaCha20_Poly1305 as AE
L=C.CDLL(os.environ['OUT']+'/libprim.so',os.RTLD_DEEPBIND); L.gen.restype=C.c_void_p
L.h1.argtypes=[C.c_char_p,C.c_uint64,C.c_char_p]; L.climb.argtypes=[C.c_char_p,C.c_uint64,C.c_char_p,C.c_int,C.c_uint64,C.c_char_p]
RT,WD,OM,LK,KR=(int(os.environ[k]) for k in 'RT WD OM LK KR'.split()); SB=7*WD; assert RT in(1,2) and 57<=OM<=61 and (RT==1 or LK+KR==0)      # 1 searched key, 2 pins
TAG={t:i+1 for i,t in enumerate(tags(RT).split())}
OFF=set(); on=lambda r:r not in OFF
SL=17088
KS=int(os.environ.get('KS',64)); BRANCH=1; MX=b'\xff'*32; Z=bytes(64); LIM=1<<51
le=lambda x,n=8:x.to_bytes(n,'little'); num=lambda b:int.from_bytes(b,'little')
def X(*a):
    n=min(map(len,a)); r=0
    for y in a: r^=num(y[:n])
    return le(r,n)
def hl(t,d,w,n=64):      # any length, library TurboSHAKE256
    assert 0<=w<(LIM if t!='cm' else 1<<56); d+=bytes(-(len(d)+8)%136); return TurboSHAKE256.new(data=d+le(w^TAG[t]<<51,7),domain=0x1f).read(n)
_o=C.create_string_buffer(64)
def h(t,a,b=b'',w=0):
    assert len(a)<=64 and len(b)<=64 and 0<=w<LIM; d=a.ljust(64,b'\0')+b.ljust(64,b'\0')
    if SLOW: return hl(t,d,w)
    L.h1(d,w|TAG[t]<<51|0x9f<<56,_o); return _o.raw
def climb(t,x,d,s):
    if SLOW:
        for i in range(len(s)//64): y=s[64*i:64*i+64]; x=h(t,y,x,i+1) if d>>i&1 else h(t,x,y,i+1)
        return x
    L.climb(x,d,s,len(s)//64,TAG[t]<<51|0x9f<<56,_o); return _o.raw
SLOW=bool(os.environ.get('SLOW'))
NS=int(os.environ.get('NS',0)); PID=pid(RT,OM,LK,NS); MOCK_KEM=[]      # when nonempty, dec simulates a hypothetical non-robust KEM, in which every key decapsulates the zero ciphertext to the zero key
class Key:
    def __init__(s,alg,seed,n):
        b=C.create_string_buffer(n); l=C.c_size_t(n); s.k=C.c_void_p(L.gen(alg,seed,len(seed),b,C.byref(l))); assert s.k and l.value==n; s.pub=b.raw
    def __del__(s): L.rel(s.k)
    def __deepcopy__(s,m): return s
sgen=lambda c:Key(ALG.encode(),c,32); kgen=lambda c:Key(KEM,c,1184)
def sign(k,m): b=C.create_string_buffer(SL); assert L.sign(ALG.encode(),k.k,PID,31,m,len(m),b,SL); return b.raw
ver=lambda vk,m,s:L.ver(ALG.encode(),vk,32,PID,31,m,len(m),s,len(s))==1
EL=1088+80
def enc(ek,pt,coin):
    c=C.create_string_buffer(1088); k=C.create_string_buffer(32)
    if len(ek)!=1184 or not L.enc(KEM,ek,1184,coin,c,k): return None
    return c.raw+b''.join(AE.new(key=k.raw,nonce=bytes(12)).encrypt_and_digest(pt))
def dec(dk,e):
    k=C.create_string_buffer(32)
    if (any(e[:1088]) or not MOCK_KEM) and not L.dec(dk.k,e[:1088],k): return None
    try: return AE.new(key=k.raw,nonce=bytes(12)).decrypt_and_verify(e[1088:1152],e[1152:])
    except ValueError: return None
sim=lambda c:enc(kgen(G('sm',c,'key',n=64)).pub,b'',G('sm',c,'coin'))[:1088]+G('sm',c,'dem',n=80)      # S: an encapsulation under a throwaway key, 80 uniform bytes
hek=functools.lru_cache(999)(lambda ek:hl('en',ek,len(ek)))
rcf=lambda ns,a,j,ek:h('ch',(ns+(a if on('rca') else b''))[:64],hek(ek) if on('rck') else b'',j if on('rcj') else 1)[:32] if NS else ns      # seed memo: the entry holds ns
fmt=lambda y:le(num(y[:32])&(2**255-1)|1,32); name=lambda y:fmt(h('nm',y))
GLOG={}      # (place, digest) -> data, read by invariants.py only
def Gp(t,cv,d): assert len(cv)==32 and len(d)<=88; y=oracles.g_short(b'pq-chain-G-words',(le(t)+cv+d).ljust(128,bytes(1)))[:32]; GLOG[t,y]=cv+d; return y      # G', one block
def Gl(p,d): y=oracles.g_long(p,d); GLOG[p+d[:4],y]=d[4:]; return y      # G', long call; place = person, first 4 bytes
kdf=lambda vk,uw:h('kd',h('vk',vk,w=32),uw)
pkf=lambda kd,bl,nk:h('pk',h('ak',bl,kd),h('nk',nk,PID))
cmf=lambda ow,a,j,v:h('cm',ow,a+bytes([j if on('j') else 0])+PID,v)[:OM]
cw=lambda cm:cm+bytes(63-OM)+b'\1'
leaf=lambda cm,b:cm+le(b if on('leafb') else 0,2)+bytes(61-OM)+b'\1'
kxf=lambda nk,rcm,c:X(h('k1',nk,c),h('k2',rcm,c))[:32]
def Bf(th,ow0,w,cap,lmax,idw,cs):
    D=h('fe',h('fe',ow0 if on('Bow') else Z,le(w)+le(cap if on('Bcap') else 0)+le(lmax if on('Blmax') else 0)),idw if on('id') else Z,1)
    for i,c in enumerate(cs): D=h('D',D,c if on('Bc') else Z,i+1)
    return h('B',th,D,len(cs))
owf=lambda rcm,pk:h('ow',rcm,pk); af=lambda B,o0,idw:name(B); AD=OW=64      # an output key: ow, with pins ow | rv
if RT==2:
    def tm(a,b,l=3):      # product in the tower, level l = 2^l bytes
        if l==0:
            r=0
            while b: r^=a*(b&1); a<<=1; a^=0x11b*(a>>8); b>>=1
            return r
        n=4<<l; m=(1<<n)-1; z=tm(a>>n,b>>n,l-1); return tm(a&m,b&m,l-1)^z|(tm(a&m,b>>n,l-1)^tm(a>>n,b&m,l-1)^tm(z,0x21 if l==1 else 1<<n//2,l-1))<<n
    MU=struct.unpack('<16Q',Gr('mx',PID+b'\0',128)); MT=[]; _m=[[tm(x,1<<b) for b in range(64)] for x in MU]
    for k in range(64):      # byte k of ky | sp -> nine lanes
        t=[0]
        for b in range(8): y=sum(_m[i-k//8+7][k%8*8+b]<<64*i for i in range(9)); t+=[x^y for x in t]
        MT.append(t)
    @functools.lru_cache(1<<16)
    def pin(t,r):      # (pin, ky, sp)
        o=hl(t,(r+PID).ljust(128,b'\0'),0,136); y=num(o[:72])
        for q,b in zip(MT,o[72:]): y^=q[b]
        return le(y,72),o[72:104],o[104:]
    pad=lambda t,k,n:hl(t,k.ljust(128,b'\0'),1,n); vk_=lambda rv:num(pin('cv',rv)[1]); AD,OW=136,240
    pkf=lambda kd,bl,nk:h('ak',bl,kd)+pin('nk',nk)[0]
    def owf(rcm,ad): p,k,rv=pin('ow',rcm); return p+X(ad,pad('ow',k,136))+rv
    opf=lambda o,v:(o[:208],pin('cv',o[208:])[0],(v+vk_(o[208:]))%LIM)      # ports ow, tv, vx
    cmp=lambda p,a,j:hl('cm',p[0]+p[1]+a+bytes([j if on('j') else 0])+PID,p[2])[:OM]; cmf=lambda o,a,j,v:cmp(opf(o,v),a,j)
    kxf=lambda nk,rcm,c:X(h('k1',pin('nk',nk)[1],c),h('k2',pin('ow',rcm)[1],c))[:32]
    def Bf(th,ow0,w,cap,lmax,idw,cs): p,k,sp=pin('B',th); return p+X(le(w)+le(cap if on('Bcap') else 0)+le(lmax if on('Blmax') else 0),sp)+X(b''.join(cs) if on('Bc') else Z*2,pad('D',k,128))
    afp=lambda B,p,idw:fmt(hl('pn',B+(p[0] if on('Bow') else bytes(208))+(p[1] if on('Btv') else bytes(72))+(idw if on('id') else bytes(32))+bytes(32),2)); af=lambda B,o0,idw:afp(B,opf(o0,0),idw)
CE=(664,600)[LK]; kst=lambda ke,nu:hl('st',ke.ljust(64,b'\0')+nu.ljust(64,b'\0'),1,64+CE)      # tg | pad
wrf=lambda k,kx,bl,nu,i:X(k,h('w1',kx,nu,i),h('w2',bl,nu,i))
stream=lambda k:hl('st',k.ljust(128,b'\0'),0,SL)
ix=lambda l:max(l-LAG,0)//E
pb=lambda l:int((l+LA-1-(not on('plate')))//E>ix(l))
def empties(t,z,n):
    o=[z]
    for i in range(n): o.append(h(t,o[-1],o[-1],i+1))
    return o
EN=empties('nd',Z,DN+DT); EF=empties('fn',h('fl',MX*2,MX*2),DF)
def levels(t,l,em,n,h0=0):      # all non-empty levels of a left-filled tree
    o=[list(l)]
    for i in range(h0,h0+n): p=o[-1]; o.append([h(t,p[k],p[k+1] if k+1<len(p) else em[i],i+1) for k in range(0,len(p),2)])
    return o
sibs=lambda lv,em,i,h0=0:b''.join(p[i>>k^1] if i>>k^1<len(p) else em[h0+k] for k,p in enumerate(lv[:-1]))
class File:
    def __init__(s,names):
        k=sorted(names,key=num if on('sort') else None); s.k=[bytes(32)]+k+[MX]*3; s.n=len(k)//3+1; s.cap=1<<CAP[0]
        s.lv=levels('fn',[h('fl',s.k[3*j]+s.k[3*j+1],s.k[3*j+2]+s.k[3*j+3]) for j in range(min(s.n,s.cap))],EF,DF); s.root=s.lv[-1][0]
    def read(s,nf,g=None):      # (gap, dir, keys, siblings); None if there is no gap
        if g is None: g=next((i for i in range(3*min(s.n,s.cap)) if num(s.k[i])<num(nf)<num(s.k[i+1])),None)
        if g is not None: j=g//3; return g%3,j,b''.join(s.k[3*j:3*j+4]),sibs(s.lv,EF,j)
CAP=[DF]      # log2 of the leaves a file can hold
F0=File([]); RS=F0.root; IDLE=F0.read(le(1,32))
