# prim.py: h, G, signer, delivery, words. OFF names rules left out in controls
import ctypes as C,os,sys,struct
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../shared/flat-oracles'))
import oracles
from Crypto.Hash import TurboSHAKE256
from Crypto.Cipher import ChaCha20_Poly1305 as AE
L=C.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)),'build/libprim.so'),os.RTLD_DEEPBIND); L.gen.restype=C.c_void_p
L.h1.argtypes=[C.c_char_p,C.c_uint64,C.c_char_p]; L.climb.argtypes=[C.c_char_p,C.c_uint64,C.c_char_p,C.c_int,C.c_uint64,C.c_char_p]
# tags have five bits: the ledger's count up from 1, the proof's (column, node, digest) follow
TAG={t:i+1 for i,t in enumerate('vk kd ak nk pk ow cm k1 k2 nf dm nm B D fe tx en ch pd w1 w2 st nd fl fn pl'.split())}      # pl: the tag of the privacy simulator's planted words, in no relation
OFF=set(); on=lambda r:r not in OFF
ALG=os.environ.get('ALG','SLH-DSA-SHAKE-128f'); KEM=b'ML-KEM-768'; SL=17088; OM=57; J=3; DN,DT,DF=29,10,28
E,LAG,LA,KS,ROOM=16,2,4,64,1<<14; BRANCH=1; MX=b'\xff'*32; Z=bytes(64); LIM=1<<51
le=lambda x,n=8:x.to_bytes(n,'little'); num=lambda b:int.from_bytes(b,'little')
def X(*a):
    n=min(map(len,a)); r=0
    for y in a: r^=num(y[:n])
    return le(r,n)
def hl(t,d,w,n=64):      # any length, library TurboSHAKE256
    assert 0<=w<LIM; d+=bytes(-(len(d)+8)%136); return TurboSHAKE256.new(data=d+le(w|TAG[t]<<51,7),domain=0x1f).read(n)
_o=C.create_string_buffer(64)
def h(t,a,b=b'',w=0):
    assert len(a)<=64 and len(b)<=64 and 0<=w<LIM; d=a.ljust(64,b'\0')+b.ljust(64,b'\0')
    L.h1(d,w|TAG[t]<<51|0x9f<<56,_o); return _o.raw
def climb(t,x,d,s):
    L.climb(x,d,s,len(s)//64,TAG[t]<<51|0x9f<<56,_o); return _o.raw
def Gr(role,d,n=32): return oracles.g(role,d,n)
def G(role,*a,n=32):     # fields carry their lengths
    a=[le(x) if type(x) is int else x.encode() if type(x) is str else x for x in a]; return Gr(role,b''.join(le(len(x),4)+x for x in a),n)
PID=G('id','pid','net toy','TurboSHAKE256 1F',OM,' '.join(TAG),'format',DN,DT,DF,E,LAG,LA,ALG,KEM,'ChaCha20-Poly1305',J)[:31]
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
    if not L.dec(dk.k,e[:1088],k): return None
    try: return AE.new(key=k.raw,nonce=bytes(12)).decrypt_and_verify(e[1088:1152],e[1152:])
    except ValueError: return None
sim=lambda c:enc(kgen(G('sm',c,'key',n=64)).pub,b'',G('sm',c,'coin'))[:1088]+G('sm',c,'dem',n=80)      # S: an encapsulation under a throwaway key, 80 uniform bytes
name=lambda y:le(num(h('nm',y)[:32])&(2**255-1)|1,32)
kdf=lambda vk,uw:h('kd',h('vk',vk,w=32),uw)
pkf=lambda kd,bl,nk:h('pk',h('ak',bl,kd),h('nk',nk,PID))
cmf=lambda ow,a,j,v:h('cm',ow,a+bytes([j if on('j') else 0])+PID,v)[:OM]
cw=lambda cm:cm+bytes(6)+b'\1'
leaf=lambda cm,b:cm+le(b if on('leafb') else 0,2)+bytes(4)+b'\1'
kxf=lambda nk,rcm,c:X(h('k1',nk,c),h('k2',rcm,c))[:32]
def Bf(th,ow0,w,cap,lmax,idw,cs):
    D=h('fe',h('fe',ow0 if on('Bow') else Z,le(w)+le(cap if on('Bcap') else 0)+le(lmax if on('Blmax') else 0)),idw if on('id') else Z,1)
    for i,c in enumerate(cs): D=h('D',D,c if on('Bc') else Z,i+1)
    return h('B',th,D,len(cs))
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
CAP=[DF]      # log2 of the leaves a file can hold (lowered only in the flood script)
F0=File([]); RS=F0.root; IDLE=F0.read(le(1,32))
