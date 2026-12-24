# primitives.py: calls, words, trees, files. OFF names rules left out in controls.
import ctypes as C,os,struct,hashlib,functools,bisect,time,copy,re
from Crypto.Cipher import AES
HERE=os.path.dirname(os.path.abspath(__file__)); LD=os.environ.get('LD',HERE+'/build/lib'); L=C.CDLL(LD+'/libhash.so',os.RTLD_DEEPBIND); L.gen.restype=C.c_void_p; cp,u64,sz=C.c_char_p,C.c_uint64,C.c_size_t
L.h2.argtypes=[cp,C.c_int,cp,C.c_int,u64,cp]; L.hl.argtypes=[cp,sz,u64,cp,sz]; L.climb.argtypes=[cp,u64,cp,C.c_int,u64,cp]; L.level.argtypes=[cp,sz,cp,u64,cp]; L.fleaf.argtypes=[cp,sz,u64,cp]; L.gen.argtypes=[cp,cp,C.c_int,cp,sz]; L.enc.argtypes=[cp,cp,C.c_int,cp,cp,sz,cp]; L.dec.argtypes=[C.c_void_p,cp,sz,cp]; L.rel.argtypes=[C.c_void_p]
from config import *
OFF=set(); USED=set()
def on(r): USED.add(r); return r not in OFF
le=lambda x,n=8:x.to_bytes(n,'little'); num=lambda b:int.from_bytes(b,'little'); J=b''.join; z=lambda s,n=64:s.ljust(n,b'\0'); Z=bytes(64); Z32=bytes(32); LIM=1<<51; MX=b'\xff'*32; buf=C.create_string_buffer
def X(a,*r):
    n=len(a); v=num(a)
    for y in r: v^=num(y[:n])
    return le(v,n)
TAG={t:i+1<<51 for i,t in enumerate('vk kd ak nk pk ow cm k1 k2 nf dm nm B D fe tx en ch pd w1 w2 st nd fl fn'.split())}; TAG.update({t:31<<51|k<<40 for k,t in enumerate('fm po pn pp bn'.split())}); TAG.update(hc=31<<51|1<<48,tq=31<<51|2<<48)      # 1-25: from the table of the flat design (pads w1, w2 serve a signature inside the group proof: variant SG of ../ledger-model); sub-tags 5-8 of 31 (rt, ms, sheaf, tp) serve the proofs
_o=buf(64)
def h(t,a,b=b'',w=0): assert len(a)<=64>=len(b) and 0<=w<LIM; L.h2(a,len(a),b,len(b),TAG[t]|w,_o); return _o.raw
def hl(t,d,w,n=64): o=buf(n); L.hl(d,len(d),TAG[t]|w,o,n); return o.raw
def climb(t,x,d,s,h0=0): L.climb(x,d,s,len(s)//64,TAG[t]|h0,_o); return _o.raw
def name(y): v=h('nm',y); return bytes([v[0]&254|~v[0]>>1&1])+v[1:32]
# ---- oracles: all calls of the chain go through blake_calls.h (1 G, 2 G', 3 G'')
L.go.argtypes=[C.c_int,cp,cp,u64,cp,C.c_int]
def GO(a,role,d,n=32): assert len(role)<=28; k=(n+63)//64; o=buf(64*k); L.go(a,role.encode(),d,len(d),o,k); return o.raw[:n]
Gr=lambda role,d,n=32:GO(1,role,d,n)
def enc(x):      # injective, self-delimiting
    if x is None: return b'N'
    if type(x) in(int,bool): return b'I'+x.to_bytes(16,'little',signed=True)
    if type(x) is str: x=x.encode(); return b'S'+le(len(x),4)+x
    if type(x) is bytes: return b'B'+le(len(x),4)+x
    if type(x) is dict: return b'D'+enc(sorted(x.items()))
    return b'L'+le(len(x),4)+J(map(enc,x))
def dec(b,o=0):
    t=b[o]; o+=1
    if t==78: return None,o
    if t==73: return int.from_bytes(b[o:o+16],'little',signed=True),o+16
    if t==68: x,o=dec(b,o); return dict(x),o
    n=num(b[o:o+4]); o+=4
    if t!=76: x=b[o:o+n]; assert len(x)==n; return (x if t==66 else x.decode()),o+n
    r=[]
    for _ in range(n): x,o=dec(b,o); r.append(x)
    return r,o
G=lambda role,*a,n=32:Gr('c.'+role,J(map(enc,a)),n)
G1=lambda tag,pl,*f:GO(2,'c.'+tag,le(pl)+J(f),40)      # chains: 40 B links
Gl=Gr      # nx, nr, rec, id: the leaf library's roles and fields
# ---- branch list and parameters
E,LAG,LA,MD=map(NET['BR'][0]['rules'].get,('E','LAG','LA','MD')); T0,DL=NET['T0'],NET['DL']; assert LAG+LA<=E and LA<=1<<15
W0,D,DB,DT,FL,DF,TN=62,60,15,25,19,28,342; RL=216+64*TN; ALG=1
PID=G('pid','net toy','TurboSHAKE256 1F; G one-block BLAKE2b-512',sorted(TAG.items()),W0,DB,'logged',ALG,E,LAG,LA,MD)[:31]; P0=PID+b'\0'
ix=lambda l:max(l-LAG,0)//E; pb=lambda l:int((l+LA-1)//E>ix(l)); era=lambda t:t//E
HM=[None]; aes=lambda k,n:AES.new(k,AES.MODE_ECB).encrypt(J(struct.pack('<4I',j&1,j>>1&1,j>>2,0) for j in range(n))); Fz=lambda k:aes(k,3)[:47]+b'\0'
@functools.lru_cache(4096)
def hkY(Y): o=buf(112); L.hk(HM[0],Y,o); return o.raw
Lk=lambda k,Y:X(aes(k,7),hkY(Y))
kleaf=lambda Y,uw:h('kd',h('vk',le(ALG)+Y,w=56),uw)
def ptree(lv):      # lv: place -> leaf; (root, paths)
    T=[[lv.get(p) or h('pp',b'',b'',p) for p in range(16)]]
    for j in range(4): T.append([h('pn',T[j][i],T[j][i+1],j+1) for i in range(0,len(T[j]),2)])
    return T[4][0],[J(T[j][p>>j^1] for j in range(4)) for p in range(16)]
pkf=lambda kd,bl,nk:h('pk',h('ak',bl,kd),h('nk',nk,PID)); owf=lambda rcm,pk:h('ow',rcm,pk); cmf=lambda ow,al,j,v:h('cm',ow,al+bytes([j])+PID,v)[:W0]; wd=lambda y,b,k=1:y+le(b+4096*k,2)
kxf=lambda nk,rcm,c:X(h('k1',nk,c)[:32],h('k2',rcm,c)); yf=lambda re,kx,c,f:h('nf' if re else 'dm',kx+PID,c,f)
alf=lambda A,g:h('bn',A,b'',1<<39|g)[:32]; Af=lambda a:hl('bn',J(a),len(a)); alm=lambda t,i:h('bn',le(t),b'',1<<38|i//256)[:32]
D0=lambda ow,w,cap,lm,idw,c0,c1:h('D',h('D',h('fe',h('fe',ow,le(w)+le(cap)+le(lm)),idw,1),c0,1),c1,2); Bf=lambda th,D_,kd,n,g:h('B',th,h('D',D_,kd,3),n|g<<12); thw=lambda th,sm,ac,rm:th+le(sm)+le(ac|rm<<16)
fm=lambda d,k,n:hl('fm',d,k<<38|n,32); lam=lambda p:fm(p,0,len(p))
def empties(t,e,n):
    o=[e]
    for i in range(n): o.append(h(t,o[-1],o[-1],i+1))
    return o
EN=empties('nd',Z,DB+DT); EF=empties('fn',h('fl',MX*2,MX*2),DF)
def levels(t,p,em,n,h0=0):      # p: bytes, 64 a node, left-filled, not empty
    o=[p]
    for i in range(h0,h0+n): k=len(p)//64; b=buf((k+1)//2*64); L.level(p,k,em[i],TAG[t]|i+1,b); p=b.raw; o.append(p)
    return o
sibs=lambda lv,em,i,h0=0:J(p[64*(i>>k^1):64*(i>>k^1)+64] or em[h0+k] for k,p in enumerate(lv[:-1]))
def mkrec(f,tops): n=len(tops)//64; return le(f|1<<32|FL<<40|n<<48)+Z+levels('fn',tops,EF,DF-FL,FL)[-1]+tops      # rec_f
class File:
    def __init__(s,names,f):
        s.v=[0]+sorted(map(num,names))+[2**256-1]*3; n=len(names)//3+1; s.k=J(le(x,32) for x in s.v); b=buf(64*n); L.fleaf(s.k,n,TAG['fl'],b); s.lv=levels('fn',b.raw,EF,FL); s.rec=mkrec(f,s.lv[-1])
    def read(s,nf,lv=1):      # None if the name is filed
        y=num(nf); g=bisect.bisect_left(s.v,y)-1
        if s.v[g+1]!=y and g>=0: j=g//3; return struct.pack('<4I',lv,g%3,j%2**FL,j>>FL)+s.k[96*j:96*j+128]+sibs(s.lv,EF,j)
F0=File([],0); IDLE=[F0.read(le(1,32),v) for v in(0,1)]; RD=len(IDLE[0])
row=lambda r:EF[FL]+bytes(8)+le(len(r)//64-2)+z(r[136:],64*TN)+r[:136]; ROW0=row(F0.rec)[:-136]+bytes(136)      # a record as the leaf folds it
lnk=lambda c,f,r:Gl('nr',le(f,4)+c+Gl('rec',r))
def nrc(R):
    c=Gl('nr',P0)
    for f,r in enumerate(R): c=lnk(c,f,r)
    return c
def leb(x):
    o=b''
    while x>127: o+=bytes([x&127|128]); x>>=7
    return o+bytes([x])
class Bad(Exception): pass
def need(r,ok):
    if not ok and on(r): raise Bad(r)
def must(ok,why='parse'):
    if not ok: raise Bad(why)
class Rd:
    def __init__(s,b,o=0): s.b=b; s.o=o
    def get(s,n): x=s.b[s.o:s.o+n]; must(len(x)==n); s.o+=n; return x
    def u(s,n): return num(s.get(n))
    def leb(s,cap=1<<28):
        x=k=0
        while 1:
            c=s.u(1); x|=(c&127)<<k; k+=7; must(k<36)
            if c<128: must((c or k==7) and x<cap); return x
    def end(s): must(s.o==len(s.b))
# ---- clear side: tq, stock SLH-DSA
tq=lambda i,d:hl('tq',d,i<<40|len(d),32); xR=lambda b,kd:tq(0,b+PID+kd); xS=lambda b,px:tq(4,b+tq(1,b'\1'+px)); SL,SA=17088,b'SLH-DSA-SHA2-128f'; L.slh.argtypes=[cp,C.c_void_p,cp,cp,sz,cp,sz]
def sver(px,m,s): r=L.slh(SA,None,px,m+tq(1,b'\1'+px),64,s,SL); assert r in(0,1),'signature library'; return r      # an error stops V, it is no verdict
def kat(): p,o=buf(64),buf(SL); k=L.gen(SA,Z,48,p,32); assert k and L.slh(SA,k,None,Z32+tq(1,b'\1'+p.raw),64,o,SL)==1 and G('x',p.raw,o.raw).hex()[:16]=='8f2cc67196a56aaf' and sver(p.raw,Z32,o.raw)>sver(p.raw,MX,o.raw),'known answer'
# ---- name sets and the close of an era, in C
K_=C.CDLL(os.environ.get('CLOSE',LD+'/libclose.so')); vp=C.c_void_p
for k,a,r in('ns_new',[vp],vp),('ns_free',[vp],None),('ns_len',[vp],u64),('ns_has',[vp,cp],C.c_int),('ns_any',[vp,vp,u64],u64),('ns_add',[vp,vp,u64],u64),('ns_pop',[vp,u64],None),('zl',[cp,u64,cp,u64],None),('cj_new',[vp,u64,cp],vp),('cj_free',[vp],None),('cj_step',[vp,u64],C.c_int),('cj_out',[vp,cp,cp],C.c_int): _f=getattr(K_,k); _f.argtypes,_f.restype=a,r
class NS:
    def __init__(s,o=None): s.h=K_.ns_new(o)
    __del__=lambda s,f=K_.ns_free:f(s.h); __deepcopy__=lambda s,m:NS(s.h); __len__=lambda s:K_.ns_len(s.h); __contains__=lambda s,y:len(y)==32 and K_.ns_has(s.h,y); add=lambda s,y:K_.ns_add(s.h,J(y),len(y)); pop=lambda s,n:K_.ns_pop(s.h,n)
class Close:
    def __init__(s,*a): s.a=a; s.h=K_.cj_new(a[0].h,a[1],a[2] or None)
    __del__=lambda s,f=K_.cj_free:f(s.h); __deepcopy__=lambda s,m:Close(*copy.deepcopy(s.a,m)); step=lambda s,u=2**63:K_.cj_step(s.h,u)
    def out(s): s.step(); a,w=buf(64*512),buf(40); n=K_.cj_out(s.h,a,w); return mkrec(s.a[1],a.raw[:64*n]),s.a[2] and w.raw
def zlc(w,t,lv): o=buf(w,40); K_.zl(o,t,J(lv),len(lv)); return o.raw
class Kem:
    def __init__(s,lv): s.a=b'ML-KEM-%d'%lv; s.ek,s.ct={768:(1184,1088),1024:(1568,1568)}[lv]
    def gen(s,c): b=buf(s.ek); k=L.gen(s.a,c,64,b,s.ek); assert k; return k,b.raw
    def enc(s,ek,c):
        a,k=buf(s.ct),buf(32)
        if len(ek)==s.ek and L.enc(s.a,ek,s.ek,c,a,s.ct,k): return a.raw,k.raw
    def dec(s,k,ct): o=buf(32); assert L.dec(k,ct,s.ct,o); return o.raw
    def sim(s,c): k,ek=s.gen(G('sm',c,n=64)); L.rel(k); return s.enc(ek,G('sc',c))[0]
