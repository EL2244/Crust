# The delivery wrappers MK, MKs (cSHAKE256) and KS (BLAKE2b). 'off' names deleted checks or inputs, for the tests.
import ctypes as C, hashlib, os
L=C.CDLL(os.environ.get('UC_LIB') or os.path.join(os.path.dirname(os.path.abspath(__file__)),'libuc.so'))
def call(f,n,*a): o=C.create_string_buffer(n); f(*a,o); return o.raw
WN=2336; lng=C.c_long
unc=lambda X:call(L.uc_unc,WN,X); ctof=lambda w:call(L.uc_ct,1568,w); lift=lambda c,k:call(L.uc_lift,WN,c,k); inv=lambda w:call(L.uc_inv,1688,w)
same=lambda a,b:L.uc_eq(a,b)==1
keygen=lambda s:call(L.kem,1568,0,s,lng(64),None,lng(0))
def encaps(ek,m): o=call(L.kem,1600,1,ek,lng(1568),m,lng(32)); return o[1568:],o[:1568]
decaps=lambda s,c:call(L.kem,32,2,s,lng(64),c,lng(1568)); decrypt=lambda s,c:call(L.decrypt,32,s,c)
xor=lambda a,b:bytes(x^y for x,y in zip(a,b,strict=True))
def cshake(S,m,n):
    e=len(S)*8; h=b'\1\x88\1\0'+(bytes([1,e]) if e<256 else b'\2'+e.to_bytes(2,'big'))+S; m=h.ljust(136,b'\0')+m
    o=C.create_string_buffer(n); L.cshake(m,lng(len(m)),o,lng(n)); return o.raw
def kec(letter,tag,key,x,n): return cshake(('pq shielded test/%s/%s'%(letter,tag)).encode(),key+x,n)
def bla(letter,tag,key,x,n):
    p=letter.encode()+tag.encode().ljust(14,b'\0')+b'\1'
    return b''.join(hashlib.blake2b(x,key=key,salt=i.to_bytes(8,'little')+n.to_bytes(8,'little'),person=p).digest() for i in range(-(-n//64)))[:n]

class Slot:
    def __init__(s,padded,g,off=()): s.padded,s.g,s.off=padded,g,set(off); s.ny=1688 if padded else 1568; s.id=s.H('dk.id',bytes([s.byte()]),b'text'); s.kc={}
    def F(s,k,t,*x,n=32): return s.hash('F',t,k,b''.join(x),n)
    def G(s,t,*x,n=32): return s.hash('G',t,b'',b''.join(x),n)
    def H(s,t,*x,n=32): return s.hash('H',t,b'',b''.join(x),n)
    def on(s,c,x=True): return x if c not in s.off else (b'' if x is not True else False)
    def ok(s,c,x): return x or c in s.off
    def keys(s,dt):
        if dt not in s.kc:
            sd=s.F(dt,'kem',s.id); k=[s.F(sd,s.p+'.key',bytes([j]),n=64) for j in range(s.g)]; s.kc[dt]=sd,[(x,keygen(x)) for x in k]
        return s.kc[dt]
    def scope(s,dt,d): return s.F(s.keys(dt)[0],s.p+'.scope',d,n=s.ns)[0]%s.g
    def sg(s,dt,d): return s.F(dt,'sg',s.id,d)
    def addr(s,dt,d): return d,s.sg(dt,d),s.keys(dt)[1][s.scope(dt,d)][1]
    def fill(s,coins):
        if s.padded: return s.F(coins,'fill.bytes',n=s.ny+s.nt)
        a,b,c=s.ft; return encaps(keygen(s.F(s.F(coins,a),s.p+'.key',b'\0',n=64)),s.F(coins,b))[1]+s.F(coins,c,n=s.nt)
    def read(s,y):
        if not s.padded: return None,y
        w=unc(y); return w,ctof(w)

class MK(Slot):
    hash=staticmethod(kec); p='mk'; ns=32; nt=48; ft=('fill.key','fill.m','fill.wx')
    def byte(s): return (0x80 if s.padded else 0x20)+s.g
    def coin(s,mu,ad,d,sg): return s.G('mk.coin',mu,s.on('ad',ad),d,s.on('sg',sg))
    def coins(s,mu,ad,d,sg): return s.G('ms.lift',s.id,mu,s.on('ad',ad),d,s.on('sg',sg),n=184)
    def enc(s,a,mu,ad,m=None,maul=None):
        d,sg,ek=a; K,ct=encaps(ek,m or s.coin(mu,ad,d,sg)); ct=maul(ct) if maul else ct
        w=xor(mu,s.G('mk.wrap',K,s.on('ad',ad))); x=xor(d,s.G('mk.mask',mu,s.on('ad',ad),n=16))
        return (inv(lift(ct,s.coins(mu,ad,d,sg))) if s.padded else ct)+w+x
    def open(s,dt,K,c,ad):
        mu=xor(c[-48:-16],s.G('mk.wrap',K,s.on('ad',ad))); d=xor(c[-16:],s.G('mk.mask',mu,s.on('ad',ad),n=16)); return mu,d,s.sg(dt,d)
    def dec(s,dt,c,ad,form='D'):
        if len(c)!=s.ny+s.nt: return None
        W,ct=s.read(c[:s.ny]); hit=[]
        lifted=lambda t,p:same(W,lift(t,s.coins(*p))) if s.padded and s.on('lift') else t==ct
        for j,(dk,ek) in enumerate(s.keys(dt)[1]):
            h=hashlib.sha3_256(ek).digest()
            if form=='S': mj=decrypt(dk,ct); K=hashlib.sha3_512(mj+h).digest()[:32]
            else: K=decaps(dk,ct)
            mu,d,sg=s.open(dt,K,c,ad); p=mu,ad,d,sg; t=s.ok('scope',s.scope(dt,d)==j)
            if form=='D':
                e=s.enc((d,sg,ek),mu,ad); t&=s.ok('enc',e==c if s.on('lift') else (s.read(e[:s.ny])[1],e[s.ny:])==(ct,c[s.ny:]))
            if form=='K': t&=s.ok('key',K==hashlib.sha3_512(s.coin(*p)+h).digest()[:32]); t&=lifted(ct,p)
            if form=='S': t&=s.ok('coin',s.coin(*p)==mj); p+=(mj,ek)
            hit.append((t,p))
        t,p=next((x for x in hit if x[0]),hit[0])
        if form=='S': t&=s.ok('enc',lifted(encaps(p[5],p[4])[1],p[:4]))
        return (p[2],p[0]) if t else None

class KS(Slot):
    hash=staticmethod(bla); p='ks'; ns=1; nt=64; ft=('ks.fk','ks.fm','ks.fw')
    def byte(s): return (0x60 if s.padded else 0x40)+s.g
    def u(s,ad,h,y): return s.H('ks.u',s.on('ad',ad),s.on('u.h',h),s.on('u.y',s.H('ks.y',y if s.on('u.padded') else s.read(y)[1])))
    def tag(s,K,sg,u,w,x): return s.F(s.on('t.K',K),'ks.t',s.on('t.u',u),s.on('t.w',w),s.on('t.x',x),s.on('t.sg',sg),n=16)
    def enc(s,a,mu,ad):
        d,sg,ek=a; h=s.H('ks.ek',ek); n=s.F(mu,'ks.n',ad); K,y=encaps(ek,s.F(mu,'ks.m',ad,d,sg,h))
        if s.padded: y=inv(lift(y,s.F(mu,'ks.l',ad,d,sg,h,n=184)))
        x=xor(d,s.F(n,'ks.x',s.on('ad',ad),n=16)); u=s.u(ad,h,y); w=xor(n,s.F(K,'ks.w',u)); return y+w+s.tag(K,sg,u,w,x)+x
    def split(s,c): return c[:s.ny],c[-64:-32],c[-32:-16],c[-16:]
    def dec(s,dt,c,ad):
        if len(c)!=s.ny+s.nt: return []
        y,w,t,x=s.split(c); ct=s.read(y)[1]; out=[]
        for j,(dk,ek) in enumerate(s.keys(dt)[1]):
            K=decaps(dk,ct); u=s.u(ad,s.H('ks.ek',ek),y); n=xor(w,s.F(K,'ks.w',u)); d=xor(x,s.F(n,'ks.x',s.on('ad',ad),n=16))
            if s.ok('scope',s.scope(dt,d)==j)&s.ok('tag',t==s.tag(K,s.sg(dt,d),u,w,x)): out.append((d,n))
        return out
